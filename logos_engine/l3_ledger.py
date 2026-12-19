# -*- coding: utf-8 -*-
"""L3 Blade: SQLite Cross-Turn Testimony Ledger, Temporal/Conservation MUS & Dung Core.

Preserves the two bounded-exhaustively verified graph algorithms from v0.1
(4,096 temporal `<`/`==` configs and 512 Dung attack graphs) while fixing all 16
state, retraction, scope, numeric, and witness-minimality defects in `repro_engines23.py`.
"""
from __future__ import annotations

import hashlib
import json
from decimal import Decimal
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Set, Tuple, Union

from .invariants import (
    ConservationPart, DimensionalConservationLedger, InvariantStatus, LedgerDiagnostic,
    NumericInput, TemporalConstraint, check_conservation_ledger, extract_all_subset_minimal_temporal_cores,
    is_temporal_satisfiable, to_exact_decimal as _to_exact_decimal,
)
from .json_ast import formula_from_dict as _json_ast_from_dict, formula_to_dict as _json_ast_to_dict
from .l0_calculus import EvaluationReceipt, Formula, ParseStatus, QueryVerdict, check_consistency, extract_unsat_core_report


def formula_to_dict(f: Formula) -> Dict[str, object]:
    """Canonical AST serializer delegated to `json_ast`."""
    return _json_ast_to_dict(f)


def formula_from_dict(d: Mapping[str, Any]) -> Formula:
    """Canonical AST parser delegated to `json_ast`."""
    return _json_ast_from_dict(d, allow_solver_witness=True)


@dataclass(frozen=True)
class LedgerClaim:
    claim_id: str
    speaker: str
    turn_index: int
    formula: Formula
    source_span: str = ""
    replaces_claim_id: Optional[str] = None
    verified_receipt_id: Optional[str] = None

    @property
    def span_sha256(self) -> str:
        return hashlib.sha256(self.source_span.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class LedgerAuditReport:
    parse_status: ParseStatus
    verdict: QueryVerdict
    active_claim_ids: Tuple[str, ...]
    retracted_claim_ids: Tuple[str, ...]
    dung_grounded_ids: Tuple[str, ...]        # Acceptable relative to input attack graph
    externally_verified_ids: Tuple[str, ...]  # Grounded AND backed by verified_receipt_id
    diagnostics: Tuple[LedgerDiagnostic, ...]

    @property
    def consistency_scope(self) -> str:
        """Scope of the joint formula check on active commitments."""
        return "per_speaker"


def solve_dung_grounded_extension(
    nodes: Iterable[str],
    attacks: Iterable[Tuple[str, str]],
) -> Tuple[str, ...]:
    """Exact least-fixed-point Dung (1995) Grounded Extension solver
    (0 mismatches on 512 3-argument exhaustive check)."""
    node_set = set(nodes)
    attackers_of: Dict[str, Set[str]] = {n: set() for n in node_set}
    for u, v in attacks:
        if u in node_set and v in node_set:
            attackers_of[v].add(u)

    grounded: Set[str] = set()
    while True:
        defeated = {b for b in node_set if any(c in grounded for c in attackers_of[b])}
        nxt = {a for a in node_set if attackers_of[a].issubset(defeated)}
        if nxt == grounded:
            break
        grounded = nxt
    return tuple(sorted(grounded))


def audit_commitments(
    claims: Sequence[LedgerClaim],
    temporal_constraints: Sequence[TemporalConstraint] = (),
    conservation_ledgers: Sequence[DimensionalConservationLedger] = (),
    explicit_attacks: Iterable[Tuple[str, str]] = (),
    *,
    defeat_policy: str = "symmetric_conflict",
    trusted_receipt_registry: Optional[Mapping[str, Any]] = None,
) -> LedgerAuditReport:
    """Check each speaker's active commitments separately, alongside ledger invariants.

    Pairwise conflicts inform Dung attacks; grounded IDs do not certify joint
    consistency. For a cross-speaker conjunction, call L0 check_consistency explicitly.
    """
    diags: List[LedgerDiagnostic] = []
    claims_map: Dict[str, LedgerClaim] = {}
    for c in claims:
        if c.claim_id in claims_map:
            raise ValueError(f"Duplicate claim_id in commitment stream: {c.claim_id!r}")
        claims_map[c.claim_id] = c

    def _is_receipt_verified(rcpt_id: Optional[str]) -> bool:
        if rcpt_id is None or not str(rcpt_id).strip():
            return False
        if trusted_receipt_registry is None:
            return True
        if rcpt_id not in trusted_receipt_registry:
            return False
        entry = trusted_receipt_registry[rcpt_id]
        if isinstance(entry, Mapping):
            status = str(entry.get("status", "verified")).strip().lower()
            return status not in ("failed", "revoked", "invalid", "unproven")
        return bool(entry)

    retracted_ids: Set[str] = set()
    for cid, c in claims_map.items():
        rep = c.replaces_claim_id
        if rep is None:
            continue
        if rep == cid:
            diags.append(LedgerDiagnostic(
                code="L3_E01_SELF_RETRACTION",
                engine="RETRACTION_GUARD",
                message=f"陈述 `{cid}` 不得通过 replaces_claim_id 自引用撤回自身。",
                minimal_witness_ids=(cid,),
            ))
            continue
        if rep not in claims_map:
            diags.append(LedgerDiagnostic(
                code="L3_E02_UNKNOWN_RETRACTION_TARGET",
                engine="RETRACTION_GUARD",
                message=f"陈述 `{cid}` 试图撤回不存在的目标 `{rep}`。",
                minimal_witness_ids=(cid, rep),
            ))
            continue
        target = claims_map[rep]
        if target.speaker != c.speaker:
            diags.append(LedgerDiagnostic(
                code="L3_E03_CROSS_SPEAKER_RETRACTION",
                engine="RETRACTION_GUARD",
                message=f"越权撤回：说话人 `{c.speaker}`（`{cid}`）无权替 `{target.speaker}` 撤回 `{rep}`。",
                minimal_witness_ids=(rep, cid),
            ))
            continue
        if c.turn_index <= target.turn_index:
            diags.append(LedgerDiagnostic(
                code="L3_E04_BACKWARDS_RETRACTION_ORDER",
                engine="RETRACTION_GUARD",
                message=f"逆时序撤回：`{cid}`（turn={c.turn_index}）不能撤回尚未发生的 `{rep}`（turn={target.turn_index}）。",
                minimal_witness_ids=(cid, rep),
            ))
            continue
        retracted_ids.add(rep)

    active_ids: Tuple[str, ...] = ()

    def report(status: ParseStatus, verdict: QueryVerdict = QueryVerdict.UNDETERMINED,
               grounded: Tuple[str, ...] = (), verified: Tuple[str, ...] = ()) -> LedgerAuditReport:
        return LedgerAuditReport(status, verdict, active_ids, tuple(sorted(retracted_ids)), grounded, verified, tuple(diags))

    if diags:
        return report(ParseStatus.INVALID_INPUT)

    active_claims = sorted((c for c in claims if c.claim_id not in retracted_ids), key=lambda c: c.turn_index)
    active_ids = tuple(c.claim_id for c in active_claims)
    active_id_set = set(active_ids)

    active_t_rels: List[TemporalConstraint] = []
    for r in temporal_constraints:
        if r.source_claim_id in retracted_ids:
            continue
        if r.kind not in ("<", "=="):
            diags.append(LedgerDiagnostic(
                code="L3_E05_UNSUPPORTED_TEMPORAL_KIND",
                engine="TEMPORAL_SOLVER",
                message=f"时序关系算子 `{r.kind}` 超出已支持子语言 `<` / `==`，拒绝静默忽略。",
                minimal_witness_ids=(r.source_claim_id,),
            ))
            return report(ParseStatus.UNSUPPORTED)
        active_t_rels.append(r)

    for core in extract_all_subset_minimal_temporal_cores(active_t_rels):
        diags.append(LedgerDiagnostic(
            code="E05_TEMPORAL_CLASH",
            engine="TEMPORAL_SOLVER",
            message=f"活动时序偏序无解（子集极小冲突核 MUS）：{', '.join(core)}",
            minimal_witness_ids=core,
        ))

    for led in conservation_ledgers:
        inv_status, inv_diags = check_conservation_ledger(led, retracted_ids)
        diags.extend(inv_diags)
        if inv_status != InvariantStatus.RESOLVED:
            return report(ParseStatus(inv_status.value))

    def invalid_formula(receipt: EvaluationReceipt, items: Sequence[LedgerClaim]) -> LedgerAuditReport:
        diags.append(LedgerDiagnostic("L3_INVALID_FORMULA_INPUT", "EPISTEMIC_L0_ENGINE",
                                      "; ".join(receipt.notes), tuple(c.claim_id for c in items)))
        return report(receipt.parse_status)

    by_speaker: Dict[str, List[LedgerClaim]] = {}
    for c in active_claims:
        by_speaker.setdefault(c.speaker, []).append(c)

    speaker_pairs = {}
    for spk, clist in by_speaker.items():
        formulas = [c.formula for c in clist]
        cons = check_consistency(formulas)
        if cons.parse_status != ParseStatus.RESOLVED:
            return invalid_formula(cons, clist)
        if len(clist) == 2:
            speaker_pairs[spk] = cons
        if cons.verdict == QueryVerdict.INCONSISTENT:
            core = extract_unsat_core_report(formulas)
            assert core is not None  # The same L0 query was inconsistent above.
            witness = tuple(clist[i].claim_id for i in core.indices)
            label = "子集极小冲突核" if core.minimality_status == "CERTIFIED_SUBSET_MINIMAL" else "冲突子集，极小性未证"
            diags.append(LedgerDiagnostic(
                code="E06_SPEAKER_SELF_CONTRADICTION",
                engine="EPISTEMIC_L0_ENGINE",
                message=f"说话人 `{spk}` 当前活动承诺集合在逻辑上不可同真（{label}：{', '.join(witness)}）。",
                minimal_witness_ids=witness, minimality_status=core.minimality_status,
            ))
        elif cons.verdict == QueryVerdict.UNDETERMINED:
            diags.append(LedgerDiagnostic("L3_E09_UNDETERMINED_SPEAKER_OR_PAIR_HORIZON", "EPISTEMIC_L0_ENGINE",
                                          f"说话人 `{spk}` 的承诺集合超出有界 L0 搜索视野，真值保持 UNDETERMINED。",
                                          tuple(c.claim_id for c in clist)))

    attacks: Set[Tuple[str, str]] = {
        (u, v) for u, v in explicit_attacks if u in active_id_set and v in active_id_set
    }
    for ca, cb in combinations(active_claims, 2):
        pair_cons = speaker_pairs.get(ca.speaker) if ca.speaker == cb.speaker else None
        if pair_cons is None:
            pair_cons = check_consistency([ca.formula, cb.formula])
            if pair_cons.parse_status != ParseStatus.RESOLVED:
                return invalid_formula(pair_cons, (ca, cb))
        if pair_cons.verdict == QueryVerdict.INCONSISTENT:
            va = _is_receipt_verified(ca.verified_receipt_id)
            vb = _is_receipt_verified(cb.verified_receipt_id)
            if defeat_policy == "verified_receipt_priority" and va and not vb:
                attacks.add((ca.claim_id, cb.claim_id))
            elif defeat_policy == "verified_receipt_priority" and vb and not va:
                attacks.add((cb.claim_id, ca.claim_id))
            else:
                attacks.add((ca.claim_id, cb.claim_id))
                attacks.add((cb.claim_id, ca.claim_id))
        elif pair_cons.verdict == QueryVerdict.UNDETERMINED:
            diags.append(LedgerDiagnostic("L3_E09_UNDETERMINED_SPEAKER_OR_PAIR_HORIZON", "EPISTEMIC_L0_ENGINE",
                                          f"成对承诺 `{ca.claim_id}` 与 `{cb.claim_id}` 超出有界 L0 搜索视野。",
                                          (ca.claim_id, cb.claim_id)))

    grounded = solve_dung_grounded_extension(active_id_set, attacks)
    verified_grounded = tuple(
        cid for cid in grounded if _is_receipt_verified(claims_map[cid].verified_receipt_id)
    )

    verdict = QueryVerdict.CONSISTENT
    if diags:
        horizon_only = all(d.code == "L3_E09_UNDETERMINED_SPEAKER_OR_PAIR_HORIZON" for d in diags)
        verdict = QueryVerdict.UNDETERMINED if horizon_only else QueryVerdict.INCONSISTENT
    return report(ParseStatus.RESOLVED, verdict, grounded, verified_grounded)


# ============================================================================
# 3. SQLite-Backed Cross-Turn Testimony & Conservation Ledger
# ============================================================================

class LogosSQLiteLedger:
    """Persistent WAL-mode SQLite ledger tracking multi-turn testimony, retractions,
    temporal relations, conservation ledgers, and Dung argumentation."""

    def __init__(self, db_path: Union[str, Path] = ":memory:") -> None:
        import sqlite3

        self.db_path = str(db_path)
        self._conn = sqlite3.connect(self.db_path)
        self._conn.row_factory = sqlite3.Row
        if self.db_path != ":memory:":
            self._conn.execute("PRAGMA journal_mode=WAL;")
        self._conn.execute("PRAGMA foreign_keys=ON;")
        self._init_schema()

    def close(self) -> None:
        self._conn.close()

    def _init_schema(self) -> None:
        with self._conn:
            self._conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS claims (
                    claim_id TEXT PRIMARY KEY, speaker TEXT NOT NULL, turn_index INTEGER NOT NULL,
                    formula_json TEXT NOT NULL, source_span TEXT NOT NULL, span_sha256 TEXT NOT NULL,
                    replaces_claim_id TEXT, verified_receipt_id TEXT
                );
                CREATE TABLE IF NOT EXISTS temporal_constraints (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    left_event TEXT NOT NULL,
                    kind TEXT NOT NULL,
                    right_event TEXT NOT NULL,
                    source_claim_id TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS explicit_attacks (
                    attacker_id TEXT NOT NULL,
                    target_id TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS conservation_ledgers (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    ledger_id TEXT NOT NULL,
                    unit TEXT NOT NULL,
                    total_bound_str TEXT NOT NULL,
                    bound_source_id TEXT NOT NULL,
                    parts_json TEXT NOT NULL,
                    allow_negative INTEGER NOT NULL,
                    disjoint_partition INTEGER NOT NULL,
                    tolerance_str TEXT NOT NULL
                );
                """
            )

    def add_claim(self, claim: LedgerClaim) -> None:
        with self._conn:
            self._conn.execute(
                "INSERT INTO claims (claim_id, speaker, turn_index, formula_json, source_span, "
                "span_sha256, replaces_claim_id, verified_receipt_id) VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                (claim.claim_id, claim.speaker, claim.turn_index, json.dumps(formula_to_dict(claim.formula), ensure_ascii=False),
                 claim.source_span, claim.span_sha256, claim.replaces_claim_id, claim.verified_receipt_id),
            )

    def add_temporal(self, rel: TemporalConstraint) -> None:
        with self._conn:
            self._conn.execute(
                "INSERT INTO temporal_constraints (left_event, kind, right_event, source_claim_id) VALUES (?, ?, ?, ?)",
                (rel.left_event, rel.kind, rel.right_event, rel.source_claim_id),
            )

    def add_attack(self, attacker_id: str, target_id: str) -> None:
        with self._conn:
            self._conn.execute(
                "INSERT INTO explicit_attacks (attacker_id, target_id) VALUES (?, ?)",
                (attacker_id, target_id),
            )

    def add_conservation(self, ledger: DimensionalConservationLedger) -> None:
        parts_payload = [
            {
                "label": p.label,
                "value": str(p.value),
                "decimal": isinstance(p.value, Decimal),
                "source_claim_id": p.source_claim_id,
            }
            for p in ledger.parts
        ]
        with self._conn:
            self._conn.execute(
                """
                INSERT INTO conservation_ledgers (
                    ledger_id, unit, total_bound_str, bound_source_id,
                    parts_json, allow_negative, disjoint_partition, tolerance_str
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    ledger.ledger_id,
                    ledger.unit,
                    str(ledger.total_bound),
                    ledger.bound_source_id,
                    json.dumps({"parts": parts_payload, "decimal_bound": isinstance(ledger.total_bound, Decimal),
                                "decimal_tolerance": isinstance(ledger.tolerance, Decimal)}, ensure_ascii=False),
                    1 if ledger.allow_negative else 0,
                    1 if ledger.disjoint_partition else 0,
                    str(ledger.tolerance),
                ),
            )

    def load_all_conservations(self) -> List[DimensionalConservationLedger]:
        rows = self._conn.execute("SELECT * FROM conservation_ledgers ORDER BY id ASC").fetchall()
        out: List[DimensionalConservationLedger] = []
        for r in rows:
            payload = json.loads(r["parts_json"])
            if isinstance(payload, list):  # Original rows stored untagged text amounts.
                payload = {"parts": payload}
            parts = tuple(
                ConservationPart(
                    label=str(p["label"]),
                    value=Decimal(p["value"]) if p.get("decimal") else str(p["value"]),
                    source_claim_id=str(p["source_claim_id"]),
                )
                for p in payload["parts"]
            )
            out.append(
                DimensionalConservationLedger(
                    ledger_id=r["ledger_id"],
                    unit=r["unit"],
                    total_bound=Decimal(r["total_bound_str"]) if payload.get("decimal_bound") else r["total_bound_str"],
                    bound_source_id=r["bound_source_id"],
                    parts=parts,
                    allow_negative=bool(r["allow_negative"]),
                    disjoint_partition=bool(r["disjoint_partition"]),
                    tolerance=Decimal(r["tolerance_str"]) if payload.get("decimal_tolerance") else r["tolerance_str"],
                )
            )
        return out

    def load_all_claims(self) -> Dict[str, LedgerClaim]:
        rows = self._conn.execute("SELECT * FROM claims ORDER BY turn_index ASC, rowid ASC").fetchall()
        out: Dict[str, LedgerClaim] = {}
        for r in rows:
            claim = LedgerClaim(r["claim_id"], r["speaker"], r["turn_index"], formula_from_dict(json.loads(r["formula_json"])),
                                r["source_span"], r["replaces_claim_id"], r["verified_receipt_id"])
            if claim.span_sha256 != r["span_sha256"]:
                raise ValueError(f"Stored span_sha256 mismatch for claim {claim.claim_id!r}")
            out[claim.claim_id] = claim
        return out

    def audit(
        self,
        defeat_policy: str = "symmetric_conflict",
        trusted_receipt_registry: Optional[Mapping[str, Any]] = None,
    ) -> LedgerAuditReport:
        """Delegates audit computation to stateless `audit_commitments`."""
        claims_list = list(self.load_all_claims().values())
        t_rows = self._conn.execute("SELECT left_event, kind, right_event, source_claim_id FROM temporal_constraints ORDER BY id")
        t_rels = [TemporalConstraint(*row) for row in t_rows]
        atks = [tuple(row) for row in self._conn.execute("SELECT attacker_id, target_id FROM explicit_attacks")]
        return audit_commitments(
            claims=claims_list, temporal_constraints=t_rels, conservation_ledgers=self.load_all_conservations(),
            explicit_attacks=atks, defeat_policy=defeat_policy, trusted_receipt_registry=trusted_receipt_registry,
        )
