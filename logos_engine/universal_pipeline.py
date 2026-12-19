# -*- coding: utf-8 -*-
"""Universal Domain-Agnostic Untrusted-Proposal Verification Pipeline (Logos v0.3.0).

Decouples Logos from topic-specific regexes and hand-coded Python case studies:
ANY frontend (e.g., an LLM structured proposer, a syntactic parser, or an external JSONL file)
submits a candidate JSON extraction (`source_claims`, optional `purified_claims`, optional
`candidate_bridges`, `v1_spans`, `v2_spans`, optional `conservation_ledgers`), and Logos runs
five deterministic formal gates:
  1. Verbatim Span Grounding Gate (blocks hallucinated quotes).
  2. Closed-AST & Signature Consistency Gate (blocks free vars & arity/sort collisions).
  3. `L0` Conservative Purification Gate `Models(S) ⊆ Models(A)` (catches & neutralizes LLM
     overcommitments such as `∃ -> ∀`, `◇φ -> φ`, `Says -> fact`, `NarrowTrim -> Universal`,
     or dropped exceptions, returning an explicit mathematical countermodel and falling back to `S`).
  4. Bridge Satisfiability Gate (blocks cheating `UNSAT` bridges like `P ∧ ¬P`).
  5. Dual Bridge-Ablated `L0` + `L3` Solver (`verdict_without_bridge` vs `verdict_with_bridge`).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field, replace
from datetime import datetime, timezone
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

from .invariants import to_exact_decimal
from .json_ast import (
    ASTValidationError,
    canonical_formula_seq_sha256,
    canonical_formula_sha256,
    conjoin_formulas,
    countermodel_to_dict,
    formula_from_dict,
    parse_formula_list,
    strict_json_loads,
    validate_signature_consistency,
)
from .l0_calculus import (
    CondObl,
    ForAll,
    Formula,
    ModalKind,
    ModalOp,
    ParseStatus,
    QueryVerdict,
    Says,
    check_consistency,
    check_entailment,
    evaluate_purification_conservativity,
)
from .proofcheck import verify_evaluation_receipt_proof, verify_tableau_closure_proof

_TRIGGER_DOMAIN = "constant"
_TRIGGER_SYSTEM = "T"

_ALLOWED_PROPOSAL_KEYS = frozenset({
    "sample_id",
    "lang",
    "text_v1",
    "text_v2",
    "v1_doc_id",
    "v2_doc_id",
    "v1_spans",
    "v2_spans",
    "v1_span_offsets",
    "v2_span_offsets",
    "v1_claim_metadata",
    "v2_claim_metadata",
    "unresolved_coreference",
    "bridge_provenance",
    "v1_source_claims",
    "v1_purified_claims",
    "v2_source_claims",
    "v2_purified_claims",
    "candidate_bridges",
    "bridge_specs",
    "conservation_ledgers",
    "evidence_bindings",
    "attempt_receipt",
    "comparison",
})

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_VALID_BRIDGE_PROVENANCE = frozenset({"universal_axiom", "sourced_rule", "analyst_hypothesis"})
_VALID_ANCHORED_BASIS_KINDS = frozenset({"host_axiom", "sourced_rule", "analyst_hypothesis"})
_VALID_LEDGER_KINDS = frozenset({"literal_partition", "counterfactual_scenario"})
_VALID_AUDIT_PROFILES = frozenset({"legacy-v04", "anchored-v1"})
_VALID_COMPARISON_KINDS = frozenset({"joint_consistency", "compliance", "scenario_feasibility"})
_DENIED_RIGHTS_STATES = frozenset({"forbidden", "revoked", "link-only", "metadata-only", "unknown"})
_FULL_READ_RIGHTS_STATES = frozenset({"full-snapshot-permitted", "transient-analysis"})
_VALID_SPAN_SOURCE_KINDS = frozenset({"body", "feed-fulltext", "official-document", "headline", "translation"})


class CorpusGovernanceError(ASTValidationError):
    """Raised when a corpus manifest violates lineage acyclicity, hash, or rights invariants."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


def _parse_iso_instant(val: str) -> datetime:
    s = val.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    dt = datetime.fromisoformat(s)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def load_trusted_corpus_index(
    manifest_path: str | Path,
    corpus_dir: Optional[str | Path] = None,
    *,
    audit_profile: str = "legacy-v04",
    as_of: Optional[str] = None,
    read_counter: Optional[Dict[str, int]] = None,
) -> Dict[str, Dict[str, Any]]:
    """Loads a verified corpus manifest and cryptographically re-verifies permitted `.clean.txt`
    files on disk. In `anchored-v1`, enforces pre-open rights checks, `as_of` availability cutoffs,
    `evidence-spans`-only zero-fulltext reading, and acyclic `upstream_ref` lineage."""
    if audit_profile not in _VALID_AUDIT_PROFILES:
        raise ASTValidationError(f"Unknown audit_profile: {audit_profile!r}")
    mp = Path(manifest_path).resolve()
    manifest = json.loads(mp.read_text(encoding="utf-8-sig"))
    if corpus_dir is not None:
        cdir = Path(corpus_dir).resolve()
    else:
        subdir_guess = mp.stem.replace("_verified_corpus", "")
        cand = mp.parent.parent / "corpus" / subdir_guess
        if not cand.is_dir() and isinstance(manifest.get("corpus_id"), str):
            cand = mp.parent.parent / "corpus" / manifest["corpus_id"]
        cdir = cand.resolve()

    docs = manifest.get("documents", [])
    needs_full_dir = (audit_profile == "legacy-v04") or any(
        isinstance(d, Mapping) and str(d.get("rights_state", "full-snapshot-permitted")).strip() in _FULL_READ_RIGHTS_STATES
        for d in docs
    )
    if needs_full_dir and not cdir.is_dir():
        raise ASTValidationError(f"Trusted corpus directory not found for manifest `{mp.name}`: {cdir}")

    if audit_profile == "legacy-v04":
        index: Dict[str, Dict[str, Any]] = {}
        for doc in docs:
            did = str(doc["doc_id"])
            clean_p = cdir / f"{did}.clean.txt"
            if not clean_p.is_file():
                raise ASTValidationError(f"Missing `.clean.txt` for `{did}` in `{cdir}`")
            clean_bytes = clean_p.read_bytes()
            if read_counter is not None:
                read_counter[did] = read_counter.get(did, 0) + 1
            actual_clean_sha = hashlib.sha256(clean_bytes).hexdigest()
            if actual_clean_sha != doc.get("clean_sha256"):
                raise ASTValidationError(
                    f"Corpus SHA-256 mismatch on `{did}.clean.txt`: expected {doc.get('clean_sha256')}, got {actual_clean_sha}"
                )
            raw_p = cdir / f"{did}.raw.html"
            if raw_p.is_file() and "raw_sha256" in doc:
                actual_raw_sha = hashlib.sha256(raw_p.read_bytes()).hexdigest()
                if actual_raw_sha != doc["raw_sha256"]:
                    raise ASTValidationError(
                        f"Corpus SHA-256 mismatch on `{did}.raw.html`: expected {doc['raw_sha256']}, got {actual_raw_sha}"
                    )
            index[did] = {
                "clean_text": clean_bytes.decode("utf-8"),
                "clean_sha256": actual_clean_sha,
                "meta": doc,
            }
        return index

    # ---- anchored-v1: lineage acyclicity + pre-read rights & as_of enforcement ----
    as_of_dt = _parse_iso_instant(as_of) if as_of is not None else None
    doc_map: Dict[str, Mapping[str, Any]] = {}
    for doc in docs:
        did = str(doc.get("doc_id", "")).strip()
        if not did or did in doc_map:
            raise CorpusGovernanceError("EXACT_SOURCE_REF_UNPROVEN", f"Missing or duplicate doc_id in manifest: {did!r}")
        doc_map[did] = doc

    # Check upstream_ref existence & acyclicity
    lineage_roots: Dict[str, Optional[str]] = {}
    for did, doc in doc_map.items():
        seen_chain: List[str] = []
        cur: Optional[str] = did
        while cur is not None:
            if cur in seen_chain:
                raise CorpusGovernanceError(
                    "REJECTED_LINEAGE_CYCLE",
                    f"Derivative `upstream_ref` cycle detected in corpus manifest: {seen_chain + [cur]}",
                )
            seen_chain.append(cur)
            cur_doc = doc_map.get(cur)
            if cur_doc is None:
                raise CorpusGovernanceError(
                    "REJECTED_LINEAGE_CYCLE",
                    f"`upstream_ref` target `{cur}` does not exist in corpus manifest",
                )
            up = cur_doc.get("upstream_ref")
            cur = str(up).strip() if up is not None and str(up).strip() else None
        root_id = seen_chain[-1]
        root_status = str(doc_map[root_id].get("upstream_status", "unknown")).strip()
        lineage_roots[did] = root_id if root_status in ("primary", "independent") else None

    index = {}
    for did, doc in doc_map.items():
        rights = str(doc.get("rights_state", "full-snapshot-permitted")).strip()
        # 1. Rights check strictly precedes payload opening AND overrides historical as_of!
        if rights in _DENIED_RIGHTS_STATES:
            index[did] = {
                "clean_text": None,
                "clean_sha256": None,
                "meta": doc,
                "access_denied_code": "SOURCE_RIGHTS_DENIED",
                "approved_segments": {},
                "lineage_root": lineage_roots[did],
            }
            continue

        # 2. Availability clock check precedes payload opening
        if as_of_dt is not None:
            raw_avail = doc.get("available_at")
            if not isinstance(raw_avail, str) or not raw_avail.strip():
                index[did] = {
                    "clean_text": None,
                    "clean_sha256": None,
                    "meta": doc,
                    "access_denied_code": "SOURCE_NOT_AVAILABLE_AS_OF",
                    "approved_segments": {},
                    "lineage_root": lineage_roots[did],
                }
                continue
            avail_dt = _parse_iso_instant(raw_avail)
            if avail_dt > as_of_dt:
                index[did] = {
                    "clean_text": None,
                    "clean_sha256": None,
                    "meta": doc,
                    "access_denied_code": "SOURCE_NOT_AVAILABLE_AS_OF",
                    "approved_segments": {},
                    "lineage_root": lineage_roots[did],
                }
                continue

        # 3. `evidence-spans` mode: verify pre-approved segment hashes ONLY; zero full-file read!
        if rights == "evidence-spans":
            approved_segs: Dict[str, Dict[str, Any]] = {}
            for seg in doc.get("segments", []):
                seg_id = str(seg.get("segment_id", "")).strip()
                qt = seg.get("quote")
                qsha = seg.get("quote_sha256")
                if not seg_id or not isinstance(qt, str) or not qt or not isinstance(qsha, str):
                    raise CorpusGovernanceError(
                        "EXACT_SOURCE_REF_UNPROVEN",
                        f"Invalid approved segment in `evidence-spans` doc `{did}`",
                    )
                if hashlib.sha256(qt.encode("utf-8")).hexdigest() != qsha:
                    raise CorpusGovernanceError(
                        "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH",
                        f"Segment SHA-256 mismatch in `{did}` segment `{seg_id}`",
                    )
                approved_segs[seg_id] = dict(seg)
            index[did] = {
                "clean_text": None,
                "clean_sha256": None,
                "meta": doc,
                "access_denied_code": None,
                "approved_segments": approved_segs,
                "lineage_root": lineage_roots[did],
            }
            continue

        if rights not in _FULL_READ_RIGHTS_STATES:
            index[did] = {
                "clean_text": None,
                "clean_sha256": None,
                "meta": doc,
                "access_denied_code": "SOURCE_RIGHTS_DENIED",
                "approved_segments": {},
                "lineage_root": lineage_roots[did],
            }
            continue

        clean_p = cdir / f"{did}.clean.txt"
        if not clean_p.is_file():
            raise ASTValidationError(f"Missing `.clean.txt` for `{did}` in `{cdir}`")
        clean_bytes = clean_p.read_bytes()
        if read_counter is not None:
            read_counter[did] = read_counter.get(did, 0) + 1
        actual_clean_sha = hashlib.sha256(clean_bytes).hexdigest()
        if actual_clean_sha != doc.get("clean_sha256"):
            raise ASTValidationError(
                f"Corpus SHA-256 mismatch on `{did}.clean.txt`: expected {doc.get('clean_sha256')}, got {actual_clean_sha}"
            )
        raw_p = cdir / f"{did}.raw.html"
        if raw_p.is_file() and "raw_sha256" in doc:
            actual_raw_sha = hashlib.sha256(raw_p.read_bytes()).hexdigest()
            if actual_raw_sha != doc["raw_sha256"]:
                raise ASTValidationError(
                    f"Corpus SHA-256 mismatch on `{did}.raw.html`: expected {doc['raw_sha256']}, got {actual_raw_sha}"
                )
        seg_ranges: Dict[str, Dict[str, Any]] = {}
        for seg in doc.get("segments", []):
            if isinstance(seg, Mapping) and seg.get("segment_id"):
                seg_ranges[str(seg["segment_id"])] = dict(seg)
        index[did] = {
            "clean_text": clean_bytes.decode("utf-8"),
            "clean_sha256": actual_clean_sha,
            "meta": doc,
            "access_denied_code": None,
            "approved_segments": seg_ranges,
            "lineage_root": lineage_roots[did],
        }

    proven_roots = {
        entry["lineage_root"]
        for entry in index.values()
        if entry.get("access_denied_code") is None and entry.get("lineage_root") is not None
    }
    proven_chain_count = len(proven_roots)
    for entry in index.values():
        entry["corpus_proven_independent_chains"] = proven_chain_count
    return index


def _norm_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def _check_corpus_offsets_grounded(
    doc_id: Any,
    offsets: Any,
    trusted_corpus: Mapping[str, Dict[str, Any]],
    submitted_text: str,
    side_label: str,
    require_nonempty: bool,
) -> Tuple[Optional[str], Optional[str]]:
    """Verifies `doc_id` (side-level or per-span) and exact character slices `clean_text[start:end] == quote`."""
    if not require_nonempty and doc_id is None and offsets is None:
        return None, None
    if not isinstance(offsets, list) or (require_nonempty and len(offsets) == 0):
        return f"`{side_label}_span_offsets` must be a non-empty list in corpus-verified mode", None
    resolved_texts: List[str] = []
    if doc_id is not None:
        if not isinstance(doc_id, str) or doc_id not in trusted_corpus:
            return f"`{side_label}_doc_id` not in trusted corpus: {doc_id!r}", None
    for idx, item in enumerate(offsets):
        if not isinstance(item, Mapping):
            return f"`{side_label}_span_offsets[{idx}]` must be an object", None
        item_did = item.get("doc_id", doc_id)
        if not isinstance(item_did, str) or item_did not in trusted_corpus:
            return f"`{side_label}_span_offsets[{idx}].doc_id` missing or not in trusted corpus: {item_did!r}", None
        official_text = trusted_corpus[item_did]["clean_text"]
        st = item.get("start")
        en = item.get("end")
        qt = item.get("quote")
        if isinstance(st, bool) or isinstance(en, bool) or not isinstance(st, int) or not isinstance(en, int):
            return f"`{side_label}_span_offsets[{idx}]` requires integer `start` and `end`", None
        if not isinstance(qt, str) or not qt:
            return f"`{side_label}_span_offsets[{idx}].quote` must be a non-empty string", None
        if st < 0 or en <= st or en > len(official_text):
            return f"`{side_label}_span_offsets[{idx}]` slice [{st}:{en}] out of bounds for `{item_did}`", None
        actual_slice = official_text[st:en]
        if actual_slice != qt:
            return (
                f"Offset mismatch in `{item_did}`[{st}:{en}]: expected quote {qt[:60]!r}, found {actual_slice[:60]!r}",
                None,
            )
        resolved_texts.append(official_text)
    joined_official = "\n\n".join(dict.fromkeys(resolved_texts)) if resolved_texts else None
    return None, joined_official


def _valid_day(value: Any) -> bool:
    if not isinstance(value, str) or not _ISO_DATE_RE.fullmatch(value):
        return False
    try:
        datetime.fromisoformat(value)
        return True
    except ValueError:
        return False


def _validate_claim_metadata_list(
    raw_meta: Any,
    expected_len: int,
    field_name: str,
    strict_governance: bool,
) -> Tuple[Optional[List[Mapping[str, Any]]], Optional[str]]:
    if raw_meta is None:
        if strict_governance and expected_len > 0:
            return None, f"`{field_name}` required in strict_governance mode for {expected_len} source claim(s)"
        return None, None
    if not isinstance(raw_meta, list):
        return None, f"`{field_name}` must be a list of metadata objects"
    if strict_governance and len(raw_meta) != expected_len:
        return None, f"`{field_name}` length ({len(raw_meta)}) must match source claims count ({expected_len})"
    out: List[Mapping[str, Any]] = []
    for idx, m in enumerate(raw_meta):
        if not isinstance(m, Mapping):
            return None, f"`{field_name}[{idx}]` must be an object"
        spk = m.get("speaker")
        udate = m.get("utterance_date")
        vw = m.get("validity_window")
        if strict_governance:
            if not isinstance(spk, str) or not spk.strip():
                return None, f"`{field_name}[{idx}].speaker` must be a non-empty string"
            if not _valid_day(udate):
                return None, f"`{field_name}[{idx}].utterance_date` must be YYYY-MM-DD"
            if not isinstance(vw, Mapping) or ("start" not in vw and "end" not in vw):
                return None, f"`{field_name}[{idx}].validity_window` must specify `start`/`end`"
        if isinstance(vw, Mapping):
            s_d = vw.get("start")
            e_d = vw.get("end")
            if s_d is not None and (not _valid_day(s_d)):
                return None, f"`{field_name}[{idx}].validity_window.start` must be YYYY-MM-DD or null"
            if e_d is not None and (not _valid_day(e_d)):
                return None, f"`{field_name}[{idx}].validity_window.end` must be YYYY-MM-DD or null"
            if isinstance(s_d, str) and isinstance(e_d, str) and e_d < s_d:
                return None, f"`{field_name}[{idx}].validity_window` end `{e_d}` precedes start `{s_d}`"
        out.append(m)
    return out, None


def _resolve_focus(
    comp: Mapping[str, Any],
    sources: Mapping[str, Sequence[Formula]],
    by_id: Mapping[str, Tuple[str, int]],
) -> Optional[Tuple[str, int]]:
    """Return the unique source position, independent of purification or formula equality."""
    ptr, cid = comp.get("focus_ptr"), comp.get("focus_claim_id")
    position = None
    if ptr is not None:
        match = re.fullmatch(r"(v[12])_source_claims\[([0-9]+)\]", ptr) if isinstance(ptr, str) else None
        if not match:
            raise ValueError("Invalid focus_ptr")
        side, digits = match.groups()
        digits = digits.lstrip("0") or "0"
        size = len(sources[side])
        if len(digits) > len(str(size)) or int(digits) >= size:
            raise ValueError("focus_ptr outside source claims")
        position = (side, int(digits))
    if cid is not None:
        target = by_id.get(cid.strip()) if isinstance(cid, str) else None
        if target is None or (position is not None and position != target):
            raise ValueError("focus_claim_id missing or disagrees with focus_ptr")
        position = target
    return position


@dataclass(frozen=True)
class UniversalVerificationResult:
    sample_id: str
    lang: str
    gate_status: str
    purification_blocked: bool
    purification_countermodels: Tuple[str, ...]
    verdict_without_bridge: str
    verdict_with_bridge: str
    v1_consistent_with_bridge: Optional[bool]
    v2_consistent_with_bridge: Optional[bool]
    conservation_overflow_codes: Tuple[str, ...]
    final_verdict: str
    diagnostic_detail: str
    purification_status: str = "NO_PURIFICATION_SUBMITTED"
    stratified_verdict: str = "UNDETERMINED"
    bridge_classification: str = "NONE"
    conservation_ledger_details: Tuple[Dict[str, Any], ...] = ()
    evidence_grounding_status: str = "UNANCHORED"
    solver_receipts: Dict[str, Any] = field(default_factory=dict)
    attribution_status: str = "NOT_APPLICABLE"
    attribution_blockers: Tuple[str, ...] = ()


def _build_solver_lane_receipt(
    formulas: Sequence[Formula],
    eval_rec: Any,
    used_rule_refs: Sequence[str],
    *,
    evaluated: bool = True,
    monotonic_unsat_from: Optional[str] = None,
    trigger_query: bool = False,
) -> Dict[str, Any]:
    verd = eval_rec.verdict if eval_rec is not None else None
    lane: Dict[str, Any] = {
        "evaluated": evaluated,
        "effective_input_hash": canonical_formula_seq_sha256(formulas),
        "used_rule_refs": list(used_rule_refs),
        "verdict": verd.value if verd is not None else None,
        "typed_model": None,
    }
    if trigger_query:
        # The last hashed formula is the conclusion, not an additional premise.
        lane["query_kind"] = "ENTAILMENT"
    if monotonic_unsat_from is not None:
        lane.update(
            evaluated=evaluated and eval_rec is not None,
            verdict="INCONSISTENT",
            witness_kind="MONOTONIC_SUPERSET_OF_PROVEN_UNSAT",
            unsat_subset_lane=monotonic_unsat_from,
        )
    elif not evaluated:
        lane.update(verdict=None, witness_kind="NOT_EVALUATED")
    elif eval_rec is None:
        lane.update(verdict="CONSISTENT", witness_kind="EMPTY_FORMULA_SET")
    elif verd in (QueryVerdict.CONSISTENT, QueryVerdict.NOT_ENTAILED, QueryVerdict.REFUTED) and eval_rec.countermodel is not None:
        lane.update(witness_kind="TYPED_FINITE_MODEL", typed_model=countermodel_to_dict(eval_rec.countermodel))
    elif verd in (QueryVerdict.ENTAILED, QueryVerdict.INCONSISTENT):
        proof = getattr(eval_rec, "proof_certificate", None)
        verified = False
        if proof is not None:
            if trigger_query and verd == QueryVerdict.ENTAILED:
                verified, _ = verify_evaluation_receipt_proof(
                    premises=formulas[:-1], conclusion=formulas[-1], receipt=eval_rec,
                    domain_mode=_TRIGGER_DOMAIN, epistemic_system=_TRIGGER_SYSTEM,
                )
            elif not trigger_query and verd == QueryVerdict.INCONSISTENT:
                verified, _ = verify_tableau_closure_proof(
                    [(True, f) for f in formulas], proof, expected_query_kind="CONSISTENCY_UNSAT"
                )
        fallback = "RECOMPUTABLE_ENTAILMENT_QUERY" if trigger_query else "RECOMPUTABLE_UNSAT_INPUT"
        lane["witness_kind"] = "INDEPENDENTLY_VERIFIED_TABLEAU_CLOSURE" if verified else fallback
        lane["solver_config"] = {
            "engine": "L0_bounded_tableau_and_finite_kripke",
            "independent_proof_cert": verified,
            "verification_scope": "in_process_proofcheck" if verified else "recompute_from_input",
            "proof_tree_exported": False,
            "proof_fragment": proof.fragment if verified and proof is not None else None,
        }
    else:
        lane["witness_kind"] = "HORIZON_UNDETERMINED"
    return lane


def _verify_anchored_bridge_specs(
    bridges: Sequence[Formula],
    raw_specs: Any,
    trusted_rules: Optional[Mapping[str, Mapping[str, Any]]],
) -> Tuple[Optional[str], Optional[str], List[Formula], List[str], bool]:
    """Dereferences each bridge in `anchored-v1` against host `trusted_rules`.
    Outermost `ForAll` NEVER grants automatic axiom status without a verified rule entry!
    Returns `(err_code, err_msg, proven_bridges, used_rule_refs, has_analyst_hypothesis)`."""
    if not bridges:
        return None, None, [], [], False
    if not isinstance(raw_specs, list) or len(raw_specs) != len(bridges):
        return (
            "BRIDGE_BASIS_UNPROVEN",
            f"`anchored-v1` requires `bridge_specs` of exact length {len(bridges)} matching `candidate_bridges`",
            [],
            [],
            False,
        )
    proven_bridges: List[Formula] = []
    used_refs: List[str] = []
    has_hyp = False
    for idx, (bfm, sp) in enumerate(zip(bridges, raw_specs)):
        if not isinstance(sp, Mapping):
            return "BRIDGE_BASIS_UNPROVEN", f"`bridge_specs[{idx}]` must be an object", [], [], False
        expected_ptr = f"candidate_bridges[{idx}]"
        if sp.get("bridge_ptr") != expected_ptr:
            return (
                "BRIDGE_BASIS_UNPROVEN",
                f"`bridge_specs[{idx}].bridge_ptr` must be `{expected_ptr}`",
                [],
                [],
                False,
            )
        bkind = sp.get("basis_kind")
        if not isinstance(bkind, str) or bkind not in _VALID_ANCHORED_BASIS_KINDS:
            return (
                "BRIDGE_BASIS_UNPROVEN",
                f"`bridge_specs[{idx}].basis_kind` must be one of {sorted(_VALID_ANCHORED_BASIS_KINDS)}",
                [],
                [],
                False,
            )
        actual_sha = canonical_formula_sha256(bfm)
        if sp.get("formula_sha256") != actual_sha:
            return (
                "BRIDGE_BASIS_UNPROVEN",
                f"`bridge_specs[{idx}].formula_sha256` does not match canonical AST digest",
                [],
                [],
                False,
            )
        if bkind == "analyst_hypothesis":
            has_hyp = True
            continue

        rref = sp.get("rule_ref")
        if not isinstance(rref, str) or not rref.strip() or trusted_rules is None or rref not in trusted_rules:
            return (
                "BRIDGE_BASIS_UNPROVEN",
                f"Bridge `{expected_ptr}` claims `{bkind}` but `rule_ref` `{rref}` is absent from host `trusted_rules`",
                [],
                [],
                False,
            )
        host_entry = trusted_rules[rref]
        if not isinstance(host_entry, Mapping):
            return "BRIDGE_BASIS_UNPROVEN", f"Invalid host rule entry for `{rref}`", [], [], False
        if host_entry.get("basis_kind") != bkind:
            return (
                "BRIDGE_BASIS_UNPROVEN",
                f"Rule `{rref}` basis_kind mismatch: proposal={bkind!r}, host={host_entry.get('basis_kind')!r}",
                [],
                [],
                False,
            )
        host_sha = host_entry.get("formula_sha256")
        if "formula" in host_entry:
            host_fm = formula_from_dict(host_entry["formula"])
            recomputed_host_sha = canonical_formula_sha256(host_fm)
            if host_sha is not None and host_sha != recomputed_host_sha:
                return "BRIDGE_BASIS_UNPROVEN", f"Corrupted host rule entry `{rref}`", [], [], False
            host_sha = recomputed_host_sha
        if host_sha != actual_sha:
            return (
                "BRIDGE_BASIS_UNPROVEN",
                f"Submitted bridge AST does not match registered rule `{rref}` SHA-256",
                [],
                [],
                False,
            )
        proven_bridges.append(bfm)
        used_refs.append(rref)

    return None, None, proven_bridges, used_refs, has_hyp


def _verify_anchored_v1_evidence(
    obj: Mapping[str, Any],
    v1_src_len: int,
    v2_src_len: int,
    trusted_corpus: Optional[Mapping[str, Dict[str, Any]]],
) -> Tuple[Optional[str], Optional[str], Dict[str, Dict[str, Any]]]:
    """Enforces fine-grained item-level evidence binding (`anchored-v1` profile):
    every `source_claim`, `total_bound`, and `part.value` must bind to a verified span with
    exact revision, Unicode code-point half-open slice, SHA-256, rights clearance, and non-headline/original-lang rules."""
    if trusted_corpus is None:
        return "EXACT_SOURCE_REF_UNPROVEN", "`anchored-v1` requires a trusted `corpus_manifest`", {}

    verified_spans: Dict[str, Dict[str, Any]] = {}
    for side_label in ("v1", "v2"):
        side_doc_id = obj.get(f"{side_label}_doc_id")
        if side_doc_id is not None:
            if not isinstance(side_doc_id, str) or side_doc_id not in trusted_corpus:
                return "EXACT_SOURCE_REF_UNPROVEN", f"`{side_label}_doc_id` not in trusted corpus: {side_doc_id!r}", {}
            denied = trusted_corpus[side_doc_id].get("access_denied_code")
            if denied:
                return str(denied), f"Access denied on `{side_doc_id}`: {denied}", {}

        raw_offsets = obj.get(f"{side_label}_span_offsets")
        if raw_offsets is None:
            continue
        if not isinstance(raw_offsets, list):
            return "EXACT_SOURCE_REF_UNPROVEN", f"`{side_label}_span_offsets` must be a list", {}

        for idx, item in enumerate(raw_offsets):
            if not isinstance(item, Mapping):
                return "EXACT_SOURCE_REF_UNPROVEN", f"`{side_label}_span_offsets[{idx}]` must be an object", {}
            did = item.get("doc_id", side_doc_id)
            if not isinstance(did, str) or did not in trusted_corpus:
                return "EXACT_SOURCE_REF_UNPROVEN", f"`{side_label}_span_offsets[{idx}].doc_id` unproven: {did!r}", {}
            doc_entry = trusted_corpus[did]
            denied = doc_entry.get("access_denied_code")
            if denied:
                return str(denied), f"Access denied on `{did}`: {denied}", {}

            doc_meta = doc_entry["meta"]
            span_id = item.get("span_id")
            if not isinstance(span_id, str) or not span_id.strip() or span_id in verified_spans:
                return "EXACT_SOURCE_REF_UNPROVEN", f"Missing or duplicate `span_id`: {span_id!r}", {}
            rev_id = item.get("revision_id")
            expected_rev = doc_meta.get("revision_id")
            if not isinstance(rev_id, str) or not rev_id.strip() or rev_id != expected_rev:
                return (
                    "EXACT_SOURCE_REF_UNPROVEN",
                    f"Revision mismatch for `{did}`: span has {rev_id!r}, manifest has {expected_rev!r}",
                    {},
                )

            skind = item.get("source_kind", "body")
            if not isinstance(skind, str) or skind not in _VALID_SPAN_SOURCE_KINDS or skind == "translation":
                return "EXACT_SOURCE_REF_UNPROVEN", f"Disallowed or non-primary `source_kind`: {skind!r}", {}

            orig_lang = item.get("original_lang")
            doc_lang = doc_meta.get("lang")
            if not isinstance(orig_lang, str) or not orig_lang.strip() or (doc_lang and orig_lang != doc_lang):
                return (
                    "EXACT_SOURCE_REF_UNPROVEN",
                    f"Original language mismatch on `{did}`: span={orig_lang!r}, doc={doc_lang!r}",
                    {},
                )

            qt = item.get("quote")
            qsha = item.get("quote_sha256")
            st = item.get("start")
            en = item.get("end")
            if (
                not isinstance(qt, str)
                or not qt
                or not isinstance(qsha, str)
                or isinstance(st, bool)
                or isinstance(en, bool)
                or not isinstance(st, int)
                or not isinstance(en, int)
            ):
                return "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH", f"Malformed offset/quote/hash in `{span_id}`", {}

            if hashlib.sha256(qt.encode("utf-8")).hexdigest() != qsha:
                return "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH", f"`quote_sha256` mismatch in `{span_id}`", {}

            rights = str(doc_meta.get("rights_state", "full-snapshot-permitted")).strip()
            seg_id = item.get("segment_id")
            approved_segs = doc_entry.get("approved_segments") or {}
            if rights == "evidence-spans":
                if not isinstance(seg_id, str) or seg_id not in approved_segs:
                    return (
                        "EXACT_SOURCE_REF_UNPROVEN",
                        f"`evidence-spans` doc `{did}` requires approved `segment_id`",
                        {},
                    )
                seg = approved_segs[seg_id]
                if seg.get("quote") != qt or seg.get("quote_sha256") != qsha or st != 0 or en != len(qt):
                    return (
                        "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH",
                        f"Span `{span_id}` does not match approved segment `{seg_id}`",
                        {},
                    )
                if seg.get("source_kind", skind) != skind or seg.get("original_lang", orig_lang) != orig_lang:
                    return "EXACT_SOURCE_REF_UNPROVEN", f"Segment kind/lang mismatch on `{seg_id}`", {}
            else:
                official_text = doc_entry.get("clean_text")
                if not isinstance(official_text, str):
                    return "EXACT_SOURCE_REF_UNPROVEN", f"No readable clean_text for `{did}`", {}
                if st < 0 or en <= st or en > len(official_text) or official_text[st:en] != qt:
                    return (
                        "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH",
                        f"Unicode slice mismatch on `{did}`[{st}:{en}]",
                        {},
                    )
                if seg_id is not None:
                    if not isinstance(seg_id, str) or seg_id not in approved_segs:
                        return "EXACT_SOURCE_REF_UNPROVEN", f"Unknown `segment_id` `{seg_id}` on `{did}`", {}
                    seg = approved_segs[seg_id]
                    s_st, s_en = seg.get("start"), seg.get("end")
                    if isinstance(s_st, int) and isinstance(s_en, int) and (st < s_st or en > s_en):
                        return "EXACT_SOURCE_REF_UNPROVEN", f"Span `{span_id}` outside segment `{seg_id}`", {}
                    if seg.get("source_kind", skind) != skind or seg.get("original_lang", orig_lang) != orig_lang:
                        return "EXACT_SOURCE_REF_UNPROVEN", f"Segment kind/lang mismatch on `{seg_id}`", {}
                else:
                    for seg in approved_segs.values():
                        s_st, s_en = seg.get("start"), seg.get("end")
                        if (
                            seg.get("source_kind") == "headline"
                            and isinstance(s_st, int)
                            and isinstance(s_en, int)
                            and not (en <= s_st or st >= s_en)
                            and skind != "headline"
                        ):
                            return (
                                "EXACT_SOURCE_REF_UNPROVEN",
                                f"Span `{span_id}` overlaps headline segment while claiming `{skind}`",
                                {},
                            )

            verified_spans[span_id] = {
                "side": side_label,
                "doc_id": did,
                "source_kind": skind,
                "original_lang": orig_lang,
            }

    required_targets: Dict[str, Optional[str]] = {}
    for i in range(v1_src_len):
        required_targets[f"v1_source_claims[{i}]"] = "v1"
    for j in range(v2_src_len):
        required_targets[f"v2_source_claims[{j}]"] = "v2"

    raw_ledgers = obj.get("conservation_ledgers")
    if isinstance(raw_ledgers, list):
        for k, sp in enumerate(raw_ledgers):
            if isinstance(sp, Mapping):
                required_targets[f"conservation_ledgers[{k}].total_bound"] = None
                pts = sp.get("parts")
                if isinstance(pts, list):
                    for p_idx in range(len(pts)):
                        required_targets[f"conservation_ledgers[{k}].parts[{p_idx}].value"] = None

    raw_bindings = obj.get("evidence_bindings")
    if not required_targets and raw_bindings is None:
        return None, None, verified_spans
    if not isinstance(raw_bindings, list):
        return "REJECTED_UNBOUND_EVIDENCE", "`evidence_bindings` list is required in `anchored-v1`", {}

    raw_m1 = obj.get("v1_claim_metadata")
    raw_m2 = obj.get("v2_claim_metadata")
    bound_targets: set[str] = set()
    for b_idx, b_item in enumerate(raw_bindings):
        if not isinstance(b_item, Mapping):
            return "REJECTED_UNBOUND_EVIDENCE", f"`evidence_bindings[{b_idx}]` must be an object", {}
        tptr = b_item.get("target_ptr")
        sids = b_item.get("span_ids")
        if not isinstance(tptr, str) or tptr not in required_targets:
            return "EXACT_SOURCE_REF_UNPROVEN", f"Unknown or out-of-range `target_ptr`: {tptr!r}", {}
        if not isinstance(sids, list) or len(sids) == 0:
            return "REJECTED_UNBOUND_EVIDENCE", f"`{tptr}` has empty `span_ids`", {}

        expected_side = required_targets[tptr]
        allow_headline = False
        if tptr.startswith("v1_source_claims["):
            c_idx = int(tptr[len("v1_source_claims[") : -1])
            if isinstance(raw_m1, list) and c_idx < len(raw_m1) and isinstance(raw_m1[c_idx], Mapping):
                allow_headline = raw_m1[c_idx].get("claim_scope") == "headline_text"
        elif tptr.startswith("v2_source_claims["):
            c_idx = int(tptr[len("v2_source_claims[") : -1])
            if isinstance(raw_m2, list) and c_idx < len(raw_m2) and isinstance(raw_m2[c_idx], Mapping):
                allow_headline = raw_m2[c_idx].get("claim_scope") == "headline_text"

        for sid_ref in sids:
            if not isinstance(sid_ref, str) or sid_ref not in verified_spans:
                return "EXACT_SOURCE_REF_UNPROVEN", f"`{tptr}` references unproven `span_id`: {sid_ref!r}", {}
            sinfo = verified_spans[sid_ref]
            if expected_side is not None and sinfo["side"] != expected_side:
                return (
                    "EXACT_SOURCE_REF_UNPROVEN",
                    f"`{tptr}` cannot bind cross-side span `{sid_ref}` from `{sinfo['side']}`",
                    {},
                )
            if sinfo["source_kind"] == "headline" and not allow_headline:
                return (
                    "EXACT_SOURCE_REF_UNPROVEN",
                    f"Headline span `{sid_ref}` cannot substantiate body/quantitative target `{tptr}`",
                    {},
                )
        bound_targets.add(tptr)

    missing_targets = set(required_targets.keys()) - bound_targets
    if missing_targets:
        return (
            "REJECTED_UNBOUND_EVIDENCE",
            f"Missing item-level evidence bindings for: {sorted(missing_targets)}",
            {},
        )

    return None, None, verified_spans


def _check_spans_grounded(spans: Any, source_text: str, label: str, require_nonempty: bool) -> Optional[str]:
    if spans is None:
        return f"`{label}` required when side submits claims" if require_nonempty else None
    if not isinstance(spans, list):
        return f"`{label}` must be a list of strings"
    if require_nonempty and len(spans) == 0:
        return f"`{label}` must contain >=1 verbatim evidence span when side submits claims"
    norm_src = _norm_ws(source_text)
    for sp in spans:
        if not isinstance(sp, str) or not sp.strip():
            return f"Empty or non-string span in `{label}`"
        if _norm_ws(sp) not in norm_src:
            return f"Ungrounded span in `{label}`: {sp[:80]!r}"
    return None


def _run_purification_gate(
    side_name: str,
    source_claims: Sequence[Formula],
    purified_claims: Sequence[Formula],
) -> Tuple[Sequence[Formula], str, Optional[str]]:
    """Enforces three-valued lossless conservative purification:
    Returns `(active_claims, status, detail)` where status is one of:
      - `NO_PURIFICATION_SUBMITTED`
      - `ACCEPTED_EQUIVALENT`
      - `BLOCKED_OVERCOMMITMENT` (`S ⊭ A` countermodel found)
      - `NEUTRALIZED_WEAKENING` (`S |= A` but `A ⊭ S`, drops commitment -> kept `S`)
      - `UNDETERMINED_PURIFICATION` (search horizon hit -> safely kept `S`)
    """
    if not purified_claims:
        return source_claims, "NO_PURIFICATION_SUBMITTED", None
    if not source_claims:
        return (
            source_claims,
            "BLOCKED_OVERCOMMITMENT",
            f"{side_name}: proposer invented purified claims from empty source_claims",
        )
    src_conj = conjoin_formulas(source_claims)
    pur_conj = conjoin_formulas(purified_claims)
    st_fwd, cm_fwd, msg_fwd = evaluate_purification_conservativity([src_conj], [pur_conj])
    if st_fwd == "OVERCOMMITTED":
        cm_str = cm_fwd.summary() if cm_fwd is not None else msg_fwd
        return source_claims, "BLOCKED_OVERCOMMITMENT", f"{side_name} overcommitment blocked ({msg_fwd}): {cm_str}"
    if st_fwd != "ENTAILED":
        return (
            source_claims,
            "UNDETERMINED_PURIFICATION",
            f"{side_name} purification conservativity undetermined ({msg_fwd}): kept source_claims",
        )

    st_rev, _, msg_rev = evaluate_purification_conservativity([pur_conj], [src_conj])
    if st_rev == "OVERCOMMITTED":
        return (
            source_claims,
            "NEUTRALIZED_WEAKENING",
            f"{side_name} weakening neutralized: kept full source_claims to prevent conflict erasure",
        )
    if st_rev != "ENTAILED":
        return (
            source_claims,
            "UNDETERMINED_PURIFICATION",
            f"{side_name} reverse equivalence undetermined ({msg_rev}): kept source_claims",
        )
    return purified_claims, "ACCEPTED_EQUIVALENT", None


def _combine_purification_statuses(s1: str, s2: str) -> str:
    priority = (
        "BLOCKED_OVERCOMMITMENT",
        "UNDETERMINED_PURIFICATION",
        "NEUTRALIZED_WEAKENING",
        "ACCEPTED_EQUIVALENT",
        "NO_PURIFICATION_SUBMITTED",
    )
    for p in priority:
        if s1 == p or s2 == p:
            return p
    return "NO_PURIFICATION_SUBMITTED"


def _check_conservation_specs(
    raw_specs: Any,
    allow_l3: bool = True,
) -> Tuple[Tuple[str, ...], Optional[str], str, bool, Tuple[Dict[str, Any], ...]]:
    """Returns `(diagnostic_codes, error_msg, status_tag, is_overflow_counterfactual_only, ledger_details)`."""
    if raw_specs is None:
        return (), None, "OK", False, ()
    if not isinstance(raw_specs, list):
        return (), "`conservation_ledgers` must be a JSON list", "INVALID", False, ()
    if len(raw_specs) == 0:
        return (), None, "OK", False, ()
    if not allow_l3:
        return (
            ("L3_DISABLED_IN_ACADEMIC_L0",),
            "`conservation_ledgers` disabled in `--mode academic-l0` (pure L0 slice)",
            "UNSUPPORTED",
            False,
            (),
        )

    from .invariants import (
        ConservationPart,
        DimensionalConservationLedger,
        InvariantStatus,
        check_conservation_ledger,
    )

    all_codes: List[str] = []
    ledger_details: List[Dict[str, Any]] = []
    overflow_kinds: List[str] = []
    seen_ids: set[str] = set()
    try:
        for idx, sp in enumerate(raw_specs):
            if not isinstance(sp, Mapping):
                return (), f"`conservation_ledgers[{idx}]` must be an object", "INVALID", False, ()
            lkind = str(sp.get("ledger_kind", "literal_partition")).strip()
            if lkind not in _VALID_LEDGER_KINDS:
                return (
                    (),
                    f"`conservation_ledgers[{idx}].ledger_kind` must be one of {sorted(_VALID_LEDGER_KINDS)}",
                    "INVALID",
                    False,
                    (),
                )
            lid = str(sp.get("ledger_id", f"led_{idx}")).strip() or f"led_{idx}"
            if lid in seen_ids:
                return (), f"Duplicate `ledger_id`: {lid!r}", "INVALID", False, ()
            seen_ids.add(lid)
            unit = str(sp.get("unit", "")).strip()
            bound = sp.get("total_bound")
            if isinstance(bound, bool) or not isinstance(bound, (int, float, Decimal)):
                return (), f"`conservation_ledgers[{idx}].total_bound` must be numeric", "INVALID", False, ()
            tol = sp.get("tolerance", Decimal("0"))
            if isinstance(tol, bool) or not isinstance(tol, (int, float, Decimal)):
                return (), f"`conservation_ledgers[{idx}].tolerance` must be numeric", "INVALID", False, ()
            allow_neg = sp.get("allow_negative", False)
            if not isinstance(allow_neg, bool):
                return (), f"`conservation_ledgers[{idx}].allow_negative` must be boolean", "INVALID", False, ()
            disjoint = sp.get("disjoint_partition", True)
            if not isinstance(disjoint, bool):
                return (), f"`conservation_ledgers[{idx}].disjoint_partition` must be boolean", "INVALID", False, ()

            raw_parts = sp.get("parts", [])
            if not isinstance(raw_parts, list) or not raw_parts:
                return (), f"`conservation_ledgers[{idx}].parts` must be a non-empty list", "INVALID", False, ()
            parts = []
            for p_idx, pt in enumerate(raw_parts):
                if not isinstance(pt, Mapping):
                    return (), f"`parts[{p_idx}]` must be an object", "INVALID", False, ()
                val = pt.get("value")
                if isinstance(val, bool) or not isinstance(val, (int, float, Decimal)):
                    return (), f"`parts[{p_idx}].value` must be numeric", "INVALID", False, ()
                parts.append(ConservationPart(
                    str(pt.get("name", f"p_{p_idx}")),
                    val,
                    str(pt.get("claim_id", f"c_{p_idx}")),
                ))

            inv_status, inv_diags = check_conservation_ledger(
                DimensionalConservationLedger(
                    ledger_id=lid,
                    unit=unit,
                    total_bound=bound,
                    bound_source_id=str(sp.get("bound_source_id", "bound_0")),
                    parts=tuple(parts),
                    allow_negative=allow_neg,
                    disjoint_partition=disjoint,
                    tolerance=tol,
                )
            )

            item_codes = tuple(d.code for d in inv_diags)
            all_codes.extend(item_codes)
            if inv_status == InvariantStatus.INVALID_INPUT:
                return tuple(all_codes), f"L3 invalid conservation input: {item_codes}", "INVALID", False, ()
            if inv_status == InvariantStatus.UNSUPPORTED:
                return tuple(all_codes), f"L3 unsupported conservation partition: {item_codes}", "UNSUPPORTED", False, ()

            overflowed = "E05_CONSERVATION_OVERFLOW" in item_codes
            if overflowed:
                overflow_kinds.append(lkind)
            overflow_diags = [d for d in inv_diags if d.code == "E05_CONSERVATION_OVERFLOW"]
            min_status = overflow_diags[0].minimality_status if overflow_diags else "NOT_APPLICABLE"
            raw_witness = list(overflow_diags[0].minimal_witness_ids) if overflow_diags else []
            ledger_details.append({
                "ledger_id": lid,
                "ledger_kind": lkind,
                "overflow": overflowed,
                "diagnostic_codes": list(item_codes),
                "minimality_status": min_status,
                "minimal_witness_ids": raw_witness if min_status == "CERTIFIED_SUBSET_MINIMAL" else [],
                "unproven_witness_ids": [] if min_status in ("CERTIFIED_SUBSET_MINIMAL", "NOT_APPLICABLE") else raw_witness,
            })

        cf_only = bool(overflow_kinds) and all(k == "counterfactual_scenario" for k in overflow_kinds)
        return tuple(all_codes), None, "OK", cf_only, tuple(ledger_details)
    except (ValueError, OverflowError) as exc:
        return (), f"Invalid conservation spec: {exc}", "INVALID", False, ()


def _validate_attempt_receipt(raw_rcpt: Any) -> Tuple[Optional[str], Optional[str]]:
    """Enforces ModelProtocolReceipt invariants:
    - `request_id`, `model_version` non-empty strings; `input_sha256`, `protocol_sha256` 64-hex;
    - `attempt_index` positive integer >= 1;
    - STRICT XOR between `accepted_proposal_sha256` (64-hex) and `failure_code` (non-empty str);
    - Any receipt carrying a `failure_code` is strictly barred from supporting a proposal."""
    if raw_rcpt is None:
        return None, None
    if not isinstance(raw_rcpt, Mapping):
        return "REJECTED_INVALID_ATTEMPT_RECEIPT", "`attempt_receipt` must be a JSON object"
    req_id = raw_rcpt.get("request_id")
    mver = raw_rcpt.get("model_version")
    in_sha = raw_rcpt.get("input_sha256")
    pr_sha = raw_rcpt.get("protocol_sha256")
    att_idx = raw_rcpt.get("attempt_index")
    if (
        not isinstance(req_id, str)
        or not req_id.strip()
        or not isinstance(mver, str)
        or not mver.strip()
        or not isinstance(in_sha, str)
        or not _HEX64_RE.match(in_sha)
        or not isinstance(pr_sha, str)
        or not _HEX64_RE.match(pr_sha)
        or isinstance(att_idx, bool)
        or not isinstance(att_idx, int)
        or att_idx < 1
    ):
        return "REJECTED_INVALID_ATTEMPT_RECEIPT", "Malformed `attempt_receipt` header fields"

    acc_sha = raw_rcpt.get("accepted_proposal_sha256")
    fail_code = raw_rcpt.get("failure_code")
    if acc_sha is not None and (not isinstance(acc_sha, str) or not _HEX64_RE.match(acc_sha)):
        return "REJECTED_INVALID_ATTEMPT_RECEIPT", "`accepted_proposal_sha256` must be 64-hex or null"
    if fail_code is not None and (not isinstance(fail_code, str) or not fail_code.strip()):
        return "REJECTED_INVALID_ATTEMPT_RECEIPT", "`failure_code` must be a non-empty string or null"

    has_acc = acc_sha is not None
    has_fail = fail_code is not None
    if has_acc == has_fail:
        return (
            "REJECTED_INVALID_ATTEMPT_RECEIPT",
            "`attempt_receipt` requires strictly one of `accepted_proposal_sha256` or `failure_code` (XOR)",
        )
    if has_fail:
        return (
            "REJECTED_FAILED_ATTEMPT_RECEIPT",
            f"Failed model attempt receipt (`{fail_code}`) cannot substantiate a proposal",
        )
    return None, None


def _validate_comparison_protocol(
    raw_comp: Any,
    expected_comp: Optional[Mapping[str, Any]],
    raw_ledgers: Any,
) -> Tuple[Optional[Mapping[str, Any]], Optional[str], Optional[str], Optional[str]]:
    """Validates query `comparison` protocol, host-frozen `expected_comparison` alignment,
    `required_identity_pairs` mandatory coreference, and `scenario_feasibility` quantity roles.
    Returns `(effective_comp, gate_status, final_verdict, detail)`."""
    comp = expected_comp if expected_comp is not None else raw_comp
    if expected_comp is not None and raw_comp is not None:
        if not isinstance(raw_comp, Mapping):
            return None, "REJECTED_MALFORMED_RECORD", "ABSTAIN_INVALID_PROPOSAL", "`comparison` must be an object"
        # Only a redundant selector may be added. Its referent is checked against
        # the host focus after source claims and their metadata have been validated.
        redundant = set()
        if expected_comp.get("kind") == "compliance" and any(
            expected_comp.get(k) is not None for k in ("focus_ptr", "focus_claim_id")
        ):
            redundant = {"focus_ptr", "focus_claim_id"} - expected_comp.keys()
        if {k: v for k, v in raw_comp.items() if k not in redundant} != expected_comp:
            return None, "REJECTED_QUERY_PROTOCOL_MISMATCH", "ABSTAIN_INVALID_PROPOSAL", "Proposal altered host comparison"

    if comp is None:
        return None, None, None, None
    if not isinstance(comp, Mapping):
        return None, "REJECTED_MALFORMED_RECORD", "ABSTAIN_INVALID_PROPOSAL", "`comparison` must be an object"

    kind = comp.get("kind")
    if not isinstance(kind, str) or kind not in _VALID_COMPARISON_KINDS:
        return (
            None,
            "UNSUPPORTED_QUERY_KIND",
            "ABSTAIN_UNSUPPORTED",
            f"Unsupported comparison query kind: {kind!r}",
        )

    req_pairs = comp.get("required_identity_pairs")
    if req_pairs is not None:
        if not isinstance(req_pairs, list):
            return (
                None,
                "REJECTED_MALFORMED_RECORD",
                "ABSTAIN_INVALID_PROPOSAL",
                "`required_identity_pairs` must be a list",
            )
        pair_ids = set()
        for p_idx, pair in enumerate(req_pairs):
            if not isinstance(pair, Mapping):
                return (
                    None,
                    "REJECTED_MALFORMED_RECORD",
                    "ABSTAIN_INVALID_PROPOSAL",
                    f"`required_identity_pairs[{p_idx}]` must be an object",
                )
            pair_id = pair.get("pair_id")
            if pair_id is not None:
                if not isinstance(pair_id, str) or pair_id in pair_ids:
                    return None, "REJECTED_MALFORMED_RECORD", "ABSTAIN_INVALID_PROPOSAL", "Invalid or duplicate pair_id"
                pair_ids.add(pair_id)
        for p_idx, pair in enumerate(req_pairs):
            st = str(pair.get("status", "unresolved")).strip()
            if st != "proven":
                return (
                    None,
                    "ABSTAINED_UNRESOLVED_COREFERENCE",
                    "ABSTAIN_MISSING_COREFERENCE",
                    f"Required identity pair `{pair.get('pair_id', p_idx)}` has status `{st}`",
                )

    if kind == "scenario_feasibility":
        q_roles = comp.get("quantity_roles")
        if not isinstance(q_roles, list) or len(q_roles) == 0 or not isinstance(raw_ledgers, list) or len(raw_ledgers) == 0:
            return (
                None,
                "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                "`scenario_feasibility` requires non-empty `conservation_ledgers` and `comparison.quantity_roles`",
            )
        led_by_id = {
            str(sp.get("ledger_id", f"led_{i}")): sp
            for i, sp in enumerate(raw_ledgers)
            if isinstance(sp, Mapping)
        }
        covered_cf: set[str] = set()
        for r_item in q_roles:
            if not isinstance(r_item, Mapping):
                return (
                    None,
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    "Malformed item in `quantity_roles`",
                )
            lid = str(r_item.get("ledger_id", ""))
            assump = r_item.get("scenario_assumption_ref")
            b_ref = r_item.get("bound_ref")
            p_refs = r_item.get("part_refs")
            if (
                lid not in led_by_id
                or not isinstance(assump, str)
                or not assump.strip()
                or not isinstance(b_ref, Mapping)
                or b_ref.get("declared_role") != "upper_bound"
                or not isinstance(p_refs, list)
                or len(p_refs) == 0
                or any(not isinstance(pr, Mapping) or pr.get("declared_role") != "demand_or_part" for pr in p_refs)
            ):
                return (
                    None,
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    f"Unproven or swapped bound/part role on ledger `{lid}`",
                )
            sp_led = led_by_id[lid]
            b_val = to_exact_decimal(b_ref.get("value"))  # type: ignore[arg-type]
            led_b = to_exact_decimal(sp_led.get("total_bound"))  # type: ignore[arg-type]
            p_vals_opt = [to_exact_decimal(pr.get("value")) for pr in p_refs]  # type: ignore[arg-type]
            led_p_opt = [
                to_exact_decimal(pt.get("value"))  # type: ignore[arg-type]
                for pt in (sp_led.get("parts") or [])
                if isinstance(pt, Mapping)
            ]
            if b_val is None or led_b is None or any(x is None for x in p_vals_opt) or any(x is None for x in led_p_opt):
                return (
                    None,
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    f"Non-numeric or out-of-bounds value in `quantity_roles` for `{lid}`",
                )
            p_vals = [x for x in p_vals_opt if x is not None]
            led_p_vals = [x for x in led_p_opt if x is not None]
            if b_val != led_b or p_vals != led_p_vals:
                return (
                    None,
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                    f"Quantity role values do not match ledger `{lid}`",
                )
            covered_cf.add(lid)

        for i, sp in enumerate(raw_ledgers):
            if isinstance(sp, Mapping) and sp.get("ledger_kind") == "counterfactual_scenario":
                lid = str(sp.get("ledger_id", f"led_{i}"))
                if lid not in covered_cf:
                    return (
                        None,
                        "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                        "ABSTAIN_QUANTITY_ROLE_UNPROVEN",
                        f"Counterfactual ledger `{lid}` lacks proven `quantity_roles` entry",
                    )

    return comp, None, None, None


def verify_proposal_record(
    obj: Mapping[str, Any],
    allow_l3: bool = True,
    trusted_corpus: Optional[Mapping[str, Dict[str, Any]]] = None,
    strict_governance: bool = False,
    *,
    audit_profile: str = "legacy-v04",
    expected_comparison: Optional[Mapping[str, Any]] = None,
    trusted_rules: Optional[Mapping[str, Mapping[str, Any]]] = None,
) -> UniversalVerificationResult:
    if audit_profile not in _VALID_AUDIT_PROFILES:
        raise ValueError(f"Unknown audit_profile: {audit_profile!r}")
    if not isinstance(obj, Mapping):
        raise ValueError("Proposal record must be a JSON object")
    extra = set(obj.keys()) - _ALLOWED_PROPOSAL_KEYS
    raw_sid = obj.get("sample_id")
    if extra or not isinstance(raw_sid, str) or not raw_sid.strip():
        return UniversalVerificationResult(
            sample_id=str(obj.get("sample_id", "unknown") or "unknown") if extra else "missing_id",
            lang="en", gate_status="REJECTED_FORBIDDEN_KEYS" if extra else "REJECTED_MISSING_ID",
            purification_blocked=False, purification_countermodels=(),
            verdict_without_bridge="UNDETERMINED", verdict_with_bridge="UNDETERMINED",
            v1_consistent_with_bridge=None, v2_consistent_with_bridge=None, conservation_overflow_codes=(),
            final_verdict="ABSTAIN_INVALID_PROPOSAL",
            diagnostic_detail=(f"Proposal contains forbidden/unknown keys: {sorted(extra)}" if extra
                               else "`sample_id` must be a non-empty string"),
        )
    sid = raw_sid.strip()
    raw_lang = obj.get("lang", "en")
    lang = raw_lang.strip() if isinstance(raw_lang, str) and raw_lang.strip() else "en"
    pur_status = "NO_PURIFICATION_SUBMITTED"
    blocked = False
    cms: Tuple[str, ...] = ()
    cons_codes: Tuple[str, ...] = ()
    cons_details: Tuple[Dict[str, Any], ...] = ()
    grounding_status = "UNANCHORED"
    bridge_cls = "NONE"
    lanes: Dict[str, Dict[str, Any]] = {}

    def emit(
        gate_status: str,
        final_verdict: str,
        detail: str,
        *,
        stratified: str = "UNDETERMINED",
        without_b: str = "UNDETERMINED",
        with_b: str = "UNDETERMINED",
        v1_ok: Optional[bool] = None,
        v2_ok: Optional[bool] = None,
        b_cls: Optional[str] = None,
        include_receipts: bool = False,
        attr_status: str = "NOT_APPLICABLE",
        attr_blockers: Tuple[str, ...] = (),
    ) -> UniversalVerificationResult:
        rcpts = {k: _build_solver_lane_receipt(**lane) for k, lane in lanes.items()} if include_receipts else {}
        return UniversalVerificationResult(
            sample_id=sid,
            lang=lang,
            gate_status=gate_status,
            purification_blocked=blocked,
            purification_countermodels=cms,
            verdict_without_bridge=without_b,
            verdict_with_bridge=with_b,
            v1_consistent_with_bridge=v1_ok,
            v2_consistent_with_bridge=v2_ok,
            conservation_overflow_codes=cons_codes,
            final_verdict=final_verdict,
            diagnostic_detail=detail,
            purification_status=pur_status,
            stratified_verdict=stratified,
            bridge_classification=b_cls if b_cls is not None else bridge_cls,
            conservation_ledger_details=cons_details,
            evidence_grounding_status=grounding_status,
            solver_receipts=rcpts,
            attribution_status=attr_status,
            attribution_blockers=attr_blockers,
        )

    t1 = obj.get("text_v1", "")
    t2 = obj.get("text_v2", "")
    if not isinstance(t1, str) or not isinstance(t2, str):
        return emit("REJECTED_NONSTRING_TEXT", "ABSTAIN_INVALID_PROPOSAL", "`text_v1` and `text_v2` must be strings")

    # 0b. Attempt Protocol Receipt XOR & Failure Gate
    rcpt_code, rcpt_err = _validate_attempt_receipt(obj.get("attempt_receipt"))
    if rcpt_code is not None:
        return emit(rcpt_code, "ABSTAIN_INVALID_PROPOSAL", rcpt_err or rcpt_code, stratified="ABSTAIN_INVALID_PROPOSAL")

    # 0c. Query Comparison Protocol & Quantity-Role Precheck Gate
    eff_comp, comp_gate, comp_final, comp_err = _validate_comparison_protocol(
        obj.get("comparison"), expected_comparison, obj.get("conservation_ledgers")
    )
    if comp_gate is not None:
        fv = comp_final or "ABSTAIN_INVALID_PROPOSAL"
        return emit(comp_gate, fv, comp_err or comp_gate, stratified=fv)

    # 1. Closed-AST, Node-Budget & Signature Consistency Gate
    shared_budget = [0]
    try:
        v1_src = parse_formula_list(obj.get("v1_source_claims"), "v1_source_claims", shared_budget)
        v1_pur = parse_formula_list(obj.get("v1_purified_claims"), "v1_purified_claims", shared_budget)
        v2_src = parse_formula_list(obj.get("v2_source_claims"), "v2_source_claims", shared_budget)
        v2_pur = parse_formula_list(obj.get("v2_purified_claims"), "v2_purified_claims", shared_budget)
        bridges = parse_formula_list(obj.get("candidate_bridges"), "candidate_bridges", shared_budget)
        validate_signature_consistency([*v1_src, *v1_pur, *v2_src, *v2_pur, *bridges])
    except ASTValidationError as exc:
        return emit("REJECTED_ILL_FORMED_AST", "ABSTAIN_INVALID_PROPOSAL", str(exc))

    # 2. Evidence Grounding Gate (`anchored-v1` item-level vs `legacy-v04` side-level)
    if audit_profile == "anchored-v1":
        anc_code, anc_err, _ = _verify_anchored_v1_evidence(
            obj, len(v1_src), len(v2_src), trusted_corpus
        )
        if anc_code is not None:
            return emit(anc_code, "ABSTAIN_INVALID_PROPOSAL", anc_err or anc_code, stratified="ABSTAIN_INVALID_PROPOSAL")
        grounding_status = "EXACT_SPAN_VERIFIED"
    elif trusted_corpus is not None:
        c_err1, off_t1 = _check_corpus_offsets_grounded(
            obj.get("v1_doc_id"),
            obj.get("v1_span_offsets"),
            trusted_corpus,
            t1,
            "v1",
            require_nonempty=bool(v1_src or v1_pur),
        )
        c_err2, off_t2 = _check_corpus_offsets_grounded(
            obj.get("v2_doc_id"),
            obj.get("v2_span_offsets"),
            trusted_corpus,
            t2,
            "v2",
            require_nonempty=bool(v2_src or v2_pur),
        )
        if c_err1 or c_err2:
            return emit(
                "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH",
                "ABSTAIN_INVALID_PROPOSAL",
                c_err1 or c_err2 or "",
                stratified="ABSTAIN_INVALID_PROPOSAL",
            )
        if off_t1 is not None:
            t1 = off_t1
        if off_t2 is not None:
            t2 = off_t2
        if obj.get("v1_spans") is not None:
            err1 = _check_spans_grounded(obj.get("v1_spans"), t1, "v1_spans", require_nonempty=False)
        else:
            err1 = None
        if obj.get("v2_spans") is not None:
            err2 = _check_spans_grounded(obj.get("v2_spans"), t2, "v2_spans", require_nonempty=False)
        else:
            err2 = None
        grounding_status = "SIDE_OFFSET_VERIFIED"
        if err1 or err2:
            return emit(
                "REJECTED_UNGROUNDED_QUOTE",
                "ABSTAIN_INVALID_PROPOSAL",
                err1 or err2 or "",
                stratified="ABSTAIN_INVALID_PROPOSAL",
            )
    else:
        err1 = _check_spans_grounded(obj.get("v1_spans"), t1, "v1_spans", require_nonempty=bool(v1_src or v1_pur))
        err2 = _check_spans_grounded(obj.get("v2_spans"), t2, "v2_spans", require_nonempty=bool(v2_src or v2_pur))
        if err1 or err2:
            return emit(
                "REJECTED_UNGROUNDED_QUOTE",
                "ABSTAIN_INVALID_PROPOSAL",
                err1 or err2 or "",
                stratified="ABSTAIN_INVALID_PROPOSAL",
            )
        if v1_src or v1_pur or v2_src or v2_pur:
            grounding_status = "VERBATIM_SUBSTRING_ONLY"

    # 2b. Claim Spatiotemporal/Speaker Metadata & Coreference Governance Gate
    meta_v1, m_err1 = _validate_claim_metadata_list(
        obj.get("v1_claim_metadata"), len(v1_src), "v1_claim_metadata", strict_governance
    )
    meta_v2, m_err2 = _validate_claim_metadata_list(
        obj.get("v2_claim_metadata"), len(v2_src), "v2_claim_metadata", strict_governance
    )
    if m_err1 or m_err2:
        return emit(
            "REJECTED_MISSING_CLAIM_METADATA",
            "ABSTAIN_INVALID_PROPOSAL",
            m_err1 or m_err2 or "",
            stratified="ABSTAIN_INVALID_PROPOSAL",
        )

    sources = {"v1": v1_src, "v2": v2_src}
    by_id = {}
    for side, metadata in (("v1", meta_v1), ("v2", meta_v2)):
        for index, item in enumerate(metadata or ()):
            cid = item.get("claim_id")
            if isinstance(cid, str) and cid.strip():
                cid = cid.strip()
                if cid in by_id:
                    return emit("REJECTED_QUERY_PROTOCOL_MISMATCH", "ABSTAIN_INVALID_PROPOSAL", f"Duplicate claim_id: {cid}")
                if index < len(sources[side]):
                    by_id[cid] = (side, index)

    focus = None
    is_comp_query = eff_comp is not None and eff_comp.get("kind") == "compliance"
    if eff_comp is not None and is_comp_query:
        try:
            focus = _resolve_focus(eff_comp, sources, by_id)
            submitted = obj.get("comparison")
            if submitted is not None and submitted != eff_comp and _resolve_focus(submitted, sources, by_id) != focus:
                raise ValueError("Proposal selected a different claim from the host")
        except ValueError as exc:
            return emit("REJECTED_QUERY_PROTOCOL_MISMATCH", "ABSTAIN_INVALID_PROPOSAL", str(exc))

    unres_flag = obj.get("unresolved_coreference", False)
    if not isinstance(unres_flag, bool):
        return emit(
            "REJECTED_MALFORMED_RECORD",
            "ABSTAIN_INVALID_PROPOSAL",
            "`unresolved_coreference` must be boolean",
            stratified="ABSTAIN_INVALID_PROPOSAL",
        )
    has_unres_meta = any(
        bool(m.get("unresolved_coreference"))
        for ml in (meta_v1 or (), meta_v2 or ())
        for m in ml
    )
    if unres_flag or has_unres_meta:
        return emit(
            "ABSTAINED_UNRESOLVED_COREFERENCE",
            "ABSTAIN_MISSING_COREFERENCE",
            "Entity or administrative-act coreference across documents is unestablished in primary text",
            stratified="ABSTAIN_MISSING_COREFERENCE",
        )

    raw_bprov = obj.get("bridge_provenance")
    if raw_bprov is not None and (not isinstance(raw_bprov, str) or raw_bprov not in _VALID_BRIDGE_PROVENANCE):
        return emit(
            "REJECTED_MALFORMED_RECORD",
            "ABSTAIN_INVALID_PROPOSAL",
            f"`bridge_provenance` must be one of {sorted(_VALID_BRIDGE_PROVENANCE)}",
            stratified="ABSTAIN_INVALID_PROPOSAL",
        )

    # 3. L3 Dimensional Conservation Gate (with faithful ParseStatus & scenario-kind propagation)
    cons_codes, cons_err, cons_status, cons_cf_only, cons_details = _check_conservation_specs(
        obj.get("conservation_ledgers"), allow_l3=allow_l3
    )
    if cons_status == "INVALID":
        return emit("REJECTED_INVALID_CONSERVATION_SPEC", "ABSTAIN_INVALID_PROPOSAL", cons_err or "Invalid L3 conservation spec")
    if cons_status == "UNSUPPORTED":
        return emit("UNSUPPORTED_CONSERVATION_MODE", "ABSTAIN_UNSUPPORTED", cons_err or "Unsupported L3 conservation mode")

    # 4. Clean Abstain Check
    has_ledgers = bool(obj.get("conservation_ledgers"))
    if not v1_src and not v2_src and not v1_pur and not v2_pur and not has_ledgers:
        if bridges:
            return emit(
                "REJECTED_UNILATERAL_BRIDGE",
                "ABSTAIN_INVALID_PROPOSAL",
                "Cannot submit `candidate_bridges` when both sides have zero claims",
            )
        return emit(
            "CLEAN_ABSTAIN",
            "ABSTAIN_UNSUPPORTED",
            "No normative, factual, or quantitative claims extracted",
            without_b="CONSISTENT",
            with_b="CONSISTENT",
        )

    # 5. Lossless L0 Conservative Purification Gate
    act_v1, pst1, cm1 = _run_purification_gate("v1", v1_src, v1_pur)
    act_v2, pst2, cm2 = _run_purification_gate("v2", v2_src, v2_pur)
    pur_status = _combine_purification_statuses(pst1, pst2)
    blocked = pur_status == "BLOCKED_OVERCOMMITMENT"
    cms = tuple(x for x in (cm1, cm2) if x is not None)

    if blocked and not act_v1 and not act_v2 and not has_ledgers:
        return emit(
            "BLOCKED_NON_CONSERVATIVE_OVERCOMMITMENT",
            "ABSTAIN_UNSUPPORTED",
            "; ".join(cms),
            stratified="ABSTAIN_UNSUPPORTED",
            without_b="CONSISTENT",
            with_b="CONSISTENT",
        )

    # 6. Anti-Cheating Bridge Dereference, Self-Consistency & Bilateral Interaction Gate
    proven_bridges: List[Formula] = []
    used_rule_refs: List[str] = []
    anchored_has_hyp = False
    if bridges:
        if audit_profile == "anchored-v1" or obj.get("bridge_specs") is not None:
            b_code, b_err, proven_bridges, used_rule_refs, anchored_has_hyp = _verify_anchored_bridge_specs(
                bridges, obj.get("bridge_specs"), trusted_rules
            )
            if b_code is not None:
                return emit(
                    b_code,
                    "ABSTAIN_INVALID_PROPOSAL",
                    b_err or b_code,
                    stratified="ABSTAIN_INVALID_PROPOSAL",
                    b_cls="UNPROVEN_BRIDGE",
                )
            if anchored_has_hyp and proven_bridges:
                bridge_cls = "MIXED_PROVEN_AND_HYPOTHESIS"
            elif anchored_has_hyp:
                bridge_cls = "ANALYST_GROUND_ASSUMPTION"
            else:
                bridge_cls = "SOURCED_LEXICAL_BRIDGE"
        else:
            if raw_bprov == "analyst_hypothesis":
                bridge_cls = "ANALYST_GROUND_ASSUMPTION"
            elif all(isinstance(b, ForAll) for b in bridges):
                bridge_cls = "UNIVERSAL_AXIOM_BRIDGE"
            elif raw_bprov == "sourced_rule":
                bridge_cls = "SOURCED_LEXICAL_BRIDGE"
            else:
                bridge_cls = "ANALYST_GROUND_ASSUMPTION"

            if strict_governance and bridge_cls == "ANALYST_GROUND_ASSUMPTION" and raw_bprov != "analyst_hypothesis":
                return emit(
                    "REJECTED_ADHOC_GROUND_BRIDGE",
                    "ABSTAIN_INVALID_PROPOSAL",
                    "Ground propositional bridge (`A -> ¬B`) without universal quantification or explicit "
                    "`bridge_provenance='analyst_hypothesis'` is blocked in strict_governance mode",
                    stratified="ABSTAIN_INVALID_PROPOSAL",
                )

    def assess(inputs, target, left, right):
        lanes.clear()
        return _evaluate_snapshot(
            emit, lanes, inputs, target, left, right, bridges, proven_bridges, used_rule_refs,
            bridge_cls, is_comp_query, pur_status, cms, cons_codes, cons_cf_only,
            audit_profile == "anchored-v1" or anchored_has_hyp or strict_governance or raw_bprov == "analyst_hypothesis",
        )

    flat = assess(sources, focus, act_v1, act_v2)
    if not strict_governance or not (meta_v1 or meta_v2):
        return flat
    # Re-evaluate the actual query, not just the unqualified conjunction. Keep
    # original source indices until a slice is chosen; purification can merge rows.
    windows = {side: [m["validity_window"] for m in meta or ()]
               for side, meta in (("v1", meta_v1), ("v2", meta_v2))}
    all_windows = windows["v1"] + windows["v2"]
    # Registered limits and any narrower declared bounds must both hold.
    rule_windows = []
    for entry in [*((obj.get("bridge_specs") or ()) if bridges else ()),
                  *((trusted_rules or {})[ref] for ref in used_rule_refs)]:
        if "validity_window" in entry:
            win = entry["validity_window"]
            if (not isinstance(win, Mapping) or not {"start", "end"}.intersection(win)
                    or any(win.get(k) is not None and not _valid_day(win[k]) for k in ("start", "end"))
                    or (win.get("end") and (win.get("start") or "") > win["end"])):
                return emit("REJECTED_TEMPORAL_FLATTENING", "ABSTAIN_INVALID_PROPOSAL", "Invalid rule window")
            rule_windows.append(win)
    all_windows += rule_windows
    starts = {w.get("start") or "" for w in all_windows}
    latest = max(starts)
    if all(not w.get("end") or latest <= w["end"] for w in all_windows):
        return flat
    if not is_comp_query and flat.final_verdict == "CONSISTENT":
        return flat  # One joint model already satisfies every time slice.

    # Any simultaneous witness is active at its latest start (inclusive).
    # A distinct slice never inherits a certificate or a trigger from another.
    if len(starts) > 64:
        return emit("UNDETERMINED", "UNDETERMINED", "Temporal replay limit: 64 distinct start dates")
    matched = None
    for day in sorted(starts):
        if any((w.get("start") or "") > day or (w.get("end") and day > w["end"]) for w in rule_windows):
            continue
        indices = {s: [i for i, w in enumerate(ws) if (w.get("start") or "") <= day
                       and (not w.get("end") or day <= w["end"])] for s, ws in windows.items()}
        target = focus
        if focus is not None:
            side, idx = focus
            if idx not in indices[side]:
                continue
            target = (side, indices[side].index(idx))
        active = {s: [sources[s][i] for i in ids] for s, ids in indices.items()}
        scoped = assess(active, target, active["v1"], active["v2"])
        for lane in scoped.solver_receipts.values():
            lane["temporal_scope"] = {"as_of": day or None, "source_indices": indices}
        scoped = replace(scoped, diagnostic_detail=f"As of {day or 'open start'} {indices}; {scoped.diagnostic_detail}")
        if scoped.final_verdict == "CONSISTENT" and flat.final_verdict == "CONSISTENT":
            matched = scoped
        if scoped.final_verdict in ("SINGLE_SIDE_SELF_CONTRADICTION", "CONFLICT_LITERAL",
                "COMPLIANCE_VIOLATION", "ANALYST_ASSUMPTION_COMPLIANCE_VIOLATION",
                "CONFLICT_ONLY_WITH_BRIDGE", "ANALYST_ASSUMPTION_CONFLICT"):
            return scoped
    if matched is not None:
        return matched
    # Historical receipts describe the unindexed question only. They may not
    # count as a temporal finding even when one side alone was unsatisfiable.
    for lane in flat.solver_receipts.values():
        lane["temporal_scope"] = "UNINDEXED_ONLY"
    return replace(flat, gate_status="REJECTED_TEMPORAL_FLATTENING", final_verdict="ABSTAIN_INVALID_PROPOSAL",
                   stratified_verdict="ABSTAIN_INVALID_PROPOSAL", attribution_status="NOT_APPLICABLE",
                   attribution_blockers=(), diagnostic_detail="No shared window established a decision; unindexed receipts only")


def _evaluate_snapshot(
    emit: Callable[..., UniversalVerificationResult], lanes: Dict[str, Dict[str, Any]],
    sources: Mapping[str, Sequence[Formula]], focus: Optional[Tuple[str, int]],
    act_v1: Sequence[Formula], act_v2: Sequence[Formula], bridges: Sequence[Formula],
    proven_bridges: Sequence[Formula], used_rule_refs: Sequence[str], bridge_cls: str,
    is_comp_query: bool, pur_status: str, cms: Tuple[str, ...], cons_codes: Tuple[str, ...],
    cons_cf_only: bool, use_analyst_label: bool,
) -> UniversalVerificationResult:
    """All literal, compliance, and bridge lanes use the same selected evidence."""
    def record_lane(key: str, fms: Sequence[Formula], refs: Sequence[str] = (), *, run: bool = True) -> QueryVerdict:
        rec = check_consistency(fms) if run and fms else None
        lanes[key] = dict(formulas=fms, eval_rec=rec, used_rule_refs=refs, evaluated=run)
        if not run:
            return QueryVerdict.UNDETERMINED
        return rec.verdict if rec is not None else QueryVerdict.CONSISTENT

    def mark_monotonic(key: str, src_lane: str) -> None:
        lanes[key]["monotonic_unsat_from"] = src_lane

    # Evaluate single-side & literal baseline first so bridge rejections retain checked baseline receipts
    joint_lit = [*act_v1, *act_v2]
    v1_self_verd = record_lane("v1_self", act_v1)
    v2_self_verd = record_lane("v2_self", act_v2)
    single_side_unsat = v1_self_verd == QueryVerdict.INCONSISTENT or v2_self_verd == QueryVerdict.INCONSISTENT
    record_lane("bridge_self", bridges, used_rule_refs, run=False)
    lit_verd = record_lane("without_bridge", joint_lit)
    if single_side_unsat and lit_verd != QueryVerdict.INCONSISTENT:
        lit_verd = QueryVerdict.INCONSISTENT
        mark_monotonic("without_bridge", "v1_self" if v1_self_verd == QueryVerdict.INCONSISTENT else "v2_self")
    record_lane("trusted_bridge_subset", [*joint_lit, *proven_bridges], used_rule_refs, run=False)
    record_lane("v1_with_bridge", [*act_v1, *bridges], used_rule_refs, run=False)
    record_lane("v2_with_bridge", [*act_v2, *bridges], used_rule_refs, run=False)
    record_lane("with_bridge", [*joint_lit, *bridges], used_rule_refs, run=False)

    b_self_verd = QueryVerdict.CONSISTENT
    v1_b_verd = QueryVerdict.CONSISTENT
    v2_b_verd = QueryVerdict.CONSISTENT
    v1_b_ok: Optional[bool] = None
    v2_b_ok: Optional[bool] = None
    v1_pb_ok: Optional[bool] = None
    v2_pb_ok: Optional[bool] = None
    pb_self_verd = QueryVerdict.CONSISTENT
    proven_subset_unsat = False
    proven_subset_undetermined = False
    proven_subset_blockers: Tuple[str, ...] = ()

    norm_body: Optional[Formula] = None
    cond_trigger: Optional[Formula] = None
    same_side_rest: List[Formula] = []
    other_side_claims: Sequence[Formula] = ()
    if focus is not None:
        side, index = focus
        focus_fm = sources[side][index]
        same_side_rest = [f for i, f in enumerate(sources[side]) if i != index]
        other_side_claims = act_v2 if side == "v1" else act_v1
        if isinstance(focus_fm, ModalOp) and focus_fm.kind == ModalKind.DEONTIC_OBLIGATORY:
            norm_body = focus_fm.body
        elif isinstance(focus_fm, Says):
            norm_body = focus_fm.body
        elif isinstance(focus_fm, CondObl):
            norm_body = focus_fm.consequent
            cond_trigger = focus_fm.condition

    valid_comp_target = is_comp_query and norm_body is not None and bool(other_side_claims)
    ss_unk = QueryVerdict.UNDETERMINED in (v1_self_verd, v2_self_verd)
    compliance_tier: Optional[str] = None
    compliance_blockers: Tuple[str, ...] = ()
    compliance_undetermined = False

    def _eval_compliance(prefix: str, extra_b: Sequence[Formula], refs: Sequence[str]) -> Tuple[bool, bool, QueryVerdict]:
        assert norm_body is not None
        # A violation needs compatible facts and a refuted duty, not an
        # inconsistent fact set. A repeated observation contributes only once.
        ctx = list(dict.fromkeys((*same_side_rest, *other_side_claims, *extra_b)))
        ready = record_lane(f"{prefix}_context", ctx, refs) == QueryVerdict.CONSISTENT
        if cond_trigger is not None:
            trig = check_entailment(ctx, cond_trigger, domain_mode=_TRIGGER_DOMAIN,
                                    epistemic_system=_TRIGGER_SYSTEM) if ready else None
            lanes[f"{prefix}_trigger"] = dict(formulas=[*ctx, cond_trigger], eval_rec=trig,
                used_rule_refs=refs, evaluated=trig is not None, trigger_query=True)
            ready = trig is not None and trig.verdict == QueryVerdict.ENTAILED
        elif same_side_rest and ready:
            # If the norm side alone refutes the duty, require independent
            # opposing support. An unrelated observation cannot establish it.
            own = record_lane(f"{prefix}_norm_side", [*same_side_rest, *extra_b, norm_body], refs)
            if own != QueryVerdict.CONSISTENT:
                other = record_lane(f"{prefix}_other_side", [*other_side_claims, *extra_b, norm_body], refs)
                ready = other == QueryVerdict.INCONSISTENT
        joint = record_lane(prefix, [*ctx, norm_body], refs, run=ready)
        return joint == QueryVerdict.INCONSISTENT, not ready, joint

    lit_side_unk = False
    comp_lit_v = QueryVerdict.CONSISTENT
    comp_pb_v = QueryVerdict.CONSISTENT
    if valid_comp_target:
        lit_viol, lit_side_unk, comp_lit_v = _eval_compliance("compliance_without_bridge", (), ())
        if lit_viol:
            if ss_unk or lit_side_unk:
                compliance_tier = "UNDETERMINED_ATTR"
                compliance_blockers = ("SINGLE_SIDE_UNKNOWN",)
            else:
                compliance_tier = "LITERAL"
        elif comp_lit_v == QueryVerdict.UNDETERMINED:
            compliance_undetermined = True

    if bridges:
        if not act_v1 or not act_v2:
            if lit_verd == QueryVerdict.INCONSISTENT:
                mark_monotonic("with_bridge", "without_bridge")
            return emit(
                "REJECTED_UNILATERAL_BRIDGE",
                "ABSTAIN_INVALID_PROPOSAL",
                "Cross-version `candidate_bridges` requires non-empty claims on BOTH `v1` and `v2`",
                stratified="ABSTAIN_INVALID_PROPOSAL",
                without_b=lit_verd.value,
                with_b="INCONSISTENT" if lit_verd == QueryVerdict.INCONSISTENT else "UNDETERMINED",
                include_receipts=True,
            )

        # Evaluate trusted subset FIRST on mixed bridges so rejecting a bad hypothesis preserves trusted-layer evidence
        if bridge_cls == "MIXED_PROVEN_AND_HYPOTHESIS" and proven_bridges:
            p_sub_verd = record_lane("trusted_bridge_subset", [*joint_lit, *proven_bridges], used_rule_refs)
            pb_self_checked = False
            if p_sub_verd == QueryVerdict.INCONSISTENT:
                pb_self_checked = True
                pb_self_verd = record_lane("trusted_bridge_self", proven_bridges, used_rule_refs)
                if pb_self_verd == QueryVerdict.INCONSISTENT:
                    record_lane("v1_with_trusted_bridge", [*act_v1, *proven_bridges], used_rule_refs, run=False)
                    record_lane("v2_with_trusted_bridge", [*act_v2, *proven_bridges], used_rule_refs, run=False)
                    mark_monotonic("with_bridge", "trusted_bridge_self")
                    mark_monotonic("v1_with_bridge", "trusted_bridge_self")
                    mark_monotonic("v2_with_bridge", "trusted_bridge_self")
                    return emit(
                        "REJECTED_UNSAT_BRIDGE",
                        "ABSTAIN_INVALID_PROPOSAL",
                        "Trusted bridge subset is internally self-contradictory (UNSAT)",
                        stratified="ABSTAIN_INVALID_PROPOSAL",
                        without_b=lit_verd.value,
                        with_b="INCONSISTENT",
                        v1_ok=False,
                        v2_ok=False,
                        include_receipts=True,
                    )
                v1_pb_verd = record_lane("v1_with_trusted_bridge", [*act_v1, *proven_bridges], used_rule_refs)
                v2_pb_verd = record_lane("v2_with_trusted_bridge", [*act_v2, *proven_bridges], used_rule_refs)
                v1_pb_ok = True if v1_pb_verd == QueryVerdict.CONSISTENT else (False if v1_pb_verd == QueryVerdict.INCONSISTENT else None)
                v2_pb_ok = True if v2_pb_verd == QueryVerdict.CONSISTENT else (False if v2_pb_verd == QueryVerdict.INCONSISTENT else None)
                if (
                    lit_verd == QueryVerdict.CONSISTENT
                    and v1_self_verd == QueryVerdict.CONSISTENT
                    and v2_self_verd == QueryVerdict.CONSISTENT
                    and (v1_pb_ok is False or v2_pb_ok is False)
                ):
                    if v1_pb_ok is False:
                        mark_monotonic("v1_with_bridge", "v1_with_trusted_bridge")
                    if v2_pb_ok is False:
                        mark_monotonic("v2_with_bridge", "v2_with_trusted_bridge")
                    mark_monotonic("with_bridge", "trusted_bridge_subset")
                    return emit(
                        "REJECTED_UNILATERAL_BRIDGE",
                        "ABSTAIN_INVALID_PROPOSAL",
                        f"Trusted bridge subset unilaterally refutes one side without cross-version interaction "
                        f"(v1_consistent_with_proven_bridge={v1_pb_ok}, v2_consistent_with_proven_bridge={v2_pb_ok})",
                        stratified="ABSTAIN_INVALID_PROPOSAL",
                        without_b=lit_verd.value,
                        with_b="INCONSISTENT",
                        v1_ok=False if v1_pb_ok is False else None,
                        v2_ok=False if v2_pb_ok is False else None,
                        include_receipts=True,
                    )
                proven_subset_unsat = True
                pb_blk: List[str] = []
                if v1_self_verd == QueryVerdict.UNDETERMINED or v2_self_verd == QueryVerdict.UNDETERMINED:
                    pb_blk.append("SINGLE_SIDE_UNKNOWN")
                if lit_verd == QueryVerdict.UNDETERMINED:
                    pb_blk.append("LITERAL_BASELINE_UNKNOWN")
                if pb_self_verd == QueryVerdict.UNDETERMINED:
                    pb_blk.append("BRIDGE_SELF_UNKNOWN")
                if v1_pb_verd == QueryVerdict.UNDETERMINED or v2_pb_verd == QueryVerdict.UNDETERMINED:
                    pb_blk.append("BRIDGED_SIDE_UNKNOWN")
                proven_subset_blockers = tuple(pb_blk)
            elif p_sub_verd == QueryVerdict.UNDETERMINED:
                proven_subset_undetermined = True

            if valid_comp_target and compliance_tier is None:
                if not pb_self_checked:
                    pb_self_verd = record_lane("trusted_bridge_self", proven_bridges, used_rule_refs)
                if pb_self_verd != QueryVerdict.INCONSISTENT:
                    pb_viol, pb_side_unk, comp_pb_v = _eval_compliance("compliance_with_trusted_bridge", proven_bridges, used_rule_refs)
                    if pb_viol:
                        c_blk: List[str] = []
                        if ss_unk or lit_side_unk:
                            c_blk.append("SINGLE_SIDE_UNKNOWN")
                        if comp_lit_v == QueryVerdict.UNDETERMINED:
                            c_blk.append("LITERAL_BASELINE_UNKNOWN")
                        if pb_self_verd == QueryVerdict.UNDETERMINED:
                            c_blk.append("BRIDGE_SELF_UNKNOWN")
                        if pb_side_unk:
                            c_blk.append("BRIDGED_SIDE_UNKNOWN")
                        compliance_tier = "UNDETERMINED_ATTR" if c_blk else "TRUSTED"
                        compliance_blockers = tuple(c_blk)
                    elif comp_pb_v == QueryVerdict.UNDETERMINED:
                        compliance_undetermined = True

        b_self_verd = record_lane("bridge_self", bridges, used_rule_refs)
        if b_self_verd == QueryVerdict.INCONSISTENT:
            mark_monotonic("with_bridge", "bridge_self")
            mark_monotonic("v1_with_bridge", "bridge_self")
            mark_monotonic("v2_with_bridge", "bridge_self")
            return emit(
                "REJECTED_UNSAT_BRIDGE",
                "ABSTAIN_INVALID_PROPOSAL",
                "Candidate bridge set is internally self-contradictory (UNSAT)",
                stratified="ABSTAIN_INVALID_PROPOSAL",
                without_b=lit_verd.value,
                with_b="INCONSISTENT",
                v1_ok=False,
                v2_ok=False,
                include_receipts=True,
            )

        v1_b_verd = record_lane("v1_with_bridge", [*act_v1, *bridges], used_rule_refs)
        v2_b_verd = record_lane("v2_with_bridge", [*act_v2, *bridges], used_rule_refs)
        v1_b_ok = True if v1_b_verd == QueryVerdict.CONSISTENT else (False if v1_b_verd == QueryVerdict.INCONSISTENT else None)
        v2_b_ok = True if v2_b_verd == QueryVerdict.CONSISTENT else (False if v2_b_verd == QueryVerdict.INCONSISTENT else None)
        if v1_pb_ok is False and v1_b_ok is not False:
            v1_b_ok = False
            mark_monotonic("v1_with_bridge", "v1_with_trusted_bridge")
        if v2_pb_ok is False and v2_b_ok is not False:
            v2_b_ok = False
            mark_monotonic("v2_with_bridge", "v2_with_trusted_bridge")
        bridged_verd = record_lane("with_bridge", [*joint_lit, *bridges], used_rule_refs)
        if bridged_verd != QueryVerdict.INCONSISTENT and (v1_b_ok is False or v2_b_ok is False):
            bridged_verd = QueryVerdict.INCONSISTENT
            mark_monotonic("with_bridge", "v1_with_bridge" if v1_b_ok is False else "v2_with_bridge")

        if (
            lit_verd == QueryVerdict.CONSISTENT
            and v1_self_verd == QueryVerdict.CONSISTENT
            and v2_self_verd == QueryVerdict.CONSISTENT
            and (v1_b_ok is False or v2_b_ok is False)
        ):
            if bridged_verd != QueryVerdict.INCONSISTENT:
                bridged_verd = QueryVerdict.INCONSISTENT
                mark_monotonic("with_bridge", "v1_with_bridge" if v1_b_ok is False else "v2_with_bridge")
            return emit(
                "REJECTED_UNILATERAL_BRIDGE",
                "ABSTAIN_INVALID_PROPOSAL",
                f"Bridge unilaterally refutes one side without cross-version interaction "
                f"(v1_consistent_with_bridge={v1_b_ok}, v2_consistent_with_bridge={v2_b_ok})",
                stratified="ABSTAIN_INVALID_PROPOSAL",
                without_b=lit_verd.value,
                with_b=bridged_verd.value,
                v1_ok=v1_b_ok,
                v2_ok=v2_b_ok,
                include_receipts=True,
            )

        # Classical monotonicity: a superset of a proven UNSAT subset is mathematically INCONSISTENT
        if bridged_verd != QueryVerdict.INCONSISTENT:
            if lit_verd == QueryVerdict.INCONSISTENT:
                bridged_verd = QueryVerdict.INCONSISTENT
                mark_monotonic("with_bridge", "without_bridge")
            elif proven_subset_unsat:
                bridged_verd = QueryVerdict.INCONSISTENT
                mark_monotonic("with_bridge", "trusted_bridge_subset")
    else:
        lanes["with_bridge"] = lanes["without_bridge"].copy()
        bridged_verd = lit_verd

    if is_comp_query:
        if not valid_comp_target:
            return emit(
                "UNSUPPORTED_QUERY_KIND",
                "ABSTAIN_UNSUPPORTED",
                "`compliance` query requires `focus_claim_id` or `focus_ptr` pointing to a "
                "`DEONTIC_OBLIGATORY`, `CondObl`, or `Says` source claim and non-empty factual claims on the opposite side",
                stratified="ABSTAIN_UNSUPPORTED",
                without_b=lit_verd.value,
                with_b=bridged_verd.value,
                v1_ok=v1_b_ok,
                v2_ok=v2_b_ok,
                include_receipts=True,
            )
        if bridges:
            b_viol, b_side_unk, comp_b_v = _eval_compliance("compliance_with_bridge", bridges, used_rule_refs)
            if compliance_tier is None and b_viol:
                c_blk = []
                if ss_unk or lit_side_unk:
                    c_blk.append("SINGLE_SIDE_UNKNOWN")
                if comp_lit_v == QueryVerdict.UNDETERMINED:
                    c_blk.append("LITERAL_BASELINE_UNKNOWN")
                if b_self_verd == QueryVerdict.UNDETERMINED:
                    c_blk.append("BRIDGE_SELF_UNKNOWN")
                if b_side_unk:
                    c_blk.append("BRIDGED_SIDE_UNKNOWN")
                if bridge_cls == "MIXED_PROVEN_AND_HYPOTHESIS" and proven_bridges and comp_pb_v == QueryVerdict.UNDETERMINED:
                    c_blk.append("TRUSTED_SUBSET_UNKNOWN")
                if c_blk:
                    compliance_tier = "UNDETERMINED_ATTR"
                    compliance_blockers = tuple(c_blk)
                elif bridge_cls in ("UNIVERSAL_AXIOM_BRIDGE", "SOURCED_LEXICAL_BRIDGE"):
                    compliance_tier = "TRUSTED"
                else:
                    compliance_tier = "HYPOTHESIS"
            elif compliance_tier is None and comp_b_v == QueryVerdict.UNDETERMINED:
                compliance_undetermined = True

    # 7. Lossless Separation of Formal UNSAT vs Attribution Status (`v0.7.1`)
    has_overflow = "E05_CONSERVATION_OVERFLOW" in cons_codes
    final, stratified, attr_status, attr_blockers = _route_verification_verdict(
        single_side_unsat=single_side_unsat,
        v1_self_verd=v1_self_verd,
        v2_self_verd=v2_self_verd,
        lit_verd=lit_verd,
        has_bridges=bool(bridges),
        b_self_verd=b_self_verd,
        v1_b_verd=v1_b_verd,
        v2_b_verd=v2_b_verd,
        bridged_verd=bridged_verd,
        bridge_cls=bridge_cls,
        proven_subset_unsat=proven_subset_unsat,
        proven_subset_undetermined=proven_subset_undetermined,
        proven_subset_blockers=proven_subset_blockers,
        compliance_tier=compliance_tier,
        compliance_blockers=compliance_blockers,
        compliance_undetermined=compliance_undetermined,
        has_overflow=has_overflow,
        cons_cf_only=cons_cf_only,
        use_analyst_label=use_analyst_label,
    )

    gate_st = {
        "BLOCKED_OVERCOMMITMENT": "BLOCKED_OVERCOMMITMENT_FALLBACK_APPLIED",
        "NEUTRALIZED_WEAKENING": "NEUTRALIZED_WEAKENING_FALLBACK_APPLIED",
        "UNDETERMINED_PURIFICATION": "UNDETERMINED_PURIFICATION_FALLBACK_APPLIED",
    }.get(pur_status, "VERIFIED_CLEAN")

    detail_parts = list(cms)
    if single_side_unsat:
        detail_parts.append(f"single-side self-contradiction (v1={v1_self_verd.value}, v2={v2_self_verd.value})")
    if has_overflow:
        detail_parts.append(f"L3 conservation overflow: {cons_codes}")
    if attr_blockers:
        detail_parts.append(f"attribution_blockers={list(attr_blockers)}")
    detail_parts.append(f"without_bridge={lit_verd.value}, with_bridge={bridged_verd.value}")

    return emit(
        gate_st,
        final,
        "; ".join(detail_parts),
        stratified=stratified,
        without_b=lit_verd.value,
        with_b=bridged_verd.value,
        v1_ok=v1_b_ok,
        v2_ok=v2_b_ok,
        include_receipts=True,
        attr_status=attr_status,
        attr_blockers=attr_blockers,
    )


def _route_verification_verdict(
    *,
    single_side_unsat: bool,
    v1_self_verd: QueryVerdict,
    v2_self_verd: QueryVerdict,
    lit_verd: QueryVerdict,
    has_bridges: bool,
    b_self_verd: QueryVerdict,
    v1_b_verd: QueryVerdict,
    v2_b_verd: QueryVerdict,
    bridged_verd: QueryVerdict,
    bridge_cls: str,
    proven_subset_unsat: bool,
    proven_subset_undetermined: bool,
    proven_subset_blockers: Tuple[str, ...],
    compliance_tier: Optional[str],
    compliance_blockers: Tuple[str, ...],
    compliance_undetermined: bool,
    has_overflow: bool,
    cons_cf_only: bool,
    use_analyst_label: bool,
) -> Tuple[str, str, str, Tuple[str, ...]]:
    """Pure routing function keeping proven joint `INCONSISTENT` separate from `UNDETERMINED` attribution."""
    if single_side_unsat:
        return "SINGLE_SIDE_SELF_CONTRADICTION", "SINGLE_SIDE_SELF_CONTRADICTION", "RESOLVED", ()

    single_side_unknown = (
        v1_self_verd == QueryVerdict.UNDETERMINED or v2_self_verd == QueryVerdict.UNDETERMINED
    )

    if lit_verd == QueryVerdict.INCONSISTENT:
        if single_side_unknown:
            return (
                "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED",
                "SINGLE_SIDE_UNDETERMINED",
                "UNDETERMINED",
                ("SINGLE_SIDE_UNKNOWN",),
            )
        return "CONFLICT_LITERAL", "CROSS_TEXT_LITERAL_CONFLICT", "RESOLVED", ()

    if compliance_tier is not None:
        if compliance_tier == "UNDETERMINED_ATTR":
            s_lbl = "SINGLE_SIDE_UNDETERMINED" if compliance_blockers == ("SINGLE_SIDE_UNKNOWN",) else "BRIDGE_ATTRIBUTION_UNDETERMINED"
            return "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED", s_lbl, "UNDETERMINED", compliance_blockers
        if compliance_tier in ("LITERAL", "TRUSTED"):
            return "COMPLIANCE_VIOLATION", "NORMATIVE_COMPLIANCE_VIOLATION", "RESOLVED", ()
        return (
            "ANALYST_ASSUMPTION_COMPLIANCE_VIOLATION" if use_analyst_label else "COMPLIANCE_VIOLATION",
            "ANALYST_ASSUMPTION_COMPLIANCE_VIOLATION",
            "RESOLVED",
            (),
        )

    if has_overflow:
        if cons_cf_only:
            return "QUANTITATIVE_SCENARIO_INFEASIBLE", "QUANTITATIVE_SCENARIO_INFEASIBLE", "RESOLVED", ()
        return "CONFLICT_LITERAL", "LITERAL_QUANTITATIVE_OVERFLOW", "RESOLVED", ()

    if has_bridges and proven_subset_unsat:
        if proven_subset_blockers:
            return (
                "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED",
                "BRIDGE_ATTRIBUTION_UNDETERMINED",
                "UNDETERMINED",
                proven_subset_blockers,
            )
        return "CONFLICT_ONLY_WITH_BRIDGE", "SOURCED_RULE_OR_AXIOM_CONFLICT", "RESOLVED", ()

    if has_bridges and bridged_verd == QueryVerdict.INCONSISTENT:
        blockers: List[str] = []
        if single_side_unknown:
            blockers.append("SINGLE_SIDE_UNKNOWN")
        if lit_verd == QueryVerdict.UNDETERMINED:
            blockers.append("LITERAL_BASELINE_UNKNOWN")
        if b_self_verd == QueryVerdict.UNDETERMINED:
            blockers.append("BRIDGE_SELF_UNKNOWN")
        if v1_b_verd == QueryVerdict.UNDETERMINED or v2_b_verd == QueryVerdict.UNDETERMINED:
            blockers.append("BRIDGED_SIDE_UNKNOWN")

        if blockers:
            return (
                "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED",
                "BRIDGE_ATTRIBUTION_UNDETERMINED",
                "UNDETERMINED",
                tuple(blockers),
            )

        # Here `v1_self == CONSISTENT`, `v2_self == CONSISTENT`, `lit_verd == CONSISTENT`,
        # `b_self == CONSISTENT`, and both bridged single sides are `CONSISTENT`!
        if bridge_cls in ("UNIVERSAL_AXIOM_BRIDGE", "SOURCED_LEXICAL_BRIDGE") or proven_subset_unsat:
            return "CONFLICT_ONLY_WITH_BRIDGE", "SOURCED_RULE_OR_AXIOM_CONFLICT", "RESOLVED", ()
        if proven_subset_undetermined:
            return (
                "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED",
                "BRIDGE_ATTRIBUTION_UNDETERMINED",
                "UNDETERMINED",
                ("TRUSTED_SUBSET_UNKNOWN",),
            )
        return (
            "ANALYST_ASSUMPTION_CONFLICT" if use_analyst_label else "CONFLICT_ONLY_WITH_BRIDGE",
            "ANALYST_ASSUMPTION_CONFLICT",
            "RESOLVED",
            (),
        )

    if single_side_unknown:
        return "UNDETERMINED", "SINGLE_SIDE_UNDETERMINED", "NOT_APPLICABLE", ()

    if (
        lit_verd == QueryVerdict.UNDETERMINED
        or b_self_verd == QueryVerdict.UNDETERMINED
        or bridged_verd == QueryVerdict.UNDETERMINED
        or v1_b_verd == QueryVerdict.UNDETERMINED
        or v2_b_verd == QueryVerdict.UNDETERMINED
        or compliance_undetermined
    ):
        return "UNDETERMINED", "UNDETERMINED", "NOT_APPLICABLE", ()

    return "CONSISTENT", "CONSISTENT", "NOT_APPLICABLE", ()


def _countable_conflict(r: UniversalVerificationResult) -> bool:
    """An unindexed diagnostic proof does not establish a dated conflict."""
    if r.gate_status == "REJECTED_TEMPORAL_FLATTENING":
        return False
    verdicts = {key: lane.get("verdict") for key, lane in r.solver_receipts.items()}
    if any(verdicts.get(key) == "INCONSISTENT" for key in (
        "v1_self", "v2_self", "without_bridge", "compliance_without_bridge", "compliance_with_trusted_bridge",
    )):
        return True
    if r.final_verdict in ("COMPLIANCE_VIOLATION", "ANALYST_ASSUMPTION_COMPLIANCE_VIOLATION"):
        return True
    if verdicts.get("trusted_bridge_subset") == "INCONSISTENT" and verdicts.get("trusted_bridge_self") != "INCONSISTENT":
        unilateral = any(verdicts.get(f"{side}_with_trusted_bridge") == "INCONSISTENT" for side in ("v1", "v2"))
        if verdicts.get("without_bridge") != "CONSISTENT" or not unilateral:
            return True
    return r.gate_status not in ("REJECTED_UNSAT_BRIDGE", "REJECTED_UNILATERAL_BRIDGE") and (
        r.verdict_with_bridge == "INCONSISTENT" or r.final_verdict == "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED"
    )


def verify_proposal_jsonl(
    jsonl_path: str | Path,
    allow_l3: bool = True,
    corpus_manifest: Optional[str | Path] = None,
    strict_governance: bool = False,
    *,
    audit_profile: str = "legacy-v04",
    as_of: Optional[str] = None,
    trusted_rules: Optional[Mapping[str, Mapping[str, Any]]] = None,
) -> Dict[str, Any]:
    p = Path(jsonl_path).resolve()
    trusted_corpus = (
        load_trusted_corpus_index(corpus_manifest, audit_profile=audit_profile, as_of=as_of)
        if corpus_manifest is not None
        else None
    )
    raw_text = p.read_text(encoding="utf-8-sig")
    lines = re.split(r"\r?\n", raw_text)
    rows: List[UniversalVerificationResult] = []
    for idx, line in enumerate(lines, 1):
        s = line.strip()
        if not s:
            continue
        try:
            obj = strict_json_loads(s)
            if not isinstance(obj, Mapping):
                raise ASTValidationError(f"Line {idx} must be a JSON object")
            rows.append(
                verify_proposal_record(
                    obj,
                    allow_l3=allow_l3,
                    trusted_corpus=trusted_corpus,
                    strict_governance=strict_governance,
                    audit_profile=audit_profile,
                    trusted_rules=trusted_rules,
                )
            )
        except (ASTValidationError, ValueError, TypeError) as exc:
            rows.append(UniversalVerificationResult(
                sample_id=f"line_{idx}",
                lang="unknown",
                gate_status="REJECTED_MALFORMED_RECORD",
                purification_blocked=False,
                purification_countermodels=(),
                verdict_without_bridge="UNDETERMINED",
                verdict_with_bridge="UNDETERMINED",
                v1_consistent_with_bridge=None,
                v2_consistent_with_bridge=None,
                conservation_overflow_codes=(),
                final_verdict="ABSTAIN_INVALID_PROPOSAL",
                diagnostic_detail=f"Line {idx}: {exc}",
            ))

    return {
        "pipeline_version": "0.5.0-anchored-contracts",
        "input_file": p.name,
        "total_samples": len(rows),
        "purification_overcommitments_blocked": sum(1 for r in rows if r.purification_blocked),
        "purification_weakenings_neutralized": sum(
            1 for r in rows if r.purification_status == "NEUTRALIZED_WEAKENING"
        ),
        "purification_undetermined_fallbacks": sum(
            1 for r in rows if r.purification_status == "UNDETERMINED_PURIFICATION"
        ),
        "rejected_invalid_proposals": sum(1 for r in rows if r.final_verdict == "ABSTAIN_INVALID_PROPOSAL"),
        "abstained_unsupported": sum(1 for r in rows if r.final_verdict == "ABSTAIN_UNSUPPORTED"),
        "undetermined_horizon": sum(1 for r in rows if r.final_verdict == "UNDETERMINED"),
        "formal_unsat_attribution_undetermined": sum(
            1 for r in rows if r.final_verdict == "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED"
        ),
        "proven_formal_conflicts": sum(_countable_conflict(r) for r in rows),
        "results": [asdict(r) for r in rows],
    }
