# -*- coding: utf-8 -*-
"""DP0 Pure Stateless Temporal & Exact-Decimal Conservation Invariants (`invariants.py`).

Row 0 of the MIT Axiomatic Design Lower-Triangular Matrix:
- ZERO internal `logos_engine` imports (strictly standard library only).
- ZERO `sqlite3` or disk I/O dependencies.
- Fixes P0-5: `is_temporal_satisfiable` strictly validates `kind in ('<', '==')` so direct
  callers can never receive a silent `True` on unsupported operators (`<=`, `!=`, etc.).
- Preserves the 4,096-config exhaustively verified temporal `<`/`==` MUS solver and exact
  `Decimal` conservation bound solver with subset-minimal overflow witnesses.
"""
from __future__ import annotations

from collections import deque
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import (
    Context,
    Decimal,
    DivisionByZero,
    InvalidOperation,
    MAX_EMAX,
    MAX_PREC,
    MIN_EMIN,
    Overflow,
    ROUND_HALF_EVEN,
    localcontext,
)
from enum import Enum
import math
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple, Union

NumericInput = Union[Decimal, int, float, str]
Dict_Str_List = dict[str, List[str]]
MAX_EXACT_DECIMAL_LIT_CHARS = 512
MAX_EXACT_DECIMAL_EXP = 4096
MAX_EXACT_DECIMAL_PREC = 4096


class InvariantStatus(str, Enum):
    RESOLVED = "RESOLVED"
    INVALID_INPUT = "INVALID_INPUT"
    UNSUPPORTED = "UNSUPPORTED"


@dataclass(frozen=True)
class TemporalConstraint:
    left_event: str
    kind: str  # Strictly "<" or "=="
    right_event: str
    source_claim_id: str


@dataclass(frozen=True)
class TemporalCycleStep:
    constraint_index: int
    from_event: str
    to_event: str
    kind: str  # "<" or "=="


@dataclass(frozen=True)
class TemporalUnsatCertificate:
    steps: Tuple[TemporalCycleStep, ...]


@dataclass(frozen=True)
class TemporalSatCertificate:
    ranks: Dict[str, int]


TemporalCertificate = Union[TemporalSatCertificate, TemporalUnsatCertificate]


@dataclass(frozen=True)
class ConservationPart:
    label: str
    value: NumericInput
    source_claim_id: str


@dataclass(frozen=True)
class DimensionalConservationLedger:
    ledger_id: str
    unit: str
    total_bound: NumericInput
    bound_source_id: str
    parts: Tuple[ConservationPart, ...]
    allow_negative: bool = False
    disjoint_partition: bool = True
    tolerance: NumericInput = Decimal("0")


@dataclass(frozen=True)
class LedgerDiagnostic:
    code: str
    engine: str
    message: str
    minimal_witness_ids: Tuple[str, ...]
    minimality_status: str = "NOT_APPLICABLE"


def _within_exact_decimal_bounds(d: Decimal) -> Optional[Decimal]:
    if not d.is_finite():
        return None
    tup = d.as_tuple()
    if len(tup.digits) > MAX_EXACT_DECIMAL_PREC or abs(int(tup.exponent)) > MAX_EXACT_DECIMAL_EXP:
        return None
    if d != 0 and abs(d.adjusted()) > MAX_EXACT_DECIMAL_EXP:
        return None
    return d


def to_exact_decimal(val: NumericInput) -> Optional[Decimal]:
    if isinstance(val, bool):
        return None
    if isinstance(val, Decimal):
        return _within_exact_decimal_bounds(val)
    if isinstance(val, int):
        if val.bit_length() > 1705:
            return None
        s_int = str(val)
        if len(s_int) > MAX_EXACT_DECIMAL_LIT_CHARS:
            return None
        return _within_exact_decimal_bounds(Decimal(s_int))
    if isinstance(val, float):
        if not math.isfinite(val):
            return None
        s_flt = str(val)
        if len(s_flt) > MAX_EXACT_DECIMAL_LIT_CHARS:
            return None
        return _within_exact_decimal_bounds(Decimal(s_flt))
    if isinstance(val, str):
        s = val.strip()
        if not s or len(s) > MAX_EXACT_DECIMAL_LIT_CHARS:
            return None
        try:
            with localcontext(Context(prec=MAX_EXACT_DECIMAL_PREC + 16, traps=[InvalidOperation])):
                d = Decimal(s)
            return _within_exact_decimal_bounds(d)
        except InvalidOperation:
            return None
    return None


@contextmanager
def exact_decimal_context(values: Sequence[Decimal]):
    """Constructs a fresh, isolated `decimal.Context` immune to caller ambient `Emax/Emin/traps`."""
    for v in values:
        if _within_exact_decimal_bounds(v) is None:
            raise ValueError("Decimal value exceeds exact precision or exponent bounds")
    non_zero = [v for v in values if v != 0]
    if not values:
        needed_prec = 64
        exp_bound = 999999
    else:
        max_top = max((v.adjusted() for v in non_zero), default=0)
        min_exp = min(int(v.as_tuple().exponent) for v in values)
        carry_digits = len(str(len(values)))
        needed_prec = max(64, (max_top - min_exp) + carry_digits + 32)
        max_abs_adj = max(abs(max_top), abs(min_exp))
        exp_bound = max(999999, max_abs_adj + needed_prec + 64)

    max_work_prec = min(MAX_PREC, 2 * MAX_EXACT_DECIMAL_EXP + MAX_EXACT_DECIMAL_PREC + 64)
    if needed_prec > max_work_prec or exp_bound > MAX_EMAX or -exp_bound < MIN_EMIN:
        raise ValueError("Requested exact Decimal precision or exponent exceeds platform bounds")

    isolated_ctx = Context(
        prec=needed_prec,
        rounding=ROUND_HALF_EVEN,
        Emin=-exp_bound,
        Emax=exp_bound,
        capitals=1,
        clamp=0,
        flags=[],
        traps=[InvalidOperation, DivisionByZero, Overflow],
    )
    with localcontext(isolated_ctx) as ctx:
        yield ctx


def certify_temporal_constraints(
    constraints: Sequence[TemporalConstraint],
) -> Tuple[bool, TemporalCertificate]:
    """Determines `<` / `==` satisfiability and produces an independently checkable SAT rank or UNSAT cycle."""
    events: Set[str] = set()
    adj: Dict[str, List[Tuple[str, int, str]]] = {}
    strict_sources: List[Tuple[int, str, str]] = []

    for idx, rel in enumerate(constraints):
        if rel.kind not in ("<", "=="):
            raise ValueError(
                f"Unsupported temporal relation operator: {rel.kind!r}; only '<' and '==' are supported"
            )
        events.add(rel.left_event)
        events.add(rel.right_event)
        adj.setdefault(rel.left_event, []).append((rel.right_event, idx, rel.kind))
        if rel.kind == "==":
            adj.setdefault(rel.right_event, []).append((rel.left_event, idx, "=="))
        else:
            strict_sources.append((idx, rel.left_event, rel.right_event))

    for s_idx, u, v in strict_sources:
        first_step = TemporalCycleStep(s_idx, u, v, "<")
        if u == v:
            return False, TemporalUnsatCertificate(steps=(first_step,))
        q: deque[str] = deque([v])
        parent: Dict[str, Tuple[str, TemporalCycleStep]] = {}
        seen: Set[str] = {v}
        found = False
        while q:
            cur = q.popleft()
            if cur == u:
                found = True
                break
            for nxt, e_idx, e_kind in adj.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    parent[nxt] = (cur, TemporalCycleStep(e_idx, cur, nxt, e_kind))
                    q.append(nxt)
        if found:
            tail: List[TemporalCycleStep] = []
            walk = u
            while walk != v:
                prev_node, step_obj = parent[walk]
                tail.append(step_obj)
                walk = prev_node
            tail.reverse()
            return False, TemporalUnsatCertificate(steps=(first_step, *tail))

    eq_adj: Dict[str, List[str]] = {e: [] for e in events}
    for rel in constraints:
        if rel.kind == "==":
            eq_adj[rel.left_event].append(rel.right_event)
            eq_adj[rel.right_event].append(rel.left_event)

    comp_of: Dict[str, int] = {}
    comps: List[List[str]] = []
    for e in sorted(events):
        if e in comp_of:
            continue
        cid = len(comps)
        members: List[str] = []
        dq: deque[str] = deque([e])
        comp_of[e] = cid
        while dq:
            cur = dq.popleft()
            members.append(cur)
            for nb in eq_adj[cur]:
                if nb not in comp_of:
                    comp_of[nb] = cid
                    dq.append(nb)
        comps.append(members)

    dag_succ: Dict[int, Set[int]] = {i: set() for i in range(len(comps))}
    indeg: Dict[int, int] = {i: 0 for i in range(len(comps))}
    for rel in constraints:
        if rel.kind == "<":
            cu = comp_of[rel.left_event]
            cv = comp_of[rel.right_event]
            if cv not in dag_succ[cu]:
                dag_succ[cu].add(cv)
                indeg[cv] += 1

    comp_rank: Dict[int, int] = {i: 0 for i in range(len(comps))}
    ready: deque[int] = deque(sorted(i for i, d in indeg.items() if d == 0))
    while ready:
        cu = ready.popleft()
        for cv in sorted(dag_succ[cu]):
            if comp_rank[cu] + 1 > comp_rank[cv]:
                comp_rank[cv] = comp_rank[cu] + 1
            indeg[cv] -= 1
            if indeg[cv] == 0:
                ready.append(cv)

    ranks = {e: comp_rank[comp_of[e]] for e in sorted(events)}
    return True, TemporalSatCertificate(ranks=ranks)


def verify_temporal_certificate(
    constraints: Sequence[TemporalConstraint],
    certificate: TemporalCertificate,
) -> Tuple[bool, str]:
    """Independent verifier for `TemporalSatCertificate` and `TemporalUnsatCertificate` (no graph solver call)."""
    if not isinstance(constraints, Sequence):
        return False, "Constraints must be a sequence of `TemporalConstraint`"
    for rel in constraints:
        if (
            not isinstance(rel, TemporalConstraint)
            or not isinstance(rel.left_event, str)
            or not rel.left_event
            or not isinstance(rel.right_event, str)
            or not rel.right_event
            or rel.kind not in ("<", "==")
        ):
            return False, f"Invalid constraint {rel!r}"

    if isinstance(certificate, TemporalSatCertificate):
        ranks = certificate.ranks
        if (
            not isinstance(ranks, dict)
            or any(not isinstance(k, str) or isinstance(v, bool) or not isinstance(v, int) for k, v in ranks.items())
        ):
            return False, "SAT certificate ranks must map event names to integers"
        for idx, rel in enumerate(constraints):
            if rel.left_event not in ranks or rel.right_event not in ranks:
                return False, f"SAT certificate missing rank for constraint #{idx}"
            rl = ranks[rel.left_event]
            rr = ranks[rel.right_event]
            if rel.kind == "<" and not (rl < rr):
                return False, f"Constraint #{idx} ({rel.left_event} < {rel.right_event}) violated by ranks {rl} >= {rr}"
            if rel.kind == "==" and rl != rr:
                return False, f"Constraint #{idx} ({rel.left_event} == {rel.right_event}) violated by ranks {rl} != {rr}"
        return True, "Verified SAT integer rank assignment"

    if isinstance(certificate, TemporalUnsatCertificate):
        steps = certificate.steps
        if not isinstance(steps, Sequence) or isinstance(steps, (str, bytes)) or not steps:
            return False, "UNSAT cycle certificate cannot be empty"
        n = len(constraints)
        for pos, st in enumerate(steps):
            if (
                not isinstance(st, TemporalCycleStep)
                or isinstance(st.constraint_index, bool)
                or not isinstance(st.constraint_index, int)
                or not (0 <= st.constraint_index < n)
                or not isinstance(st.from_event, str)
                or not st.from_event
                or not isinstance(st.to_event, str)
                or not st.to_event
                or st.kind not in ("<", "==")
            ):
                return False, f"Step #{pos} is malformed or references invalid constraint index"
        has_strict = False
        for pos, st in enumerate(steps):
            orig = constraints[st.constraint_index]
            if st.kind != orig.kind:
                return False, f"Step #{pos} kind {st.kind!r} mismatches constraint #{st.constraint_index} kind {orig.kind!r}"
            if orig.kind == "<":
                if (st.from_event, st.to_event) != (orig.left_event, orig.right_event):
                    return False, f"Strict `<` step #{pos} endpoints do not match constraint #{st.constraint_index}"
                has_strict = True
            elif orig.kind == "==":
                if (st.from_event, st.to_event) not in (
                    (orig.left_event, orig.right_event),
                    (orig.right_event, orig.left_event),
                ):
                    return False, f"Equality `==` step #{pos} endpoints do not match constraint #{st.constraint_index}"
            nxt_step = steps[(pos + 1) % len(steps)]
            if st.to_event != nxt_step.from_event:
                return False, f"Broken cycle chain between step #{pos} ({st.to_event}) and #{(pos + 1) % len(steps)} ({nxt_step.from_event})"
        if not has_strict:
            return False, "UNSAT cycle must contain at least one strict `<` edge"
        return True, "Verified closed temporal `< / ==` cycle with strict inequality"

    return False, f"Unknown certificate type {type(certificate).__name__}"


def is_temporal_satisfiable(constraints: Sequence[TemporalConstraint]) -> bool:
    """Exact graph satisfiability for finite `<` and `==` point-event constraints."""
    sat, _ = certify_temporal_constraints(constraints)
    return sat


def extract_all_subset_minimal_temporal_cores(
    constraints: Sequence[TemporalConstraint],
    *,
    max_steps: int = 20000,
) -> List[Tuple[str, ...]]:
    """Computes ALL true subset-minimal unsatisfiable claim-ID cores (MUS) via Reiter hitting-set search."""
    if is_temporal_satisfiable(constraints):
        return []

    by_cid: dict[str, List[TemporalConstraint]] = {}
    for c in constraints:
        by_cid.setdefault(c.source_claim_id, []).append(c)
    cids = sorted(by_cid.keys())

    steps = 0

    def _sat_cids(active_cids: Iterable[str]) -> bool:
        nonlocal steps
        steps += 1
        if steps > max_steps:
            raise ValueError(f"Temporal MUS search exceeded max_steps={max_steps}; enumeration aborted.")
        sub_rels = [rel for cid in active_cids for rel in by_cid[cid]]
        return is_temporal_satisfiable(sub_rels)

    def _shrink_to_mus(unsat_pool: List[str]) -> FrozenSet[str]:
        core = list(unsat_pool)
        for cid in list(core):
            trial = [x for x in core if x != cid]
            if not _sat_cids(trial):
                core = trial
        return frozenset(core)

    minimal_cores: List[FrozenSet[str]] = []
    visited_hitting_sets: Set[FrozenSet[str]] = set()
    queue: deque[FrozenSet[str]] = deque([frozenset()])

    while queue:
        hs = queue.popleft()
        if hs in visited_hitting_sets:
            continue
        visited_hitting_sets.add(hs)

        # Find an already-discovered MUS not yet hit by `hs`
        unhit_mus: Optional[FrozenSet[str]] = None
        for m in minimal_cores:
            if m.isdisjoint(hs):
                unhit_mus = m
                break

        if unhit_mus is None:
            remaining = [c for c in cids if c not in hs]
            if _sat_cids(remaining):
                continue
            unhit_mus = _shrink_to_mus(remaining)
            if unhit_mus not in minimal_cores:
                minimal_cores.append(unhit_mus)

        for elem in sorted(unhit_mus):
            nhs = hs | {elem}
            if nhs not in visited_hitting_sets:
                queue.append(nhs)

    return sorted(tuple(sorted(core)) for core in minimal_cores)

def check_conservation_ledger(
    led: DimensionalConservationLedger,
    retracted_ids: Iterable[str] = (),
) -> Tuple[InvariantStatus, Tuple[LedgerDiagnostic, ...]]:
    """Pure stateless exact-Decimal conservation partition checker (zero SQLite)."""
    rset = set(retracted_ids)
    if led.bound_source_id in rset:
        return InvariantStatus.RESOLVED, ()

    active_parts = [p for p in led.parts if p.source_claim_id not in rset]
    d_bound = to_exact_decimal(led.total_bound)
    d_tol = to_exact_decimal(led.tolerance)
    if d_bound is None or d_tol is None or d_tol < Decimal("0"):
        return (
            InvariantStatus.INVALID_INPUT,
            (
                LedgerDiagnostic(
                    code="L3_E06_NONFINITE_NUMBER",
                    engine="CONSERVATION_SOLVER",
                    message=f"守恒账本 `{led.ledger_id}` 含有非有限上限或非法容差。",
                    minimal_witness_ids=(led.bound_source_id,),
                ),
            ),
        )

    parsed_parts: List[Tuple[ConservationPart, Decimal]] = []
    bad_finite: List[ConservationPart] = []
    for p in active_parts:
        dp = to_exact_decimal(p.value)
        if dp is None:
            bad_finite.append(p)
        else:
            parsed_parts.append((p, dp))

    if bad_finite:
        return (
            InvariantStatus.INVALID_INPUT,
            (
                LedgerDiagnostic(
                    code="L3_E06_NONFINITE_NUMBER",
                    engine="CONSERVATION_SOLVER",
                    message=f"守恒账本 `{led.ledger_id}` 分项含 NaN/Inf 非有限数值。",
                    minimal_witness_ids=tuple(dict.fromkeys(p.source_claim_id for p in bad_finite)),
                ),
            ),
        )

    if not led.allow_negative:
        neg_parts = [p for p, dv in parsed_parts if dv < Decimal("0")]
        if neg_parts:
            return (
                InvariantStatus.INVALID_INPUT,
                (
                    LedgerDiagnostic(
                        code="L3_E07_NEGATIVE_QUANTITY_FORBIDDEN",
                        engine="CONSERVATION_SOLVER",
                        message=f"非负存量账本 `{led.ledger_id}`（单位：{led.unit}）禁止负值分项。",
                        minimal_witness_ids=tuple(dict.fromkeys(p.source_claim_id for p in neg_parts)),
                    ),
                ),
            )

    if not led.disjoint_partition:
        return (
            InvariantStatus.UNSUPPORTED,
            (
                LedgerDiagnostic(
                    code="L3_E08_OVERLAPPING_PARTS_UNSUPPORTED",
                    engine="CONSERVATION_SOLVER",
                    message=f"账本 `{led.ledger_id}` 分项非互斥分解，禁止套用加总上限不等式。",
                    minimal_witness_ids=(led.bound_source_id,),
                ),
            ),
        )

    if not led.allow_negative and d_bound < Decimal("0"):
        return (
            InvariantStatus.INVALID_INPUT,
            (
                LedgerDiagnostic(
                    code="L3_E07_NEGATIVE_BOUND_FORBIDDEN",
                    engine="CONSERVATION_SOLVER",
                    message=f"非负存量账本 `{led.ledger_id}` 禁止负上限 {d_bound}。",
                    minimal_witness_ids=(led.bound_source_id,),
                ),
            ),
        )

    all_decimals = [d_bound, d_tol, *(dv for _, dv in parsed_parts)]
    try:
        with exact_decimal_context(all_decimals):
            d_total = sum((dv for _, dv in parsed_parts), Decimal("0"))
            d_limit = d_bound + d_tol
            overflowed = d_total > d_limit
            witness_sum = Decimal("0")
            chosen_cids: List[str] = [led.bound_source_id]
            min_status = "NOT_APPLICABLE"

            if overflowed:
                claim_order: List[str] = []
                claim_nets: Dict[str, Decimal] = {}
                for pp, dv in parsed_parts:
                    cid = pp.source_claim_id
                    if cid not in claim_nets:
                        claim_order.append(cid)
                        claim_nets[cid] = Decimal("0")
                    claim_nets[cid] = claim_nets[cid] + dv

                has_negative_non_bound_claim = led.allow_negative and any(
                    net < Decimal("0")
                    for cid, net in claim_nets.items()
                    if cid != led.bound_source_id
                )
                if has_negative_non_bound_claim:
                    chosen_cids.extend(cid for cid in claim_order if cid != led.bound_source_id)
                    witness_sum = sum((claim_nets.get(cid, Decimal("0")) for cid in chosen_cids), Decimal("0"))
                    min_status = "UNPROVEN_NON_MONOTONE_NEGATIVE"
                else:
                    running = claim_nets.get(led.bound_source_id, Decimal("0"))
                    if running <= d_limit:
                        pos_claims = sorted(
                            [
                                (cid, claim_nets[cid])
                                for cid in claim_order
                                if cid != led.bound_source_id and claim_nets[cid] > Decimal("0")
                            ],
                            key=lambda item: item[1],
                            reverse=True,
                        )
                        for cid, c_net in pos_claims:
                            chosen_cids.append(cid)
                            running = running + c_net
                            if running > d_limit:
                                break
                    dropped_cids: Set[str] = set()
                    for cid in reversed(chosen_cids[1:]):
                        cand_sum = running - claim_nets.get(cid, Decimal("0"))
                        if cand_sum > d_limit:
                            dropped_cids.add(cid)
                            running = cand_sum
                    if dropped_cids:
                        chosen_cids = [x for x in chosen_cids if x not in dropped_cids]

                    witness_sum = sum((claim_nets.get(x, Decimal("0")) for x in chosen_cids), Decimal("0"))
                    assert witness_sum > d_limit
                    min_status = "CERTIFIED_SUBSET_MINIMAL"
    except ValueError:
        return (
            InvariantStatus.UNSUPPORTED,
            (
                LedgerDiagnostic(
                    code="L3_E09_DECIMAL_RESOURCE_LIMIT",
                    engine="CONSERVATION_SOLVER",
                    message=f"账本 `{led.ledger_id}` 数值精度或指数跨度超出平台上限。",
                    minimal_witness_ids=(led.bound_source_id,),
                ),
            ),
        )

    if overflowed:
        label_kind = "最小超额子集加总" if min_status == "CERTIFIED_SUBSET_MINIMAL" else "活动账本净额加总"
        return (
            InvariantStatus.RESOLVED,
            (
                LedgerDiagnostic(
                    code="E05_CONSERVATION_OVERFLOW",
                    engine="CONSERVATION_SOLVER",
                    message=(
                        f"存量配平越界（{led.ledger_id}, 单位 {led.unit}）："
                        f"{label_kind} {witness_sum} 超出上限 {d_bound}（容差 {d_tol}）。"
                    ),
                    minimal_witness_ids=tuple(chosen_cids),
                    minimality_status=min_status,
                ),
            ),
        )

    return InvariantStatus.RESOLVED, ()
