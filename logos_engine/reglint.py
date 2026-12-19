# -*- coding: utf-8 -*-
"""DP7 Deterministic Regulatory & Clause Structural Linter (`reglint.py`), inspired by the public Lexifina (2026) legal-code structural audit benchmark.

Row 7 of the MIT Axiomatic Design Lower-Triangular Matrix:
- Internal imports: ONLY `invariants` (Row 0). Zero solver / SQLite / LLM coupling!
- Catches structural defects in statutes, contracts, corporate policies, and engineering specs
  BEFORE spending formal solver budgets:
    * `REGLINT_DUPLICATE_CLAUSE_ID`: duplicate article/section identifiers;
    * `REGLINT_DANGLING_CROSS_REF`: explicit or inline (`第X条` / `Section X`) reference to a missing clause;
    * `REGLINT_CIRCULAR_REF_CHAIN`: circular cross-reference / definitional cycle (`A -> B -> A`);
    * `REGLINT_UNDEFINED_RESTRICTED_TERM`: required or restricted term used without a defining clause;
    * `REGLINT_SCHEDULE_SUM_MISMATCH`: exact `Decimal` schedule/partition sum mismatch.
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
import re
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple

from .invariants import NumericInput, exact_decimal_context, to_exact_decimal

_ZH_CLAUSE_REF_RE = re.compile(r"(第[0-9一二三四五六七八九十百千]+条)")
_EN_CLAUSE_REF_RE = re.compile(r"\b(Section\s+\d+(?:\.\d+)*)\b", re.IGNORECASE)


def _canonical_clause_key(raw_id: str) -> str:
    clean = re.sub(r"\s+", " ", raw_id.strip())
    if re.match(r"^section\s+\d+(?:\.\d+)*$", clean, re.IGNORECASE):
        return "section " + clean.split(" ", 1)[1]
    return clean


@dataclass(frozen=True)
class ClauseEntry:
    clause_id: str
    text: str
    refs: Tuple[str, ...] = ()
    defined_terms: Tuple[str, ...] = ()
    definition_refs: Tuple[str, ...] = ()


@dataclass(frozen=True)
class ScheduleTable:
    table_id: str
    declared_total: NumericInput
    rows: Tuple[Tuple[str, NumericInput], ...]
    tolerance: NumericInput = Decimal("0")


@dataclass(frozen=True)
class ReglintDiagnostic:
    code: str
    location_id: str
    message: str
    witness_items: Tuple[str, ...]
    severity: str = "ERROR"


@dataclass(frozen=True)
class ReglintReport:
    is_clean: bool
    clause_count: int
    schedule_count: int
    diagnostics: Tuple[ReglintDiagnostic, ...]


def _extract_inline_refs(text: str) -> Tuple[str, ...]:
    found: List[str] = []
    seen_keys: Set[str] = set()
    for m in _ZH_CLAUSE_REF_RE.finditer(text):
        tok = m.group(1).strip()
        k = _canonical_clause_key(tok)
        if k not in seen_keys:
            seen_keys.add(k)
            found.append(tok)
    for m in _EN_CLAUSE_REF_RE.finditer(text):
        tok = re.sub(r"\s+", " ", m.group(1).strip())
        k = _canonical_clause_key(tok)
        if k not in seen_keys:
            seen_keys.add(k)
            found.append(tok)
    return tuple(found)


def _find_cycles_iterative(adj: Dict[str, List[str]]) -> List[Tuple[str, Tuple[str, ...]]]:
    """Iterative explicit-stack DFS cycle finder safe on deep graphs (`>10,000` nodes)."""
    visiting: Set[str] = set()
    visited: Set[str] = set()
    seen_cycles: Set[FrozenSet[str]] = set()
    results: List[Tuple[str, Tuple[str, ...]]] = []

    for start in sorted(adj.keys()):
        if start in visited:
            continue
        stack: List[Tuple[str, int]] = [(start, 0)]
        path: List[str] = [start]
        path_pos: Dict[str, int] = {start: 0}
        visiting.add(start)

        while stack:
            u, c_idx = stack[-1]
            nbrs = adj.get(u, ())
            if c_idx < len(nbrs):
                stack[-1] = (u, c_idx + 1)
                v = nbrs[c_idx]
                if v in visiting:
                    idx = path_pos[v]
                    cyc = tuple(path[idx:] + [v])
                    ckey = frozenset(path[idx:])
                    if ckey not in seen_cycles:
                        seen_cycles.add(ckey)
                        results.append((u, cyc))
                elif v not in visited:
                    visiting.add(v)
                    path_pos[v] = len(path)
                    path.append(v)
                    stack.append((v, 0))
            else:
                stack.pop()
                path.pop()
                path_pos.pop(u, None)
                visiting.remove(u)
                visited.add(u)

    return results


def lint_clause_document(
    clauses: Sequence[ClauseEntry],
    *,
    required_terms: Sequence[str] = (),
    schedules: Sequence[ScheduleTable] = (),
) -> ReglintReport:
    """Runs deterministic structural, cross-reference, definitional-cycle, term & schedule checks."""
    diags: List[ReglintDiagnostic] = []

    canonical_to_display: Dict[str, str] = {}
    dup_reported: Set[str] = set()
    defined_pool: Set[str] = set()
    ordinary_adj: Dict[str, List[str]] = {}
    def_adj: Dict[str, List[str]] = {}

    for c in clauses:
        cid = c.clause_id.strip()
        ckey = _canonical_clause_key(cid)
        if ckey in canonical_to_display and ckey not in dup_reported:
            dup_reported.add(ckey)
            diags.append(
                ReglintDiagnostic(
                    code="REGLINT_DUPLICATE_CLAUSE_ID",
                    location_id=cid,
                    message=f"条款编号 `{cid}` 重复出现，将导致交叉引用消歧失败。",
                    witness_items=(cid,),
                    severity="ERROR",
                )
            )
        canonical_to_display.setdefault(ckey, cid)
        for dt in c.defined_terms:
            if dt.strip():
                defined_pool.add(dt.strip())

    for c in clauses:
        cid_disp = canonical_to_display[_canonical_clause_key(c.clause_id.strip())]
        self_ckey = _canonical_clause_key(cid_disp)

        ordinary_raw: List[Tuple[str, bool]] = [(r, True) for r in c.refs]
        for inl in _extract_inline_refs(c.text):
            if _canonical_clause_key(inl) != self_ckey:
                ordinary_raw.append((inl, False))

        seen_ord_keys: Set[str] = set()
        for raw_target, is_explicit in ordinary_raw:
            rt = raw_target.strip()
            if not rt:
                continue
            tkey = _canonical_clause_key(rt)
            if tkey in seen_ord_keys:
                continue
            seen_ord_keys.add(tkey)
            if tkey not in canonical_to_display:
                diags.append(
                    ReglintDiagnostic(
                        code="REGLINT_DANGLING_CROSS_REF",
                        location_id=cid_disp,
                        message=f"条款 `{cid_disp}` 引用了不存在的目标条款 `{rt}`。",
                        witness_items=(cid_disp, rt),
                        severity="ERROR",
                    )
                )
            else:
                target_disp = canonical_to_display[tkey]
                if tkey != self_ckey or is_explicit:
                    ordinary_adj.setdefault(cid_disp, []).append(target_disp)

        seen_def_keys: Set[str] = set()
        for raw_def in c.definition_refs:
            rd = raw_def.strip()
            if not rd:
                continue
            dkey = _canonical_clause_key(rd)
            if dkey in seen_def_keys:
                continue
            seen_def_keys.add(dkey)
            if dkey not in canonical_to_display:
                diags.append(
                    ReglintDiagnostic(
                        code="REGLINT_DANGLING_CROSS_REF",
                        location_id=cid_disp,
                        message=f"条款 `{cid_disp}` 的定义依赖指向不存在的目标条款 `{rd}`。",
                        witness_items=(cid_disp, rd),
                        severity="ERROR",
                    )
                )
            else:
                def_adj.setdefault(cid_disp, []).append(canonical_to_display[dkey])

    def_cycle_sets: Set[FrozenSet[str]] = set()
    for loc_u, cyc in _find_cycles_iterative(def_adj):
        def_cycle_sets.add(frozenset(cyc[:-1]))
        diags.append(
            ReglintDiagnostic(
                code="REGLINT_CIRCULAR_REF_CHAIN",
                location_id=loc_u,
                message=f"检测到条款定义展开死锁闭环：{' -> '.join(cyc)}",
                witness_items=cyc,
                severity="ERROR",
            )
        )

    for loc_u, cyc in _find_cycles_iterative(ordinary_adj):
        if frozenset(cyc[:-1]) in def_cycle_sets:
            continue
        diags.append(
            ReglintDiagnostic(
                code="REGLINT_MUTUAL_CROSS_REF_NOTICE",
                location_id=loc_u,
                message=f"检测到普通条款双向交叉引用提示：{' -> '.join(cyc)}",
                witness_items=cyc,
                severity="WARNING",
            )
        )

    for req_t in required_terms:
        t_clean = req_t.strip()
        if t_clean and t_clean not in defined_pool:
            users = tuple(dict.fromkeys(c.clause_id.strip() for c in clauses if t_clean in c.text))
            diags.append(
                ReglintDiagnostic(
                    code="REGLINT_UNDEFINED_RESTRICTED_TERM",
                    location_id=users[0] if users else "DOCUMENT",
                    message=f"受控术语 `{t_clean}` 在正文中被使用或列入必检清单，但缺少明确定义条款。",
                    witness_items=(t_clean, *users),
                    severity="ERROR",
                )
            )

    for sch in schedules:
        d_tot = to_exact_decimal(sch.declared_total)
        d_tol = to_exact_decimal(sch.tolerance)
        if d_tot is None or d_tol is None or d_tol < Decimal("0"):
            diags.append(
                ReglintDiagnostic(
                    code="REGLINT_INVALID_SCHEDULE_NUMBER",
                    location_id=sch.table_id,
                    message=f"附表 `{sch.table_id}` 的合计值或容差不是合法有限十进制数。",
                    witness_items=(sch.table_id,),
                    severity="ERROR",
                )
            )
            continue
        row_vals: List[Decimal] = []
        bad_rows: List[str] = []
        for r_label, r_val in sch.rows:
            dv = to_exact_decimal(r_val)
            if dv is None:
                bad_rows.append(r_label)
            else:
                row_vals.append(dv)
        if bad_rows:
            diags.append(
                ReglintDiagnostic(
                    code="REGLINT_INVALID_SCHEDULE_NUMBER",
                    location_id=sch.table_id,
                    message=f"附表 `{sch.table_id}` 存在非法数值行：{', '.join(bad_rows)}",
                    witness_items=(sch.table_id, *bad_rows),
                    severity="ERROR",
                )
            )
            continue
        try:
            with exact_decimal_context([*row_vals, d_tot, d_tol]):
                actual_sum = sum(row_vals, Decimal("0"))
                sum_mismatch = abs(actual_sum - d_tot) > d_tol
        except ValueError:
            diags.append(
                ReglintDiagnostic(
                    code="REGLINT_DECIMAL_RESOURCE_LIMIT",
                    location_id=sch.table_id,
                    message=f"附表 `{sch.table_id}` 数值跨度超出平台精确十进制上限。",
                    witness_items=(sch.table_id,),
                    severity="ERROR",
                )
            )
            continue
        if sum_mismatch:
            diags.append(
                ReglintDiagnostic(
                    code="REGLINT_SCHEDULE_SUM_MISMATCH",
                    location_id=sch.table_id,
                    message=(
                        f"附表 `{sch.table_id}` 分项精确加总为 {actual_sum}，"
                        f"与声明合计 {d_tot} 不一致（允许容差 {d_tol}）。"
                    ),
                    witness_items=(sch.table_id, str(actual_sum), str(d_tot)),
                    severity="ERROR",
                )
            )

    return ReglintReport(
        is_clean=not any(d.severity == "ERROR" for d in diags),
        clause_count=len(clauses),
        schedule_count=len(schedules),
        diagnostics=tuple(diags),
    )
