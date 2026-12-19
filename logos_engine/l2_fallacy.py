# -*- coding: utf-8 -*-
"""L2 Blade: Anti-Bamboozle Fallacy Detector & Minimal Missing-Bridge Abductor.

Replaces v0.1's broken heuristic `Engine 1` with genuine L0 Tableau verification:
- Rejects dangling premises (`E00_UNBOUND_PREMISE`) AND dangling rule IDs (`E00_UNBOUND_RULE`, fixes I05).
- Detects circular proof graphs (`E03_CIRCULAR_PROOF`).
- Detects concept-scope equivocation across arbitrary nested formulas (`E01_SCOPE_MISMATCH`).
- Runs L0 `check_entailment`:
  * `P(a) -> ¬P(a)` is caught as `E07_SELF_REFUTING_INFERENCE` (fixes I01).
  * `P(a) -> P(b)`, `loves(a,b) -> loves(b,a)`, `◇P -> □P`, `∃Swan White + ∀Swan Bird -> ∀Swan White`
    all fail entailment with concrete countermodels (fixes I02, I03, I04, I06).
  * Unjustified jumps (`P(a) -> Q(a)` or `¬buy(you, X) -> ¬filial(you)`) NEVER pass;
    they return `QueryVerdict.NEEDS_ASSUMPTION` or `NOT_ENTAILED` (fixes I08, I09) and synthesize
    an arity-preserving, quantifier-preserving candidate bridge checked for consistency (fixes I10).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from .l0_calculus import (
    And, Countermodel, EvaluationReceipt, Formula, Implies, ParseStatus, QueryVerdict,
    _validate_closed_well_sorted_formulas, check_consistency, check_entailment,
    collect_constants_and_sorts,
)


@dataclass(frozen=True)
class ProvenanceTag:
    """Structured provenance (fixes v0.1 fake universal integer credibility lattice)."""
    source_kind: str                       # "observed", "reported", "assumed", "derived", "receipt"
    holder: str
    verified_receipt_id: Optional[str] = None


@dataclass(frozen=True)
class StepNode:
    node_id: str
    formula: Formula
    provenance: ProvenanceTag
    premise_ids: Tuple[str, ...] = ()      # Either dependency field makes this a derivation.
    rule_ids: Tuple[str, ...] = ()         # Explicit bridging rules (must exist in graph!)


@dataclass(frozen=True)
class FallacyDiagnostic:
    code: str
    node_id: str
    message: str
    witness_ids: Tuple[str, ...]
    countermodel: Optional[Countermodel] = None
    candidate_bridge: Optional[Formula] = None


@dataclass(frozen=True)
class ArgumentAuditReport:
    parse_status: ParseStatus
    verdict: QueryVerdict
    diagnostics: Tuple[FallacyDiagnostic, ...]


def _scopes(formulas: Iterable[Formula]) -> Dict[str, Set[str]]:
    by_sort, _ = collect_constants_and_sorts(formulas)
    scopes: Dict[str, Set[str]] = {}
    for constants in by_sort.values():
        for term in constants:
            scopes.setdefault(term.name, set()).add(term.concept_scope)
    return scopes


def _conjunct_formulas(fs: Sequence[Formula]) -> Optional[Formula]:
    if not fs:
        return None
    acc = fs[0]
    for nxt in fs[1:]:
        acc = And(acc, nxt)
    return acc


_FAILURES = {
    QueryVerdict.UNDETERMINED: ("E10_UNDETERMINED_INFERENCE_HORIZON", "超出有界 L0 搜索视野，真值未决。"),
    QueryVerdict.INCONSISTENT: ("E09_INCONSISTENT_PREMISES", "所依赖的前提集合自身已自相矛盾。"),
    QueryVerdict.REFUTED: ("E07_SELF_REFUTING_INFERENCE", "与前提相悖，前提推出该结论的否定。"),
}


def audit_argument_graph(nodes: Dict[str, StepNode]) -> ArgumentAuditReport:
    diags: List[FallacyDiagnostic] = []

    # 1. Validate all premise_ids and rule_ids exist (fixes I05!)
    dependencies = {}
    for nid in sorted(nodes):
        step = nodes[nid]
        if nid != step.node_id:
            diags.append(FallacyDiagnostic("E00_NODE_ID_MISMATCH", nid, f"图键 `{nid}` 与节点编号 `{step.node_id}` 不符。",
                                           (nid, step.node_id)))
        dependencies[nid] = tuple(dict.fromkeys((*step.premise_ids, *step.rule_ids)))
        for ids, code, label in ((step.premise_ids, "E00_UNBOUND_PREMISE", "前提"),
                                 (step.rule_ids, "E00_UNBOUND_RULE", "桥接规则")):
            missing = tuple(dict.fromkeys(i for i in ids if i not in nodes))
            if missing:
                diags.append(FallacyDiagnostic(code, nid, f"步骤 `{nid}` 引用了不存在的{label}编号：{', '.join(missing)}",
                                               (nid, *missing)))

    if diags:
        return ArgumentAuditReport(ParseStatus.INVALID_INPUT, QueryVerdict.UNDETERMINED, tuple(diags))

    # 2. Detect circular dependency cycles across premise_ids + rule_ids
    postorder: List[str] = []
    visiting: Set[str] = set()
    visited: Set[str] = set()

    def dfs(cur: str, stack: List[str]) -> None:
        visiting.add(cur)
        stack.append(cur)
        for dep in dependencies[cur]:
            if dep in visiting:
                idx = stack.index(dep)
                cyc = tuple(stack[idx:] + [dep])
                diags.append(FallacyDiagnostic(
                    code="E03_CIRCULAR_PROOF",
                    node_id=cur,
                    message=f"检测到循环论证闭环：{' -> '.join(cyc)}",
                    witness_ids=cyc,
                ))
            elif dep not in visited:
                dfs(dep, stack)
        stack.pop()
        visiting.remove(cur)
        visited.add(cur)
        postorder.append(cur)

    for nid in sorted(nodes):
        if nid not in visited:
            dfs(nid, [])

    if diags:
        return ArgumentAuditReport(ParseStatus.RESOLVED, QueryVerdict.NOT_ENTAILED, tuple(diags))

    # 3. Audit every inference step via L0 Tableau + Scope & Provenance checks
    outcomes = {QueryVerdict.ENTAILED}

    def record_failure(receipt: EvaluationReceipt, nid: str, witnesses: Tuple[str, ...]) -> None:
        code, reason = _FAILURES[receipt.verdict]
        diags.append(FallacyDiagnostic(code, nid, f"步骤 `{nid}` {reason}", witnesses, receipt.countermodel))
        outcomes.add(receipt.verdict)

    has_derived = False

    roots = {}
    root_checks = {}
    for nid in postorder:
        step = nodes[nid]
        support_ids = dependencies[nid]
        derived = bool(support_ids or step.provenance.source_kind == "derived")
        base = frozenset().union(*(roots[s] for s in support_ids)) if derived else frozenset((nid,))
        roots[nid] = base
        context_ids = tuple(dict.fromkeys((*support_ids, *sorted(base))))
        query_ids = tuple(dict.fromkeys((*context_ids, nid)))
        valid, reason = _validate_closed_well_sorted_formulas([nodes[s].formula for s in query_ids])
        if not valid:
            invalid = FallacyDiagnostic("E00_INVALID_FORMULA", nid, reason, query_ids)
            return ArgumentAuditReport(ParseStatus.INVALID_INPUT, QueryVerdict.UNDETERMINED, (invalid,))
        if not derived:
            continue
        has_derived = True

        # 3a. Provenance non-fabrication check: derived step cannot claim independent verification receipt
        if step.provenance.verified_receipt_id is not None:
            diags.append(FallacyDiagnostic(
                code="E04_PROVENANCE_FABRICATION",
                node_id=nid,
                message=f"推导步骤 `{nid}` 属于派生产物，不得伪造独立外部核验回执。",
                witness_ids=(nid,),
            ))
            outcomes.add(QueryVerdict.NOT_ENTAILED)

        support_formulas = [nodes[sid].formula for sid in support_ids]

        # 3b. Concept-scope equivocation check across support -> conclusion
        prem_scopes = _scopes(support_formulas)
        for cname, conc_sset in _scopes((step.formula,)).items():
            if cname in prem_scopes and not conc_sset.issubset(prem_scopes[cname]):
                diags.append(FallacyDiagnostic(
                    code="E01_SCOPE_MISMATCH",
                    node_id=nid,
                    message=(
                        f"概念作用域偷换：实体 `{cname}` 在前提中限定为 {sorted(prem_scopes[cname])}，"
                        f"在结论 `{nid}` 中滑移为 {sorted(conc_sset)}。"
                    ),
                    witness_ids=(*support_ids, nid),
                ))

        rec = check_entailment(support_formulas, step.formula)
        # L0 already checks the direct support. Only merged/indirect roots
        # require a separate joint query (shared by targets with the same roots).
        if base and base != set(support_ids):
            if base not in root_checks:
                root_checks[base] = check_consistency([nodes[s].formula for s in sorted(base)])
            joint = root_checks[base]
            if joint.verdict != QueryVerdict.CONSISTENT:
                record_failure(joint, nid, (*sorted(base), nid))
                if rec.verdict in _FAILURES:
                    record_failure(rec, nid, (*support_ids, nid))
                continue
        if rec.verdict == QueryVerdict.ENTAILED:
            continue
        if rec.verdict in _FAILURES:
            record_failure(rec, nid, (*support_ids, nid))
            continue

        # Otherwise NOT_ENTAILED: synthesize arity-preserving, quantifier-preserving candidate bridge
        prem_conj = _conjunct_formulas(support_formulas)
        cand_bridge = Implies(prem_conj, step.formula) if prem_conj else step.formula
        if check_consistency([*(nodes[s].formula for s in context_ids), cand_bridge]).verdict != QueryVerdict.CONSISTENT:
            cand_bridge = None

        diags.append(FallacyDiagnostic(
            code="H01_NON_SEQUITUR_MISSING_BRIDGE" if support_ids else "E08_UNSUPPORTED_ZERO_PREMISE_CLAIM",
            node_id=nid,
            message=(
                f"推导 `{nid}` 不成立（已构造反例模型）：现有前提不足以推出 `{step.formula}`；"
                f"若要强行成立，说话人必须额外认领隐含桥接假设。"
            ),
            witness_ids=(*support_ids, nid),
            countermodel=rec.countermodel,
            candidate_bridge=cand_bridge,
        ))
        outcomes.add(QueryVerdict.NEEDS_ASSUMPTION if cand_bridge is not None else QueryVerdict.NOT_ENTAILED)

    if not has_derived:
        cons = check_consistency([n.formula for n in nodes.values()])
        return ArgumentAuditReport(cons.parse_status, cons.verdict, tuple(diags))

    priority = (QueryVerdict.INCONSISTENT, QueryVerdict.REFUTED, QueryVerdict.UNDETERMINED,
                QueryVerdict.NOT_ENTAILED, QueryVerdict.NEEDS_ASSUMPTION, QueryVerdict.ENTAILED)
    return ArgumentAuditReport(ParseStatus.RESOLVED, next(v for v in priority if v in outcomes), tuple(diags))
