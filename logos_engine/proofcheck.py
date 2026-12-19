# -*- coding: utf-8 -*-
"""DP2.5 Independent Narrow-Fragment Proof & Certificate Verifier (`proofcheck.py`).

Row 3 of the MIT Axiomatic Design Lower-Triangular Matrix (immediately after `json_ast`):
- Internal imports: ONLY `invariants` (Row 0) and `l0_calculus` data classes / model evaluator (Row 1).
- NEVER invokes `_solve_signed_tableau`, `check_consistency`, `check_entailment`, or `subst_formula`
  from `l0_calculus` — performs 100% independent local rule, substitution, Eigen-freshness,
  branch-scoping, and SHA-256 query-binding verification.
"""
from __future__ import annotations

import hashlib
import json
from typing import Any, Dict, Optional, Sequence, Set, Tuple

from .invariants import TemporalCertificate, TemporalConstraint, verify_temporal_certificate
from .l0_calculus import (
    And,
    Atom,
    Const,
    EvaluationReceipt,
    Exists,
    ForAll,
    Formula,
    Implies,
    Not,
    Or,
    ProofAlpha,
    ProofBeta,
    ProofClose,
    ProofDelta,
    ProofGamma,
    ProofSignedFormula,
    ProofStep,
    QueryVerdict,
    TableauClosureProof,
    Var,
    _validate_closed_well_sorted_formulas,
    EvalBudgetExceededError,
    eval_in_model,
    verify_countermodel_well_formed,
)


def _independent_subst(f: Formula, var_name: str, term: Const) -> Formula:
    """Independent capture-respecting substitution (`f[var_name := term]`) for proof verification."""
    if isinstance(f, Atom):
        new_args = tuple(
            term if (isinstance(a, Var) and a.name == var_name and a.sort == term.sort) else a
            for a in f.args
        )
        return Atom(f.predicate, new_args, event_id=f.event_id)
    if isinstance(f, Not):
        return Not(_independent_subst(f.sub, var_name, term))
    if isinstance(f, And):
        return And(_independent_subst(f.left, var_name, term), _independent_subst(f.right, var_name, term))
    if isinstance(f, Or):
        return Or(_independent_subst(f.left, var_name, term), _independent_subst(f.right, var_name, term))
    if isinstance(f, Implies):
        return Implies(
            _independent_subst(f.antecedent, var_name, term),
            _independent_subst(f.consequent, var_name, term),
        )
    if isinstance(f, ForAll):
        if f.var == var_name:
            return f
        return ForAll(f.var, f.sort, _independent_subst(f.body, var_name, term))
    if isinstance(f, Exists):
        if f.var == var_name:
            return f
        return Exists(f.var, f.sort, _independent_subst(f.body, var_name, term))
    raise ValueError(f"Unsupported formula node `{type(f).__name__}` in narrow proof fragment")


def _independent_collect_consts(f: Formula, out: Set[Const]) -> None:
    if isinstance(f, Atom):
        for a in f.args:
            if isinstance(a, Const):
                out.add(a)
    elif isinstance(f, Not):
        _independent_collect_consts(f.sub, out)
    elif isinstance(f, (And, Or)):
        _independent_collect_consts(f.left, out)
        _independent_collect_consts(f.right, out)
    elif isinstance(f, Implies):
        _independent_collect_consts(f.antecedent, out)
        _independent_collect_consts(f.consequent, out)
    elif isinstance(f, (ForAll, Exists)):
        _independent_collect_consts(f.body, out)
    else:
        raise ValueError(f"Unsupported formula node `{type(f).__name__}` in narrow proof fragment")


def _independent_canonical_formula(f: Formula) -> Any:
    if isinstance(f, Atom):
        args_obj = [
            {"kind": "const", "name": a.name, "sort": a.sort, "scope": a.concept_scope}
            if isinstance(a, Const)
            else {"kind": "var", "name": a.name, "sort": a.sort}
            for a in f.args
        ]
        return {"op": "atom", "pred": f.predicate, "args": args_obj, "event_id": f.event_id}
    if isinstance(f, Not):
        return {"op": "not", "sub": _independent_canonical_formula(f.sub)}
    if isinstance(f, And):
        return {"op": "and", "left": _independent_canonical_formula(f.left), "right": _independent_canonical_formula(f.right)}
    if isinstance(f, Or):
        return {"op": "or", "left": _independent_canonical_formula(f.left), "right": _independent_canonical_formula(f.right)}
    if isinstance(f, Implies):
        return {"op": "implies", "ant": _independent_canonical_formula(f.antecedent), "con": _independent_canonical_formula(f.consequent)}
    if isinstance(f, ForAll):
        return {"op": "forall", "var": f.var, "sort": f.sort, "body": _independent_canonical_formula(f.body)}
    if isinstance(f, Exists):
        return {"op": "exists", "var": f.var, "sort": f.sort, "body": _independent_canonical_formula(f.body)}
    raise ValueError(f"Unsupported formula node `{type(f).__name__}` in narrow proof fragment")


def _independent_query_sha256(
    query_kind: str,
    expected_signed: Sequence[Tuple[bool, Formula]],
    domain_mode: str,
    epistemic_system: str,
) -> str:
    payload = {
        "format": "logos-proof/v1",
        "query_kind": query_kind,
        "domain_mode": domain_mode,
        "epistemic_system": epistemic_system,
        "signed_formulas": [
            {"sign": bool(sg), "formula": _independent_canonical_formula(fm)}
            for sg, fm in expected_signed
        ],
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _identifier(value: Any) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _register_const(term: Const, sorts: Dict[str, str]) -> Optional[str]:
    if not all(_identifier(s) for s in (term.name, term.sort, term.concept_scope)):
        return "Constant name, sort and concept_scope must be non-empty strings"
    if sorts.setdefault(term.name, term.sort) != term.sort:
        return f"Constant `{term.name}` sort collision"
    return None


def _independent_validate_closed_narrow_formula(
    f: Any,
    env: Dict[str, str],
    pred_sigs: Dict[str, Tuple[str, ...]],
    const_sorts: Dict[str, str],
) -> Tuple[Optional[str], bool]:
    """Independently checks closedness, sort consistency, and quantifier presence without invoking L0 solver."""
    if isinstance(f, Atom):
        if not _identifier(f.predicate):
            return "Atom predicate must be a non-empty string", False
        if f.event_id is not None and not _identifier(f.event_id):
            return "Atom event_id must be None or a non-empty string", False
        if not isinstance(f.args, tuple):
            return "Atom args must be a tuple of terms", False
        arg_sorts = []
        for a in f.args:
            if not isinstance(a, (Const, Var)):
                return f"Invalid term `{a!r}` in Atom `{f.predicate}`", False
            if isinstance(a, Var):
                if not _identifier(a.name) or not _identifier(a.sort):
                    return "Invalid variable name or sort", False
                if a.name not in env:
                    return f"Unbound free variable `{a.name}` in narrow proof query", False
                if env[a.name] != a.sort:
                    return f"Bound variable `{a.name}` sort `{a.sort}` != quantifier sort `{env[a.name]}`", False
            else:
                err = _register_const(a, const_sorts)
                if err is not None:
                    return err, False
            arg_sorts.append(a.sort)
        sig = tuple(arg_sorts)
        if f.predicate in pred_sigs and pred_sigs[f.predicate] != sig:
            return f"Predicate `{f.predicate}` signature collision {pred_sigs[f.predicate]} vs {sig}", False
        pred_sigs[f.predicate] = sig
        return None, False
    if isinstance(f, Not):
        return _independent_validate_closed_narrow_formula(f.sub, env, pred_sigs, const_sorts)
    if isinstance(f, (And, Or)):
        e1, q1 = _independent_validate_closed_narrow_formula(f.left, env, pred_sigs, const_sorts)
        if e1 is not None:
            return e1, q1
        e2, q2 = _independent_validate_closed_narrow_formula(f.right, env, pred_sigs, const_sorts)
        return e2, (q1 or q2)
    if isinstance(f, Implies):
        e1, q1 = _independent_validate_closed_narrow_formula(f.antecedent, env, pred_sigs, const_sorts)
        if e1 is not None:
            return e1, q1
        e2, q2 = _independent_validate_closed_narrow_formula(f.consequent, env, pred_sigs, const_sorts)
        return e2, (q1 or q2)
    if isinstance(f, (ForAll, Exists)):
        if not _identifier(f.var) or not _identifier(f.sort):
            return "Quantifier variable and sort must be non-empty strings", True
        next_env = dict(env)
        next_env[f.var] = f.sort
        eb, _ = _independent_validate_closed_narrow_formula(f.body, next_env, pred_sigs, const_sorts)
        return eb, True
    return f"Unsupported formula node `{type(f).__name__}` in narrow proof fragment", False


def verify_tableau_closure_proof(
    expected_signed: Sequence[Tuple[bool, Formula]],
    proof: Optional[TableauClosureProof],
    *,
    expected_query_kind: Optional[str] = None,
    expected_domain_mode: str = "constant",
    expected_epistemic_system: str = "T",
    ignore_hash_for_structural_test: bool = False,
) -> Tuple[bool, str]:
    """Independently verifies a `TableauClosureProof` without invoking any `l0_calculus` solver."""
    if not isinstance(proof, TableauClosureProof):
        return False, "Missing or invalid `TableauClosureProof` object"
    if proof.format_version != "logos-proof/v1":
        return False, f"Unsupported proof format_version `{proof.format_version}`"
    if expected_domain_mode != "constant" or proof.domain_mode != "constant":
        return False, "logos-proof/v1 supports only `constant` domain_mode"
    if expected_epistemic_system not in ("T", "S4", "S5"):
        return False, f"Unsupported epistemic_system `{expected_epistemic_system}`"
    if proof.epistemic_system != expected_epistemic_system:
        return False, f"Proof epistemic_system `{proof.epistemic_system}` != expected `{expected_epistemic_system}`"
    if expected_query_kind is not None and proof.query_kind != expected_query_kind:
        return False, f"Proof query_kind `{proof.query_kind}` != expected `{expected_query_kind}`"
    if proof.fragment not in ("propositional-or-ground-fo", "first-order-constant-domain"):
        return False, f"Unsupported proof fragment `{proof.fragment}`"
    if not isinstance(expected_signed, Sequence) or not isinstance(proof.root_nodes, Sequence):
        return False, "Expected signed query and proof root_nodes must be sequences"
    if len(proof.root_nodes) != len(expected_signed) or not expected_signed:
        return False, "Root node count does not match expected signed query"

    pred_sigs: Dict[str, Tuple[str, ...]] = {}
    const_sorts: Dict[str, str] = {}
    query_has_quant = False
    for pair in expected_signed:
        if not isinstance(pair, tuple) or len(pair) != 2 or not isinstance(pair[0], bool):
            return False, f"Malformed signed formula pair `{pair!r}`"
        err_fm, has_q = _independent_validate_closed_narrow_formula(pair[1], {}, pred_sigs, const_sorts)
        if err_fm is not None:
            return False, err_fm
        query_has_quant = query_has_quant or has_q

    derived_fragment = "first-order-constant-domain" if query_has_quant else "propositional-or-ground-fo"
    if proof.fragment != derived_fragment:
        return False, f"Proof fragment `{proof.fragment}` mismatches derived query fragment `{derived_fragment}`"

    try:
        exp_sha = _independent_query_sha256(
            proof.query_kind, expected_signed, expected_domain_mode, expected_epistemic_system
        )
    except ValueError as exc:
        return False, str(exc)

    if not ignore_hash_for_structural_test and proof.input_sha256 != exp_sha:
        return False, f"Query SHA-256 mismatch: proof `{proof.input_sha256}` != expected `{exp_sha}`"

    used_ids_global: Set[int] = set()
    root_scope: Dict[int, ProofSignedFormula] = {}
    for idx, ((exp_sg, exp_fm), rnode) in enumerate(zip(expected_signed, proof.root_nodes)):
        if not isinstance(rnode, ProofSignedFormula) or not _is_strict_int(rnode.node_id):
            return False, f"Invalid root node at index {idx}"
        if rnode.node_id in used_ids_global:
            return False, f"Duplicate root node_id {rnode.node_id}"
        if rnode.world != "w0" or rnode.sign is not exp_sg or rnode.formula != exp_fm:
            return False, f"Root node #{idx} mismatches expected signed query formula"
        used_ids_global.add(rnode.node_id)
        root_scope[rnode.node_id] = rnode

    def register_fresh_node(nd: ProofSignedFormula, scope: Dict[int, ProofSignedFormula]) -> Optional[str]:
        if not isinstance(nd, ProofSignedFormula):
            return "Derived item is not a `ProofSignedFormula`"
        if not _is_strict_int(nd.node_id):
            return f"Invalid node_id `{nd.node_id!r}`"
        if nd.node_id in used_ids_global or nd.node_id in scope:
            return f"Duplicate or reused node_id {nd.node_id}"
        if nd.world != "w0" or not isinstance(nd.sign, bool):
            return f"Unexpected world `{nd.world}` or sign `{nd.sign!r}` in single-world FOL proof"
        err_d, _ = _independent_validate_closed_narrow_formula(nd.formula, {}, pred_sigs, const_sorts)
        if err_d is not None:
            return err_d
        try:
            _independent_canonical_formula(nd.formula)
        except ValueError as exc:
            return str(exc)
        used_ids_global.add(nd.node_id)
        return None

    def check_step(step: Optional[ProofStep], scope: Dict[int, ProofSignedFormula], depth: int) -> Tuple[bool, str]:
        if step is None:
            return False, "Missing proof sub-step (`None`)"
        if depth > 256:
            return False, "Proof depth exceeds verification bound (256)"

        if isinstance(step, ProofClose):
            if not _is_strict_int(step.positive_id) or not _is_strict_int(step.negative_id):
                return False, "Close node IDs must be integers"
            pos = scope.get(step.positive_id)
            neg = scope.get(step.negative_id)
            if pos is None or neg is None:
                return False, f"Close references out-of-branch node(s) ({step.positive_id}, {step.negative_id})"
            if pos.sign is not True or neg.sign is not False:
                return False, "Close requires `positive_id` sign=True and `negative_id` sign=False"
            if pos.world != neg.world or pos.formula != neg.formula:
                return False, "Close nodes do not share identical world and formula"
            return True, "OK"

        if isinstance(step, ProofAlpha):
            if not _is_strict_int(step.principal_id) or not isinstance(step.derived_nodes, Sequence):
                return False, "Alpha step principal_id must be int and derived_nodes a sequence"
            pr = scope.get(step.principal_id)
            if pr is None:
                return False, f"Alpha step `{step.rule_id}` references out-of-scope principal {step.principal_id}"
            fm, sg = pr.formula, pr.sign
            expected_pairs: Optional[Tuple[Tuple[bool, Formula], ...]] = None
            if step.rule_id == "NOT_T" and sg is True and isinstance(fm, Not):
                expected_pairs = ((False, fm.sub),)
            elif step.rule_id == "NOT_F" and sg is False and isinstance(fm, Not):
                expected_pairs = ((True, fm.sub),)
            elif step.rule_id == "AND_T" and sg is True and isinstance(fm, And):
                expected_pairs = ((True, fm.left), (True, fm.right))
            elif step.rule_id == "OR_F" and sg is False and isinstance(fm, Or):
                expected_pairs = ((False, fm.left), (False, fm.right))
            elif step.rule_id == "IMPLIES_F" and sg is False and isinstance(fm, Implies):
                expected_pairs = ((True, fm.antecedent), (False, fm.consequent))
            if expected_pairs is None:
                return False, f"Illegal alpha rule `{step.rule_id}` on principal ({sg}, {type(fm).__name__})"
            if len(step.derived_nodes) != len(expected_pairs):
                return False, f"Alpha rule `{step.rule_id}` derived count mismatch"
            next_scope = dict(scope)
            for d_nd, (esg, efm) in zip(step.derived_nodes, expected_pairs):
                err = register_fresh_node(d_nd, next_scope)
                if err is not None:
                    return False, err
                if d_nd.sign != esg or d_nd.formula != efm:
                    return False, f"Alpha rule `{step.rule_id}` derived formula/sign mismatch"
                next_scope[d_nd.node_id] = d_nd
            return check_step(step.child, next_scope, depth + 1)

        if isinstance(step, ProofBeta):
            if not _is_strict_int(step.principal_id):
                return False, "Beta step principal_id must be int"
            if step.left_child is None or step.right_child is None:
                return False, f"Beta rule `{step.rule_id}` missing left or right child proof"
            pr = scope.get(step.principal_id)
            if pr is None:
                return False, f"Beta step `{step.rule_id}` references out-of-scope principal {step.principal_id}"
            fm, sg = pr.formula, pr.sign
            expected_lr: Optional[Tuple[Tuple[bool, Formula], Tuple[bool, Formula]]] = None
            if step.rule_id == "AND_F" and sg is False and isinstance(fm, And):
                expected_lr = ((False, fm.left), (False, fm.right))
            elif step.rule_id == "OR_T" and sg is True and isinstance(fm, Or):
                expected_lr = ((True, fm.left), (True, fm.right))
            elif step.rule_id == "IMPLIES_T" and sg is True and isinstance(fm, Implies):
                expected_lr = ((False, fm.antecedent), (True, fm.consequent))
            if expected_lr is None:
                return False, f"Illegal beta rule `{step.rule_id}` on principal ({sg}, {type(fm).__name__})"
            (lsg, lfm), (rsg, rfm) = expected_lr
            err_l = register_fresh_node(step.left_node, scope)
            if err_l is not None:
                return False, err_l
            if step.left_node.sign != lsg or step.left_node.formula != lfm:
                return False, f"Beta rule `{step.rule_id}` left_node mismatch"
            err_r = register_fresh_node(step.right_node, scope)
            if err_r is not None:
                return False, err_r
            if step.right_node.sign != rsg or step.right_node.formula != rfm:
                return False, f"Beta rule `{step.rule_id}` right_node mismatch"

            left_scope = dict(scope)
            left_scope[step.left_node.node_id] = step.left_node
            ok_l, msg_l = check_step(step.left_child, left_scope, depth + 1)
            if not ok_l:
                return False, msg_l

            right_scope = dict(scope)
            right_scope[step.right_node.node_id] = step.right_node
            return check_step(step.right_child, right_scope, depth + 1)

        if isinstance(step, (ProofGamma, ProofDelta)):
            if not _is_strict_int(step.principal_id) or step.principal_id not in scope:
                return False, "Invalid or out-of-scope quantifier principal"
            pr = scope[step.principal_id]
            fm, sg = pr.formula, pr.sign
            if not isinstance(fm, (ForAll, Exists)):
                return False, "Expected quantified principal"
            universal = isinstance(fm, ForAll)
            rule = ("FORALL" if universal else "EXISTS") + ("_T" if sg else "_F")
            if step.rule_id != rule or isinstance(step, ProofGamma) != (universal == sg):
                return False, f"Illegal quantifier rule `{step.rule_id}`"
            term = step.term if isinstance(step, ProofGamma) else step.fresh_const
            if not isinstance(term, Const) or term.sort != fm.sort:
                return False, "Quantifier argument must be a constant of the bound sort"
            err = _register_const(term, const_sorts)
            if err is not None:
                return False, err
            if isinstance(step, ProofDelta):
                in_branch_consts: Set[Const] = set()
                for sn in scope.values():
                    _independent_collect_consts(sn.formula, in_branch_consts)
                if term in in_branch_consts:
                    return False, f"Delta Eigen-constant `{term!r}` is NOT fresh on branch"
            nd = step.derived_node
            err = register_fresh_node(nd, scope)
            if err is not None:
                return False, err
            if nd.sign != sg or nd.formula != _independent_subst(fm.body, fm.var, term):
                return False, "Quantifier result mismatches capture-safe substitution"
            return check_step(step.child, {**scope, nd.node_id: nd}, depth + 1)

        return False, f"Unknown proof step type `{type(step).__name__}`"

    return check_step(proof.root_step, root_scope, 0)


def verify_evaluation_receipt_proof(
    *,
    premises: Sequence[Formula],
    conclusion: Optional[Formula],
    receipt: EvaluationReceipt,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
) -> Tuple[bool, str]:
    """Verifies an `EvaluationReceipt` proof certificate (plus premise SAT witness for non-vacuous entailment)."""
    try:
        return _replay_receipt_proof(premises, conclusion, receipt, domain_mode, epistemic_system)
    except EvalBudgetExceededError:
        return False, "Premise SAT witness evaluation exceeded bounded step budget"


def _replay_receipt_proof(premises, conclusion, receipt, domain_mode, epistemic_system):
    if not isinstance(receipt, EvaluationReceipt):
        return False, "Missing or invalid `EvaluationReceipt` object"
    if not isinstance(premises, Sequence) or isinstance(premises, (str, bytes)):
        return False, "`premises` must be a sequence of `Formula` objects"
    if receipt.proof_certificate is None:
        return False, "Receipt carries no `proof_certificate` (outside narrow v1 proof fragment)"

    if conclusion is None or receipt.verdict == QueryVerdict.INCONSISTENT:
        if receipt.verdict != QueryVerdict.INCONSISTENT:
            return False, f"Expected INCONSISTENT receipt for consistency proof, got {receipt.verdict}"
        if conclusion is not None:
            ok_c, err_c = _validate_closed_well_sorted_formulas([*premises, conclusion])
            if not ok_c:
                return False, err_c
        return verify_tableau_closure_proof(
            [(True, p) for p in premises],
            receipt.proof_certificate,
            expected_query_kind="CONSISTENCY_UNSAT",
            expected_domain_mode=domain_mode,
            expected_epistemic_system=epistemic_system,
        )

    if receipt.verdict in (QueryVerdict.ENTAILED, QueryVerdict.REFUTED):
        if premises:
            pw = receipt.premise_sat_witness
            if pw is None:
                return False, "Non-vacuous entailment/refutation receipt missing `premise_sat_witness`"
            ok_wf, msg_wf = verify_countermodel_well_formed(
                pw,
                epistemic_system=epistemic_system,
                formulas=premises,
                expected_domain_mode=domain_mode,
            )
            if not ok_wf:
                return False, f"Premise SAT witness ill-formed: {msg_wf}"
            if not all(eval_in_model(pw, pw.root_world, p, strict_vocabulary=True) for p in premises):
                return False, "Premise SAT witness fails to satisfy premises"
        q_kind = (
            "ENTAILMENT_NEG_CONCLUSION_UNSAT"
            if receipt.verdict == QueryVerdict.ENTAILED
            else "REFUTATION_POS_CONCLUSION_UNSAT"
        )
        c_sign = False if receipt.verdict == QueryVerdict.ENTAILED else True
        return verify_tableau_closure_proof(
            [(True, p) for p in premises] + [(c_sign, conclusion)],
            receipt.proof_certificate,
            expected_query_kind=q_kind,
            expected_domain_mode=domain_mode,
            expected_epistemic_system=epistemic_system,
        )

    return False, f"Unsupported receipt verdict `{receipt.verdict}` for UNSAT proof verification"


__all__ = [
    "TemporalCertificate",
    "TemporalConstraint",
    "verify_evaluation_receipt_proof",
    "verify_tableau_closure_proof",
    "verify_temporal_certificate",
]
