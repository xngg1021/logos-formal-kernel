# -*- coding: utf-8 -*-
"""Standard Formal Verification & External Solver Interoperability Bridge (`solver_bridge.py`).

Connects Logos (`L0` multi-sorted FOL + `< / ==` temporal linear constraints) with the
broader formal methods and automated reasoning ecosystem while keeping `logos-formal-kernel`
100% pure-Python stdlib at install time:

1. `SMT-LIB v2.6` (`to_smtlib2` + live `Z3` Python / `z3` CLI / `cvc5` CLI execution)
2. `DIMACS CNF` (`to_dimacs_cnf` via linear-size equisatisfiable Tseitin encoding for CDCL SAT solvers)
3. `TPTP TFF` (`to_tptp_tff` typed first-order format for `Vampire` / `E Prover`)
4. `Lean 4` (`to_lean4_challenge` explicit-assumption theorem skeleton for `Lean 4` / `Comparator`)
5. Hybrid escalation (`check_entailment_hybrid`) & differential soundness cross-checking (`cross_check_entailment_with_smt`)
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import re
import shutil
import subprocess
import sys
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from .invariants import TemporalConstraint, is_temporal_satisfiable
from .json_ast import (
    canonical_formula_seq_sha256,
    formula_to_dict,
    validate_signature_consistency,
)
from .l0_calculus import (
    And,
    Atom,
    CondObl,
    Const,
    EvaluationReceipt,
    Exists,
    ForAll,
    Formula,
    Implies,
    Knows,
    ModalOp,
    Not,
    Or,
    ParseStatus,
    QueryVerdict,
    Says,
    Term,
    Var,
    _validate_closed_well_sorted_formulas,
    check_consistency,
    check_entailment,
)

_SIMPLE_IDENT_RE = re.compile(r"\A[A-Za-z_][A-Za-z0-9_]*\Z")
_USER_LEAN_IDENT_RE = re.compile(r"\A[A-Za-z][A-Za-z0-9_]{0,127}\Z")
_SAFE_VERSION_TOKEN_RE = re.compile(r"\b\d+(?:\.\d+){1,3}\b")
_ALLOWED_SMT_LOGICS = frozenset({"QF_UF", "UF", "QF_UFLIA", "UFLIA", "QF_LIA", "LIA", "QF_LRA", "LRA", "ALL"})
_SMTLIB_RESERVED = frozenset({
    "Bool", "Int", "Real", "String", "Array", "BitVec", "true", "false",
    "not", "and", "or", "xor", "distinct", "ite", "let", "forall", "exists",
    "match", "par", "assert", "check-sat", "declare-const", "declare-fun",
    "declare-sort", "define-fun", "define-sort", "exit", "get-assertions",
    "get-assignment", "get-info", "get-model", "get-option", "get-proof",
    "get-unsat-assumptions", "get-unsat-core", "get-value", "pop", "push",
    "reset", "reset-assertions", "set-info", "set-logic", "set-option",
})
_LEAN_RESERVED = frozenset({
    "theorem", "lemma", "axiom", "constant", "def", "abbrev", "structure", "class",
    "instance", "inductive", "coinductive", "where", "by", "sorry", "Prop", "Type",
    "Sort", "fun", "let", "in", "if", "then", "else", "forall", "exists", "true",
    "false", "namespace", "end", "section", "open", "import", "variable", "opaque",
    "noncomputable", "match", "nomatch", "example", "do", "have", "show", "from",
    "return", "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation",
    "infix", "infixl", "infixr", "prefix", "postfix", "mutual", "universe",
    "set_option", "attribute", "export", "prelude", "LogosExport",
    "And", "Or", "Not", "Iff", "True", "False", "Eq", "Nat", "Int", "Bool", "String",
})


class UnsupportedBridgeFragmentError(ValueError):
    """Raised when exporting non-classical modal/attribution operators to classical FOL/SAT targets."""


@dataclass(frozen=True)
class DimacsEncoding:
    dimacs_text: str
    num_vars: int
    num_clauses: int
    var_to_atom: Dict[int, str]
    atom_to_var: Dict[str, int]
    sha256: str


@dataclass(frozen=True)
class ExternalSMTReceipt:
    backend: str
    raw_status: str  # "unsat" | "sat" | "unknown" | "unavailable" | "error"
    smt2_sha256: str
    elapsed_ms: float
    model_sexpr: Optional[str] = None
    unsat_core: Tuple[str, ...] = ()
    detail: str = ""


@dataclass(frozen=True)
class HybridEntailmentReport:
    verdict: QueryVerdict
    resolved_by: str  # "logos_l0" | "logos_invariants" | "external_smt:<backend>" | "hybrid:logos_witness+<backend>" | "unresolved" | "invalid_input"
    logos_receipt: EvaluationReceipt
    external_premise_check: Optional[ExternalSMTReceipt] = None
    external_entailment_check: Optional[ExternalSMTReceipt] = None
    external_refutation_check: Optional[ExternalSMTReceipt] = None
    logos_premise_witness: Optional[EvaluationReceipt] = None
    notes: Tuple[str, ...] = ()


@dataclass(frozen=True)
class CrossCheckReport:
    status: str  # "AGREEMENT" | "EXTERNAL_REFINED_UNDETERMINED" | "EXTERNAL_UNAVAILABLE_OR_UNKNOWN" | "SOUNDNESS_MISMATCH"
    logos_verdict: QueryVerdict
    external_verdict: QueryVerdict
    backend: str
    logos_ms: float
    external_ms: float
    input_sha256: str
    detail: str = ""


class _UniqueSymbolAllocator:
    """Collision-free, deterministic symbol table guaranteeing bijective target identifiers."""

    def __init__(self, reserved: FrozenSet[str] = frozenset()) -> None:
        self._reserved = set(reserved)
        self._used: Set[str] = set()

    def _register_unique(self, stem: str) -> str:
        cand, seq = stem, 1
        while cand in self._reserved or cand in self._used:
            cand = f"{stem}__{seq}"
            seq += 1
        self._used.add(cand)
        return cand

    def alloc_ascii(self, prefix: str, raw: str, *, upper_first: bool = False) -> str:
        if not prefix or not prefix[0].isalpha():
            raise ValueError("Identifier prefix must begin with an ASCII letter")
        clean = re.sub(r"[^A-Za-z0-9_]", "_", raw)
        stem = f"{prefix}_{clean}" if clean else prefix
        stem = (stem[0].upper() if upper_first else stem[0].lower()) + stem[1:]
        return self._register_unique(stem)

    def alloc_smt(self, prefix: str, raw: str) -> str:
        clean = re.sub(r"[^A-Za-z0-9_]", "_", raw)[:48]
        stem = f"{prefix}_{clean}" if clean else prefix
        if not _SIMPLE_IDENT_RE.match(stem):
            stem = f"sym_{re.sub(r'[^A-Za-z0-9_]', '_', stem)}"
        return self._register_unique(stem)


def _lookup_term_sym(
    t: Term,
    const_map: Dict[Tuple[str, str, str], str],
    var_env: Dict[str, str],
) -> str:
    if isinstance(t, Const):
        return const_map[(t.sort, t.name, t.concept_scope)]
    if isinstance(t, Var):
        return var_env[t.name]
    raise TypeError(f"Unexpected term: {t!r}")


def _validate_temporal_constraints(temporal_constraints: Sequence[TemporalConstraint]) -> None:
    if isinstance(temporal_constraints, (str, bytes)) or not isinstance(temporal_constraints, Sequence):
        raise TypeError("`temporal_constraints` must be a sequence of `TemporalConstraint`")
    for idx, tc in enumerate(temporal_constraints):
        if not isinstance(tc, TemporalConstraint):
            raise TypeError(f"temporal_constraints[{idx}] must be a `TemporalConstraint`")
        if not isinstance(tc.left_event, str) or not tc.left_event.strip():
            raise ValueError(f"temporal_constraints[{idx}].left_event must be a non-empty string")
        if not isinstance(tc.right_event, str) or not tc.right_event.strip():
            raise ValueError(f"temporal_constraints[{idx}].right_event must be a non-empty string")
        if tc.kind not in ("<", "=="):
            raise ValueError(f"Unsupported temporal relation `{tc.kind}` at index {idx}")


def _ensure_classical_fol_fragment(formulas: Sequence[Formula], *, allow_quantifiers: bool = True) -> None:
    if isinstance(formulas, (str, bytes)) or not isinstance(formulas, Sequence):
        raise TypeError("`formulas` must be a sequence of `Formula`")
    for idx, fm in enumerate(formulas):
        if not isinstance(fm, Formula):
            raise TypeError(f"Element at index {idx} is not a `Formula`")
    if not formulas:
        return
    ok_wf, err_wf = _validate_closed_well_sorted_formulas(formulas)
    if not ok_wf:
        raise ValueError(err_wf)
    validate_signature_consistency(formulas)

    def walk(f: Formula) -> None:
        if isinstance(f, Atom):
            return
        if isinstance(f, Not):
            walk(f.sub)
            return
        if isinstance(f, (And, Or)):
            walk(f.left)
            walk(f.right)
            return
        if isinstance(f, Implies):
            walk(f.antecedent)
            walk(f.consequent)
            return
        if isinstance(f, (ForAll, Exists)):
            if not allow_quantifiers:
                raise UnsupportedBridgeFragmentError(
                    f"Quantifier `{type(f).__name__}` is not supported in propositional DIMACS CNF export"
                )
            walk(f.body)
            return
        if isinstance(f, (ModalOp, Says, Knows, CondObl)):
            raise UnsupportedBridgeFragmentError(
                f"Non-classical operator `{type(f).__name__}` cannot be soundlessly flattened into classical FOL/SAT"
            )
        raise UnsupportedBridgeFragmentError(f"Unsupported formula node `{type(f).__name__}`")

    for fm in formulas:
        walk(fm)


def _collect_fol_vocabulary(
    formulas: Sequence[Formula],
) -> Tuple[Set[str], Dict[Tuple[str, str, str], Const], Dict[Tuple[str, bool, str], Tuple[str, ...]], bool]:
    sorts: Set[str] = set()
    consts: Dict[Tuple[str, str, str], Const] = {}
    preds: Dict[Tuple[str, bool, str], Tuple[str, ...]] = {}
    has_quant = False

    def walk(f: Formula) -> None:
        nonlocal has_quant
        if isinstance(f, Atom):
            sig = tuple(a.sort for a in f.args)
            pkey = (f.predicate, f.event_id is not None, f.event_id or "")
            if pkey in preds and preds[pkey] != sig:
                raise ValueError(f"Predicate `{f.predicate}` signature mismatch across event scopes")
            preds[pkey] = sig
            for a in f.args:
                sorts.add(a.sort)
                if isinstance(a, Const):
                    consts[(a.sort, a.name, a.concept_scope)] = a
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or)):
            walk(f.left)
            walk(f.right)
        elif isinstance(f, Implies):
            walk(f.antecedent)
            walk(f.consequent)
        elif isinstance(f, (ForAll, Exists)):
            has_quant = True
            sorts.add(f.sort)
            walk(f.body)

    for fm in formulas:
        walk(fm)
    return sorts, consts, preds, has_quant


def to_smtlib2(
    premises: Sequence[Formula],
    conclusion: Optional[Formula] = None,
    *,
    temporal_constraints: Sequence[TemporalConstraint] = (),
    logic: Optional[str] = None,
    produce_models: bool = True,
    produce_unsat_cores: bool = False,
) -> str:
    """Compiles Logos multi-sorted FOL + `< / ==` temporal constraints into standard SMT-LIB v2.6."""
    if logic is not None and (not isinstance(logic, str) or logic not in _ALLOWED_SMT_LOGICS):
        raise ValueError(f"Unsupported SMT-LIB logic `{logic!r}`; allowed={sorted(_ALLOWED_SMT_LOGICS)}")
    _validate_temporal_constraints(temporal_constraints)
    all_fms = [*premises, *([conclusion] if conclusion is not None else [])]
    _ensure_classical_fol_fragment(all_fms, allow_quantifiers=True)

    sorts, consts, preds, has_quant = _collect_fol_vocabulary(all_fms)
    needs_uf = bool(sorts or consts or any(len(sig) > 0 for sig in preds.values()))
    eff_logic = logic or (
        ("UFLIA" if temporal_constraints else "UF")
        if has_quant
        else ("QF_UFLIA" if temporal_constraints else "QF_UF")
    )
    if has_quant and eff_logic.startswith("QF_"):
        raise ValueError(f"Quantified formulas require a quantified SMT-LIB logic, got `{eff_logic}`")
    if temporal_constraints and eff_logic not in ("QF_LIA", "LIA", "QF_UFLIA", "UFLIA", "ALL"):
        raise ValueError(
            f"Temporal integer constraints require integer arithmetic logic (`QF_LIA`, `LIA`, `QF_UFLIA`, `UFLIA`, or `ALL`), got `{eff_logic}`"
        )
    if needs_uf and eff_logic not in ("QF_UF", "UF", "QF_UFLIA", "UFLIA", "ALL"):
        raise ValueError(
            f"Uninterpreted sorts, constants, or non-nullary predicates require `UF*` or `ALL` logic, got `{eff_logic}`"
        )

    alloc = _UniqueSymbolAllocator(_SMTLIB_RESERVED)
    lines: List[str] = ["; Generated by Logos Formal Kernel v1.0.0 (SMT-LIB v2.6 Bridge)"]
    # SMT-LIB v2.6 §4.1.7 requires `:produce-models` and `:produce-unsat-cores` in `start` mode BEFORE `set-logic`!
    if produce_models:
        lines.append("(set-option :produce-models true)")
    if produce_unsat_cores:
        lines.append("(set-option :produce-unsat-cores true)")
    lines.append(f"(set-logic {eff_logic})")

    sort_sym_map: Dict[str, str] = {}
    for s in sorted(sorts):
        ss = alloc.alloc_smt("S", s)
        sort_sym_map[s] = ss
        lines.append(f"(declare-sort {ss} 0)")
        inh = alloc.alloc_smt("inhabitant", s)
        lines.append(f"(declare-const {inh} {ss})")

    const_sym_map: Dict[Tuple[str, str, str], str] = {}
    for ckey in sorted(consts.keys()):
        c_obj = consts[ckey]
        raw_c = f"{c_obj.sort}_{c_obj.name}" if c_obj.concept_scope == "default" else f"{c_obj.sort}_{c_obj.name}_{c_obj.concept_scope}"
        csym = alloc.alloc_smt("c", raw_c)
        const_sym_map[ckey] = csym
        lines.append(f"(declare-const {csym} {sort_sym_map[c_obj.sort]})")

    pred_sym_map: Dict[Tuple[str, bool, str], str] = {}
    for pkey in sorted(preds.keys()):
        pname, has_ev, ev_id = pkey
        raw_p = f"{pname}_ev_{ev_id}" if has_ev else pname
        psym = alloc.alloc_smt("P", raw_p)
        pred_sym_map[pkey] = psym
        arg_sorts = " ".join(sort_sym_map[s] for s in preds[pkey])
        if arg_sorts:
            lines.append(f"(declare-fun {psym} ({arg_sorts}) Bool)")
        else:
            lines.append(f"(declare-const {psym} Bool)")

    t_events = sorted({tc.left_event for tc in temporal_constraints} | {tc.right_event for tc in temporal_constraints})
    ev_sym_map = {ev: alloc.alloc_smt("t_ev", ev) for ev in t_events}
    for ev in t_events:
        lines.append(f"(declare-const {ev_sym_map[ev]} Int)")

    def render_fm(f: Formula, var_env: Dict[str, str]) -> str:
        if isinstance(f, Atom):
            psym = pred_sym_map[(f.predicate, f.event_id is not None, f.event_id or "")]
            if not f.args:
                return psym
            rendered_args = " ".join(_lookup_term_sym(a, const_sym_map, var_env) for a in f.args)
            return f"({psym} {rendered_args})"
        if isinstance(f, Not):
            return f"(not {render_fm(f.sub, var_env)})"
        if isinstance(f, And):
            return f"(and {render_fm(f.left, var_env)} {render_fm(f.right, var_env)})"
        if isinstance(f, Or):
            return f"(or {render_fm(f.left, var_env)} {render_fm(f.right, var_env)})"
        if isinstance(f, Implies):
            return f"(=> {render_fm(f.antecedent, var_env)} {render_fm(f.consequent, var_env)})"
        if isinstance(f, (ForAll, Exists)):
            bv = alloc.alloc_smt("v", f.var)
            nxt_env = dict(var_env)
            nxt_env[f.var] = bv
            kw = "forall" if isinstance(f, ForAll) else "exists"
            return f"({kw} (({bv} {sort_sym_map[f.sort]})) {render_fm(f.body, nxt_env)})"
        raise UnsupportedBridgeFragmentError(f"Unsupported formula node `{type(f).__name__}`")

    def _emit_assert(expr: str, lbl_prefix: str, lbl_arg: str) -> None:
        if produce_unsat_cores:
            lines.append(f"(assert (! {expr} :named {alloc.alloc_smt(lbl_prefix, lbl_arg)}))")
        else:
            lines.append(f"(assert {expr})")

    for idx, p in enumerate(premises):
        _emit_assert(render_fm(p, {}), "prem", str(idx))
    for tidx, tc in enumerate(temporal_constraints):
        op = "<" if tc.kind == "<" else "="
        _emit_assert(f"({op} {ev_sym_map[tc.left_event]} {ev_sym_map[tc.right_event]})", "temp", str(tidx))
    if conclusion is not None:
        _emit_assert(f"(not {render_fm(conclusion, {})})", "neg_goal", "0")

    lines.extend(("(check-sat)", "(exit)"))
    return "\n".join(lines) + "\n"


def to_dimacs_cnf(
    premises: Sequence[Formula],
    conclusion: Optional[Formula] = None,
) -> DimacsEncoding:
    """Linear-size equisatisfiable Tseitin transformation to standard DIMACS CNF (keyed by exact `Atom` AST)."""
    raw_check = [*premises, *([conclusion] if conclusion is not None else [])]
    _ensure_classical_fol_fragment(raw_check, allow_quantifiers=False)
    all_fms = [*premises, *([Not(conclusion)] if conclusion is not None else [])]
    if not all_fms:
        txt = "c Empty CNF\np cnf 0 0\n"
        return DimacsEncoding(txt, 0, 0, {}, {}, hashlib.sha256(txt.encode("utf-8")).hexdigest())

    atom_obj_to_var: Dict[Atom, int] = {}
    atom_to_var: Dict[str, int] = {}
    var_to_atom: Dict[int, str] = {}
    sub_cache: Dict[Formula, int] = {}
    clauses: List[Tuple[int, ...]] = []
    next_var = [1]

    def alloc_var() -> int:
        v = next_var[0]
        next_var[0] += 1
        return v

    def encode(f: Formula) -> int:
        if isinstance(f, Atom):
            if f not in atom_obj_to_var:
                v = alloc_var()
                atom_obj_to_var[f] = v
                canon_s = json.dumps(formula_to_dict(f), ensure_ascii=False, sort_keys=True, separators=(",", ":"))
                atom_to_var[canon_s] = v
                var_to_atom[v] = canon_s
            return atom_obj_to_var[f]
        if isinstance(f, Not):
            return -encode(f.sub)
        if f in sub_cache:
            return sub_cache[f]
        v = alloc_var()
        sub_cache[f] = v
        if isinstance(f, And):
            a, b = encode(f.left), encode(f.right)
            clauses.append((-v, a))
            clauses.append((-v, b))
            clauses.append((-a, -b, v))
        elif isinstance(f, Or):
            a, b = encode(f.left), encode(f.right)
            clauses.append((-a, v))
            clauses.append((-b, v))
            clauses.append((-v, a, b))
        elif isinstance(f, Implies):
            a, b = encode(f.antecedent), encode(f.consequent)
            clauses.append((a, v))
            clauses.append((-b, v))
            clauses.append((-v, -a, b))
        else:
            raise UnsupportedBridgeFragmentError(f"Unsupported node `{type(f).__name__}` in DIMACS CNF")
        return v

    for fm in all_fms:
        top_lit = encode(fm)
        clauses.append((top_lit,))

    total_vars = next_var[0] - 1
    out_lines = [
        "c Generated by Logos Formal Kernel v1.0.0 (Tseitin Equisatisfiable DIMACS CNF)",
        f"p cnf {total_vars} {len(clauses)}",
    ]
    for cl in clauses:
        out_lines.append(" ".join(str(lit) for lit in cl) + " 0")
    dimacs_str = "\n".join(out_lines) + "\n"
    return DimacsEncoding(
        dimacs_text=dimacs_str,
        num_vars=total_vars,
        num_clauses=len(clauses),
        var_to_atom=var_to_atom,
        atom_to_var=atom_to_var,
        sha256=hashlib.sha256(dimacs_str.encode("utf-8")).hexdigest(),
    )


def _alloc_ascii_const_pred_maps(
    alloc: _UniqueSymbolAllocator,
    consts: Dict[Tuple[str, str, str], Const],
    preds: Dict[Tuple[str, bool, str], Tuple[str, ...]],
    *,
    pred_prefix: str,
    upper_pred: bool,
) -> Tuple[Dict[Tuple[str, str, str], str], Dict[Tuple[str, bool, str], str]]:
    const_map = {
        ck: alloc.alloc_ascii("c", f"{consts[ck].sort}_{consts[ck].name}_{consts[ck].concept_scope}")
        for ck in sorted(consts.keys())
    }
    pred_map = {
        pk: alloc.alloc_ascii(pred_prefix, f"{pk[0]}_ev_{pk[2]}" if pk[1] else pk[0], upper_first=upper_pred)
        for pk in sorted(preds.keys())
    }
    return const_map, pred_map


def to_tptp_tff(
    premises: Sequence[Formula],
    conclusion: Optional[Formula] = None,
) -> str:
    """Exports multi-sorted FOL premises & conjecture into standard TPTP TFF (`tff`) syntax."""
    all_fms = [*premises, *([conclusion] if conclusion is not None else [])]
    _ensure_classical_fol_fragment(all_fms, allow_quantifiers=True)
    sorts, consts, preds, _ = _collect_fol_vocabulary(all_fms)

    alloc = _UniqueSymbolAllocator()
    lines = ["% Generated by Logos Formal Kernel v1.0.0 (TPTP TFF Bridge)"]
    sort_map = {s: alloc.alloc_ascii("s", s) for s in sorted(sorts)}
    for s in sorted(sorts):
        ss = sort_map[s]
        lines.append(f"tff({alloc.alloc_ascii('decl_sort', s)}, type, {ss}: $tType).")
        lines.append(f"tff({alloc.alloc_ascii('decl_inh', s)}, type, {alloc.alloc_ascii('inh', s)}: {ss}).")

    const_map, pred_map = _alloc_ascii_const_pred_maps(alloc, consts, preds, pred_prefix="p", upper_pred=False)
    for ckey, csym in const_map.items():
        lines.append(f"tff({alloc.alloc_ascii('decl_c', csym)}, type, {csym}: {sort_map[consts[ckey].sort]}).")
    for pkey, psym in pred_map.items():
        asorts = preds[pkey]
        dname = alloc.alloc_ascii("decl_p", psym)
        sig_s = "$o" if not asorts else (f"{sort_map[asorts[0]]} > $o" if len(asorts) == 1 else f"({' * '.join(sort_map[s] for s in asorts)}) > $o")
        lines.append(f"tff({dname}, type, {psym}: {sig_s}).")

    def r_fm(f: Formula, venv: Dict[str, str]) -> str:
        if isinstance(f, Atom):
            ps = pred_map[(f.predicate, f.event_id is not None, f.event_id or "")]
            if not f.args:
                return ps
            return f"{ps}({', '.join(_lookup_term_sym(a, const_map, venv) for a in f.args)})"
        if isinstance(f, Not):
            return f"(~ {r_fm(f.sub, venv)})"
        if isinstance(f, And):
            return f"({r_fm(f.left, venv)} & {r_fm(f.right, venv)})"
        if isinstance(f, Or):
            return f"({r_fm(f.left, venv)} | {r_fm(f.right, venv)})"
        if isinstance(f, Implies):
            return f"({r_fm(f.antecedent, venv)} => {r_fm(f.consequent, venv)})"
        if isinstance(f, (ForAll, Exists)):
            bv = alloc.alloc_ascii("V", f.var, upper_first=True)
            nenv = dict(venv)
            nenv[f.var] = bv
            op = "!" if isinstance(f, ForAll) else "?"
            return f"({op} [{bv}: {sort_map[f.sort]}] : {r_fm(f.body, nenv)})"
        raise UnsupportedBridgeFragmentError(f"Unsupported node `{type(f).__name__}`")

    for idx, p in enumerate(premises):
        lines.append(f"tff({alloc.alloc_ascii('premise', str(idx))}, axiom, {r_fm(p, {})}).")
    if conclusion is not None:
        lines.append(f"tff({alloc.alloc_ascii('target_conjecture', '0')}, conjecture, {r_fm(conclusion, {})}).")
    return "\n".join(lines) + "\n"


def _validate_user_lean_ident(raw: str, field_name: str) -> str:
    if (
        not isinstance(raw, str)
        or _USER_LEAN_IDENT_RE.fullmatch(raw) is None
        or raw in _LEAN_RESERVED
        or raw.endswith("_by")
    ):
        raise ValueError(
            f"Invalid Lean 4 `{field_name}` identifier {raw!r}; must match `\\A[A-Za-z][A-Za-z0-9_]*\\Z` and not be reserved"
        )
    return raw


def to_lean4_challenge(
    premises: Sequence[Formula],
    conclusion: Formula,
    *,
    namespace: str = "LogosChallenge",
    theorem_name: str = "target_goal",
) -> str:
    """Exports multi-sorted FOL premises & conclusion as an explicit-hypothesis Lean 4 challenge module.

    Every emitted identifier belongs to a pairwise-disjoint prefix family (`Ns_`, `thm_`, `Sort_`,
    `instNonempty_`, `c_`, `P_`, `h_`, `x_`) under `LogosExport`, structurally eliminating all
    collisions with Lean 4 lexer keywords and Prelude declarations without relying on keyword blacklists.
    """
    ns = _validate_user_lean_ident(namespace, "namespace")
    thm_id = _validate_user_lean_ident(theorem_name, "theorem_name")
    if ns == thm_id:
        raise ValueError("`namespace` and `theorem_name` must be distinct Lean 4 identifiers")

    all_fms = [*premises, conclusion]
    _ensure_classical_fol_fragment(all_fms, allow_quantifiers=True)
    sorts, consts, preds, _ = _collect_fol_vocabulary(all_fms)

    alloc = _UniqueSymbolAllocator(_LEAN_RESERVED)
    ns_sym = alloc.alloc_ascii("Ns", ns, upper_first=True)
    thm_sym = alloc.alloc_ascii("thm", thm_id)
    hyp_names = [alloc.alloc_ascii("h", str(i)) for i in range(len(premises))]

    lines = [
        "-- Generated by Logos Formal Kernel v1.0.0 (Lean 4 Challenge Skeleton)",
        f"namespace LogosExport.{ns_sym}",
        "",
    ]

    sort_map: Dict[str, str] = {}
    for s in sorted(sorts):
        ls = alloc.alloc_ascii("Sort", s, upper_first=True)
        sort_map[s] = ls
        inst = alloc.alloc_ascii("instNonempty", s)
        lines.extend((f"axiom {ls} : Type", f"axiom {inst} : Nonempty {ls}", f"attribute [instance] {inst}"))

    const_map, pred_map = _alloc_ascii_const_pred_maps(alloc, consts, preds, pred_prefix="P", upper_pred=True)
    for ckey, csym in const_map.items():
        lines.append(f"axiom {csym} : {sort_map[consts[ckey].sort]}")
    for pkey, psym in pred_map.items():
        lines.append(f"axiom {psym} : {' -> '.join([*(sort_map[s] for s in preds[pkey]), 'Prop'])}")

    def r_fm(f: Formula, venv: Dict[str, str]) -> str:
        if isinstance(f, Atom):
            ps = pred_map[(f.predicate, f.event_id is not None, f.event_id or "")]
            return ps if not f.args else f"({ps} {' '.join(_lookup_term_sym(a, const_map, venv) for a in f.args)})"
        if isinstance(f, Not):
            return f"(¬ {r_fm(f.sub, venv)})"
        if isinstance(f, And):
            return f"({r_fm(f.left, venv)} ∧ {r_fm(f.right, venv)})"
        if isinstance(f, Or):
            return f"({r_fm(f.left, venv)} ∨ {r_fm(f.right, venv)})"
        if isinstance(f, Implies):
            return f"({r_fm(f.antecedent, venv)} -> {r_fm(f.consequent, venv)})"
        if isinstance(f, (ForAll, Exists)):
            bv = alloc.alloc_ascii("x", f.var)
            q_sym = "∀" if isinstance(f, ForAll) else "∃"
            return f"({q_sym} ({bv} : {sort_map[f.sort]}), {r_fm(f.body, {**venv, f.var: bv})})"
        raise UnsupportedBridgeFragmentError(f"Unsupported node `{type(f).__name__}`")

    lines.extend(("", f"theorem {thm_sym}"))
    for h_name, p in zip(hyp_names, premises):
        lines.append(f"    ({h_name} : {r_fm(p, {})})")
    lines.extend((f"    : {r_fm(conclusion, {})} := by", "  sorry", "", f"end LogosExport.{ns_sym}"))
    return "\n".join(lines) + "\n"


def _extract_safe_version(raw: str) -> Optional[str]:
    m = _SAFE_VERSION_TOKEN_RE.search(raw or "")
    return m.group(0)[:48] if m else None


def _cli_version_probe(cmd: List[str]) -> Optional[str]:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=3, check=False)
        if r.returncode == 0 and r.stdout.strip():
            return _extract_safe_version(r.stdout.strip().splitlines()[0]) or "detected"
    except (OSError, subprocess.SubprocessError):
        pass
    return None


def preload_inprocess_z3() -> bool:
    """Silently preloads optional `z3` before stdio framing begins so request handlers never cold-import native libs."""
    if "z3" in sys.modules and getattr(sys.modules["z3"], "Solver", None) is not None:
        return True
    import contextlib
    import io

    sink = io.StringIO()
    try:
        with contextlib.redirect_stdout(sink), contextlib.redirect_stderr(sink):
            import z3  # type: ignore[import-not-found]
            _ = z3.get_version_string()
        return True
    except Exception:
        sys.modules.pop("z3", None)
        return False


def probe_external_solvers(*, allow_subprocess: bool = True) -> Dict[str, Dict[str, object]]:
    """Degradation-tolerant probe of external verifiers (restricted mode inspects preloaded `sys.modules['z3']` only)."""
    has_z3_py, z3_py_ver = False, None
    try:
        z3_mod = sys.modules.get("z3")
        if z3_mod is None and allow_subprocess and preload_inprocess_z3():
            z3_mod = sys.modules.get("z3")
        if z3_mod is not None and getattr(z3_mod, "get_version_string", None) is not None:
            has_z3_py = True
            z3_py_ver = _extract_safe_version(str(z3_mod.get_version_string())) or "installed"
    except Exception:
        has_z3_py = False

    out: Dict[str, Dict[str, object]] = {"z3_python": {"available": has_z3_py, "version": z3_py_ver}}
    for key, exe_name in (
        ("z3_cli", "z3"), ("cvc5_cli", "cvc5"), ("kissat_cli", "kissat"), ("cadical_cli", "cadical"),
        ("vampire_cli", "vampire"), ("eprover_cli", "eprover"), ("lean4_cli", "lean"), ("lake_cli", "lake"),
    ):
        if not allow_subprocess:
            out[key] = {"available": False, "version": None, "probed": False}
        else:
            found = shutil.which(exe_name) is not None
            out[key] = {"available": found, "version": _cli_version_probe([exe_name, "--version"]) if found else None, "probed": True}
    return out


_ALLOWED_TOPLEVEL_SINGLE_QUERY_SMT_CMDS = frozenset({
    "set-logic", "set-option", "set-info", "declare-sort", "define-sort",
    "declare-const", "declare-fun", "define-fun", "define-fun-rec",
    "define-funs-rec", "declare-datatype", "declare-datatypes",
    "assert", "check-sat", "exit",
})


_SMT2_WHITESPACE = (" ", "\t", "\n", "\r")


def _is_valid_single_query_smt2(smt2_script: str) -> bool:
    """Lexes top-level SMT-LIB v2.6 commands and enforces a single bare `(check-sat)` plus optional bare `(exit)`."""
    if "\r" in smt2_script.replace("\r\n", ""):
        return False
    if any((ord(c) < 32 and c not in "\t\n\r") or ord(c) == 127 for c in smt2_script):
        return False
    top_forms: List[List[str]] = []
    depth, i, n = 0, 0, len(smt2_script)
    while i < n:
        ch = smt2_script[i]
        if ch == ";":
            nl = smt2_script.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif ch in _SMT2_WHITESPACE:
            i += 1
        elif ch == "(":
            if depth == 0:
                top_forms.append([])
            elif depth == 1:
                top_forms[-1].append("(...)")
            depth += 1
            i += 1
        elif ch == ")":
            if depth == 0 or (depth == 1 and not top_forms[-1]):
                return False
            depth -= 1
            i += 1
        elif depth == 0:
            return False
        elif ch == '"':
            i += 1
            closed = False
            while i < n:
                if smt2_script[i] == '"':
                    if i + 1 < n and smt2_script[i + 1] == '"':
                        i += 2
                        continue
                    i += 1
                    closed = True
                    break
                i += 1
            if not closed or (depth == 1 and not top_forms[-1]):
                return False
            if depth == 1:
                top_forms[-1].append('""')
        elif ch == "|":
            end_bar = smt2_script.find("|", i + 1)
            if end_bar == -1 or "\\" in smt2_script[i + 1 : end_bar]:
                return False
            if depth == 1:
                top_forms[-1].append(smt2_script[i : end_bar + 1])
            i = end_bar + 1
        else:
            j = i
            while j < n and (smt2_script[j] not in _SMT2_WHITESPACE) and smt2_script[j] not in '();"|':
                if ord(smt2_script[j]) > 126:
                    return False
                j += 1
            if depth == 1:
                top_forms[-1].append(smt2_script[i:j])
            i = j

    if depth != 0:
        return False
    top_cmds: List[str] = []
    for form in top_forms:
        head = form[0]
        if head not in _ALLOWED_TOPLEVEL_SINGLE_QUERY_SMT_CMDS:
            return False
        if head in ("check-sat", "exit") and len(form) != 1:
            return False
        top_cmds.append(head)
    if top_cmds.count("check-sat") != 1:
        return False
    cs_idx = top_cmds.index("check-sat")
    return ("exit" not in top_cmds[:cs_idx]) and (top_cmds[cs_idx + 1 :] in ([], ["exit"]))


def solve_smtlib2_text(
    smt2_script: str,
    *,
    backend: str = "auto",
    timeout_ms: int = 5000,
    allow_subprocess: bool = True,
) -> ExternalSMTReceipt:
    """Executes a single-query SMT-LIB v2.6 script with sanitized public error codes."""
    if backend not in ("auto", "z3-python", "z3-cli", "cvc5-cli"):
        raise ValueError(f"Unsupported SMT backend `{backend}`")
    if not allow_subprocess and backend in ("z3-cli", "cvc5-cli"):
        raise ValueError(f"Subprocess CLI backend `{backend}` is disabled in in-memory mode")
    if isinstance(timeout_ms, bool) or not isinstance(timeout_ms, int) or timeout_ms <= 0:
        raise ValueError("`timeout_ms` must be a positive integer")

    smt_bytes = smt2_script.encode("utf-8")
    smt_sha = hashlib.sha256(smt_bytes).hexdigest()
    if not _is_valid_single_query_smt2(smt2_script):
        return ExternalSMTReceipt(backend, "error", smt_sha, 0.0, detail="unsupported_smt2_command")

    # 1. Try Z3 Python in-process API (restricted mode uses already-preloaded `sys.modules['z3']` only;
    #    `Solver.from_string` preserves `:named` unsat-core tracking on validated single-query scripts)
    if backend in ("auto", "z3-python"):
        z3_mod = sys.modules.get("z3")
        if z3_mod is None and allow_subprocess and preload_inprocess_z3():
            z3_mod = sys.modules.get("z3")
        if z3_mod is not None and getattr(z3_mod, "Solver", None) is not None:
            try:
                t0 = time.perf_counter()
                ctx = z3_mod.Context()
                solver = z3_mod.Solver(ctx=ctx)
                solver.set("timeout", int(timeout_ms))
                solver.from_string(smt2_script)
                res = solver.check()
                dt_ms = round((time.perf_counter() - t0) * 1000.0, 3)
                if res == z3_mod.unsat:
                    core_syms = tuple(str(c) for c in solver.unsat_core())
                    return ExternalSMTReceipt("z3-python", "unsat", smt_sha, dt_ms, unsat_core=core_syms)
                if res == z3_mod.sat:
                    return ExternalSMTReceipt("z3-python", "sat", smt_sha, dt_ms)
                return ExternalSMTReceipt("z3-python", "unknown", smt_sha, dt_ms, detail="solver_unknown")
            except Exception:
                if backend == "z3-python":
                    return ExternalSMTReceipt("z3-python", "error", smt_sha, 0.0, detail="solver_execution_error")

    if not allow_subprocess:
        return ExternalSMTReceipt(backend, "unavailable", smt_sha, 0.0, detail="solver_unavailable")

    for cli_backend, exe_name, cmd_args in (
        ("z3-cli", "z3", ["z3", "-in", f"-t:{timeout_ms}"]),
        ("cvc5-cli", "cvc5", ["cvc5", "--lang", "smt2", f"--tlimit={timeout_ms}"]),
    ):
        if backend not in ("auto", cli_backend) or shutil.which(exe_name) is None:
            continue
        t0 = time.perf_counter()
        try:
            r = subprocess.run(
                cmd_args,
                input=smt_bytes,
                capture_output=True,
                timeout=max(2.0, timeout_ms / 1000.0 + 2.0),
                check=False,
            )
            dt_ms = round((time.perf_counter() - t0) * 1000.0, 3)
            out_txt = r.stdout.decode("utf-8", errors="replace")
            status_lines = [
                ln.strip().lower()
                for ln in out_txt.splitlines()
                if ln.strip() and ln.strip().lower() != "success"
            ]
            if r.returncode == 0 and len(status_lines) == 1 and status_lines[0] in ("unsat", "sat", "unknown"):
                tok = status_lines[0]
                det = "solver_unknown" if tok == "unknown" else ""
                return ExternalSMTReceipt(cli_backend, tok, smt_sha, dt_ms, detail=det)
            return ExternalSMTReceipt(cli_backend, "error", smt_sha, dt_ms, detail="solver_execution_error")
        except subprocess.TimeoutExpired:
            return ExternalSMTReceipt(cli_backend, "unknown", smt_sha, round((time.perf_counter() - t0) * 1000.0, 3), detail="solver_timeout")
        except Exception:
            if backend == cli_backend:
                return ExternalSMTReceipt(cli_backend, "error", smt_sha, 0.0, detail="solver_execution_error")

    return ExternalSMTReceipt(backend, "unavailable", smt_sha, 0.0, detail="solver_unavailable")


def evaluate_entailment_with_smt(
    premises: Sequence[Formula],
    conclusion: Formula,
    *,
    temporal_constraints: Sequence[TemporalConstraint] = (),
    backend: str = "auto",
    timeout_ms: int = 5000,
    allow_logos_premise_witness: bool = False,
    allow_subprocess: bool = True,
) -> Tuple[QueryVerdict, ExternalSMTReceipt, Optional[ExternalSMTReceipt], Optional[ExternalSMTReceipt], Optional[EvaluationReceipt]]:
    """Evaluates non-vacuous three-valued entailment via external SMT.

    When `allow_logos_premise_witness=False` (default, used by differential `cross_check_entailment_with_smt`),
    every verdict relies exclusively on the external SMT solver. When `True` (used by `check_entailment_hybrid`),
    an external `unknown` on infinite-only premise SAT may consult Logos's `(Q, <)` consistency witness
    and returns that witness receipt explicitly so provenance is never conflated with pure external SMT.
    """
    _validate_temporal_constraints(temporal_constraints)
    _ensure_classical_fol_fragment([*premises, conclusion], allow_quantifiers=True)

    prem_smt = to_smtlib2(premises, None, temporal_constraints=temporal_constraints)
    prem_rec = solve_smtlib2_text(prem_smt, backend=backend, timeout_ms=timeout_ms, allow_subprocess=allow_subprocess)
    if prem_rec.raw_status == "unsat":
        return QueryVerdict.INCONSISTENT, prem_rec, None, None, None
    if prem_rec.raw_status not in ("sat", "unknown"):
        return QueryVerdict.UNDETERMINED, prem_rec, None, None, None

    premises_verified_sat = prem_rec.raw_status == "sat"
    logos_witness_rec: Optional[EvaluationReceipt] = None
    if (
        not premises_verified_sat
        and allow_logos_premise_witness
        and (not temporal_constraints or is_temporal_satisfiable(temporal_constraints))
        and premises
    ):
        lg_cons = check_consistency(premises, domain_mode="constant", allow_infinite_model=True)
        if lg_cons.verdict.value in ("CONSISTENT", "SATISFIABLE"):
            premises_verified_sat = True
            logos_witness_rec = lg_cons
        elif lg_cons.verdict == QueryVerdict.INCONSISTENT:
            return QueryVerdict.INCONSISTENT, prem_rec, None, None, lg_cons

    if not premises_verified_sat:
        return QueryVerdict.UNDETERMINED, prem_rec, None, None, None

    ent_smt = to_smtlib2(premises, conclusion, temporal_constraints=temporal_constraints)
    ent_rec = solve_smtlib2_text(ent_smt, backend=backend, timeout_ms=timeout_ms, allow_subprocess=allow_subprocess)
    if ent_rec.raw_status == "unsat":
        return QueryVerdict.ENTAILED, prem_rec, ent_rec, None, logos_witness_rec

    ref_smt = to_smtlib2(premises, Not(conclusion), temporal_constraints=temporal_constraints)
    ref_rec = solve_smtlib2_text(ref_smt, backend=backend, timeout_ms=timeout_ms, allow_subprocess=allow_subprocess)
    if ref_rec.raw_status == "unsat":
        return QueryVerdict.REFUTED, prem_rec, ent_rec, ref_rec, logos_witness_rec
    if ent_rec.raw_status == "sat" and ref_rec.raw_status == "sat":
        return QueryVerdict.NOT_ENTAILED, prem_rec, ent_rec, ref_rec, logos_witness_rec
    return QueryVerdict.UNDETERMINED, prem_rec, ent_rec, ref_rec, logos_witness_rec


def check_entailment_hybrid(
    premises: Sequence[Formula],
    conclusion: Formula,
    *,
    temporal_constraints: Sequence[TemporalConstraint] = (),
    backend: str = "auto",
    timeout_ms: int = 5000,
    allow_infinite_model: bool = True,
    allow_subprocess: bool = True,
) -> HybridEntailmentReport:
    """Runs Logos L0 + temporal invariants first; escalates bounded `UNDETERMINED` queries to external SMT."""
    _validate_temporal_constraints(temporal_constraints)
    logos_rec = check_entailment(premises, conclusion, domain_mode="constant", allow_infinite_model=allow_infinite_model)
    if logos_rec.parse_status == ParseStatus.INVALID_INPUT:
        return HybridEntailmentReport(logos_rec.verdict, "invalid_input", logos_rec, notes=logos_rec.notes)

    if temporal_constraints and not is_temporal_satisfiable(temporal_constraints):
        return HybridEntailmentReport(
            QueryVerdict.INCONSISTENT,
            "logos_invariants",
            logos_rec,
            notes=(*logos_rec.notes, "Temporal constraints are unsatisfiable (strict cycle detected)"),
        )

    if logos_rec.verdict != QueryVerdict.UNDETERMINED:
        return HybridEntailmentReport(logos_rec.verdict, "logos_l0", logos_rec, notes=logos_rec.notes)

    try:
        ext_v, prem_r, ent_r, ref_r, lg_wit = evaluate_entailment_with_smt(
            premises,
            conclusion,
            temporal_constraints=temporal_constraints,
            backend=backend,
            timeout_ms=timeout_ms,
            allow_logos_premise_witness=True,
            allow_subprocess=allow_subprocess,
        )
    except UnsupportedBridgeFragmentError as exc:
        return HybridEntailmentReport(QueryVerdict.UNDETERMINED, "unresolved", logos_rec, notes=(*logos_rec.notes, str(exc)))

    resolved = ext_v != QueryVerdict.UNDETERMINED
    src_tag = (
        (f"hybrid:logos_witness+{prem_r.backend}" if lg_wit is not None else f"external_smt:{prem_r.backend}")
        if resolved
        else "unresolved"
    )
    notes = (*logos_rec.notes, f"Resolved via `{src_tag}` -> {ext_v.value}") if resolved else logos_rec.notes
    return HybridEntailmentReport(ext_v, src_tag, logos_rec, prem_r, ent_r, ref_r, lg_wit, notes)


def cross_check_entailment_with_smt(
    premises: Sequence[Formula],
    conclusion: Formula,
    *,
    backend: str = "auto",
    timeout_ms: int = 5000,
    allow_infinite_model: bool = True,
    allow_subprocess: bool = True,
) -> CrossCheckReport:
    """Runs Logos L0 and an external SMT solver strictly independently and checks differential soundness."""
    _ensure_classical_fol_fragment([*premises, conclusion], allow_quantifiers=True)
    in_sha = canonical_formula_seq_sha256([*premises, conclusion])
    t0 = time.perf_counter()
    logos_rec = check_entailment(
        premises,
        conclusion,
        domain_mode="constant",
        allow_infinite_model=allow_infinite_model,
    )
    logos_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    t1 = time.perf_counter()
    ext_v, prem_r, _, _, _ = evaluate_entailment_with_smt(
        premises,
        conclusion,
        backend=backend,
        timeout_ms=timeout_ms,
        allow_logos_premise_witness=False,
        allow_subprocess=allow_subprocess,
    )
    ext_ms = round((time.perf_counter() - t1) * 1000.0, 3)

    if ext_v == QueryVerdict.UNDETERMINED:
        return CrossCheckReport("EXTERNAL_UNAVAILABLE_OR_UNKNOWN", logos_rec.verdict, ext_v, prem_r.backend, logos_ms, ext_ms, in_sha, prem_r.detail)
    if logos_rec.verdict == QueryVerdict.UNDETERMINED:
        det = f"Logos returned bounded UNDETERMINED; `{prem_r.backend}` resolved {ext_v.value}"
        return CrossCheckReport("EXTERNAL_REFINED_UNDETERMINED", logos_rec.verdict, ext_v, prem_r.backend, logos_ms, ext_ms, in_sha, det)
    if logos_rec.verdict == ext_v:
        return CrossCheckReport("AGREEMENT", logos_rec.verdict, ext_v, prem_r.backend, logos_ms, ext_ms, in_sha)
    det = f"CRITICAL: Logos={logos_rec.verdict.value} vs {prem_r.backend}={ext_v.value}"
    return CrossCheckReport("SOUNDNESS_MISMATCH", logos_rec.verdict, ext_v, prem_r.backend, logos_ms, ext_ms, in_sha, det)
