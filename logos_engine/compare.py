# -*- coding: utf-8 -*-
"""DP8 Dual-Formalization Symmetric-Difference Comparator (`compare.py`), inspired by avionics Command-Monitor dual-channel checking and the public Lexifina (2026) legal formalization benchmark.

Row 8 of the MIT Axiomatic Design Lower-Triangular Matrix:
- Internal imports: ONLY `l0_calculus` (Row 1) and `json_ast` (Row 2).
- Implements Avionics Command-Monitor / Fail-Passive comparison of two independent candidate
  formalizations `(Φ_A, Φ_B)` under a shared background `Γ`:
    1. Checks signature consistency across `Γ ∪ Φ_A ∪ Φ_B` (`REJECTED_SIGNATURE_MISMATCH`).
    2. Optional vocabulary alignment guard (`ABSTAIN_VOCABULARY_DRIFT`).
    3. Pre-checks background `Γ` satisfiability (`BACKGROUND_INCONSISTENT` / `ABSTAIN_UNDETERMINED_BACKGROUND`)
       so an inconsistent background never vacuously rubber-stamps two broken translations.
    4. Evaluates both symmetric-difference directions `Γ ∪ Φ_A |= ∧ Φ_B` and `Γ ∪ Φ_B |= ∧ Φ_A`:
       - Every refutation witness is replay-verified via `verify_countermodel_well_formed(..., formulas=...)`
         and `eval_in_model(..., strict_vocabulary=True)` before being emitted as a `DifferenceScenario`.
       - Unknown/horizon outcomes (`UNDETERMINED`) NEVER get promoted to equivalence (`ABSTAIN_UNDETERMINED_EQUIVALENCE`).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from .json_ast import (
    ASTValidationError,
    MAX_AST_DEPTH,
    MAX_AST_IDENT_CHARS,
    MAX_TOTAL_AST_NODES,
    _RESERVED_EIG_PREFIXES,
    conjoin_formulas,
    countermodel_to_dict,
    validate_signature_consistency,
)
from .l0_calculus import (
    And,
    Atom,
    CondObl,
    Const,
    Countermodel,
    Exists,
    ForAll,
    Formula,
    Implies,
    Knows,
    ModalOp,
    Not,
    Or,
    QueryVerdict,
    Says,
    Var,
    _validate_closed_well_sorted_formulas,
    check_consistency,
    check_entailment,
    eval_in_model,
    verify_countermodel_well_formed,
)


@dataclass(frozen=True)
class ExternalSignatureSpec:
    """Frozen external vocabulary contract `Σ` for blind multi-model comparison benchmarks."""
    sorts: FrozenSet[str] = frozenset({"Entity"})
    predicates: Mapping[str, Tuple[str, ...]] = field(default_factory=dict)
    constants: Optional[Mapping[str, str]] = None
    allowed_operators: FrozenSet[str] = frozenset(
        {"atom", "not", "and", "or", "implies", "forall", "exists", "modal", "says", "knows", "cond_obl"}
    )
    allow_events: bool = True
    allow_non_default_scope: bool = True
    signature_id: str = ""

    def __post_init__(self) -> None:
        object.__setattr__(self, "sorts", frozenset(self.sorts))
        object.__setattr__(
            self,
            "predicates",
            MappingProxyType({str(k): tuple(str(s) for s in v) for k, v in dict(self.predicates).items()}),
        )
        if self.constants is not None:
            object.__setattr__(
                self,
                "constants",
                MappingProxyType({str(k): str(v) for k, v in dict(self.constants).items()}),
            )
        object.__setattr__(self, "allowed_operators", frozenset(self.allowed_operators))


def validate_against_external_signature(
    formulas: Iterable[Formula],
    spec: ExternalSignatureSpec,
) -> None:
    """Rejects open/ill-typed formulas, undeclared predicates, arity/sort mismatches, or forbidden operators."""
    if not isinstance(spec, ExternalSignatureSpec):
        raise ASTValidationError("`spec` must be an `ExternalSignatureSpec` instance")
    fm_list = list(formulas)
    _validate_closed_well_typed_formulas(fm_list)
    validate_signature_consistency(fm_list)

    def check_op(op_name: str) -> None:
        if op_name not in spec.allowed_operators:
            raise ASTValidationError(f"Operator `{op_name}` is not permitted by external signature `{spec.signature_id}`")

    def walk(f: Formula) -> None:
        if isinstance(f, Atom):
            check_op("atom")
            if not spec.allow_events and f.event_id is not None:
                raise ASTValidationError(f"Atom `{f.predicate}` carries `event_id={f.event_id!r}`, forbidden by external signature")
            if f.predicate not in spec.predicates:
                raise ASTValidationError(f"Undeclared predicate `{f.predicate}` outside external signature")
            exp_sorts = tuple(spec.predicates[f.predicate])
            got_sorts = tuple(a.sort for a in f.args)
            if got_sorts != exp_sorts:
                raise ASTValidationError(
                    f"Predicate `{f.predicate}` argument sorts {got_sorts} mismatch external signature {exp_sorts}"
                )
            for arg in f.args:
                if arg.sort not in spec.sorts:
                    raise ASTValidationError(f"Term sort `{arg.sort}` is not in external signature sorts {sorted(spec.sorts)}")
                if isinstance(arg, Const):
                    if not spec.allow_non_default_scope and arg.concept_scope != "default":
                        raise ASTValidationError(f"Constant `{arg.name}` uses non-default `concept_scope={arg.concept_scope!r}`")
                    if spec.constants is not None:
                        if arg.name not in spec.constants:
                            raise ASTValidationError(f"Undeclared constant `{arg.name}` outside external signature")
                        if spec.constants[arg.name] != arg.sort:
                            raise ASTValidationError(
                                f"Constant `{arg.name}` sort `{arg.sort}` mismatches external signature `{spec.constants[arg.name]}`"
                            )
        elif isinstance(f, Not):
            check_op("not")
            walk(f.sub)
        elif isinstance(f, And):
            check_op("and")
            walk(f.left)
            walk(f.right)
        elif isinstance(f, Or):
            check_op("or")
            walk(f.left)
            walk(f.right)
        elif isinstance(f, Implies):
            check_op("implies")
            walk(f.antecedent)
            walk(f.consequent)
        elif isinstance(f, ForAll):
            check_op("forall")
            if f.sort not in spec.sorts:
                raise ASTValidationError(f"Quantified sort `{f.sort}` is not in external signature sorts {sorted(spec.sorts)}")
            walk(f.body)
        elif isinstance(f, Exists):
            check_op("exists")
            if f.sort not in spec.sorts:
                raise ASTValidationError(f"Quantified sort `{f.sort}` is not in external signature sorts {sorted(spec.sorts)}")
            walk(f.body)
        elif isinstance(f, ModalOp):
            check_op("modal")
            walk(f.body)
        elif isinstance(f, Says):
            check_op("says")
            if not spec.allow_events and f.event_id is not None:
                raise ASTValidationError("`Says.event_id` is forbidden by external signature")
            walk(f.body)
        elif isinstance(f, Knows):
            check_op("knows")
            walk(f.body)
        elif isinstance(f, CondObl):
            check_op("cond_obl")
            walk(f.consequent)
            walk(f.condition)
        else:
            raise ASTValidationError(f"Unsupported formula node type `{type(f).__name__}`")

    for fm in fm_list:
        walk(fm)


def _validate_closed_well_typed_formulas(formulas: Sequence[Formula]) -> None:
    """Validates raw Python `Formula` trees directly (closedness, sort binding, budgets, reserved prefixes)."""
    if not isinstance(formulas, Sequence) or isinstance(formulas, (str, bytes)):
        raise ASTValidationError("Expected a sequence of `Formula` objects")
    ok, err = _validate_closed_well_sorted_formulas(
        formulas,
        check_cross_signature=False,
        reject_reserved_prefixes=_RESERVED_EIG_PREFIXES,
        max_depth=MAX_AST_DEPTH,
        max_nodes=MAX_TOTAL_AST_NODES,
        max_ident_chars=MAX_AST_IDENT_CHARS,
    )
    if not ok:
        raise ASTValidationError(err)


def _collect_predicates(formulas: Iterable[Formula]) -> Set[str]:
    preds: Set[str] = set()

    def walk(f: Formula) -> None:
        if isinstance(f, Atom):
            preds.add(f.predicate)
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or)):
            walk(f.left)
            walk(f.right)
        elif isinstance(f, Implies):
            walk(f.antecedent)
            walk(f.consequent)
        elif isinstance(f, (ForAll, Exists, ModalOp, Says, Knows)):
            walk(f.body)
        elif isinstance(f, CondObl):
            walk(f.consequent)
            walk(f.condition)

    for fm in formulas:
        walk(fm)
    return preds


@dataclass(frozen=True)
class DifferenceScenario:
    direction: str  # "A_TRUE_B_FALSE" or "B_TRUE_A_FALSE"
    countermodel: Countermodel
    serialized_model: Dict[str, Any]


@dataclass(frozen=True)
class FormalizationComparisonReport:
    verdict: str
    a_entails_b: str
    b_entails_a: str
    unshared_predicates: Tuple[str, ...]
    difference_scenarios: Tuple[DifferenceScenario, ...]
    note: str
    candidate_a_self_status: str = "UNDETERMINED"
    candidate_b_self_status: str = "UNDETERMINED"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "verdict": self.verdict,
            "a_entails_b": self.a_entails_b,
            "b_entails_a": self.b_entails_a,
            "unshared_predicates": list(self.unshared_predicates),
            "difference_scenarios": [
                {"direction": s.direction, "serialized_model": s.serialized_model}
                for s in self.difference_scenarios
            ],
            "note": self.note,
        }


def compare_formalizations(
    candidate_a: Sequence[Formula],
    candidate_b: Sequence[Formula],
    *,
    shared_background: Sequence[Formula] = (),
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    require_shared_vocabulary: bool = False,
    external_signature: Optional[ExternalSignatureSpec] = None,
) -> FormalizationComparisonReport:
    """Compares two candidate L0 formalizations `Φ_A` and `Φ_B` under shared background `Γ`."""
    def _rep(
        verdict: str,
        note: str,
        *,
        ab: str = "UNDETERMINED",
        ba: str = "UNDETERMINED",
        unsh: Tuple[str, ...] = (),
        scens: Tuple[DifferenceScenario, ...] = (),
        sa: str = "UNDETERMINED",
        sb: str = "UNDETERMINED",
    ) -> FormalizationComparisonReport:
        return FormalizationComparisonReport(verdict, ab, ba, unsh, scens, note, sa, sb)

    if not candidate_a or not candidate_b:
        return _rep("REJECTED_EMPTY_CANDIDATE", "Both `candidate_a` and `candidate_b` must be non-empty formula sequences.")

    all_fms = [*shared_background, *candidate_a, *candidate_b]
    try:
        if any(not isinstance(fm, Formula) for fm in all_fms):
            raise ASTValidationError("All candidate and background entries must be `Formula` instances")
        conj_a = conjoin_formulas(candidate_a)
        conj_b = conjoin_formulas(candidate_b)
        _validate_closed_well_typed_formulas([*shared_background, conj_a, conj_b])
    except (ASTValidationError, TypeError, ValueError) as exc:
        return _rep("REJECTED_INVALID_AST", str(exc))

    try:
        validate_signature_consistency(all_fms)
    except ASTValidationError as exc:
        return _rep("REJECTED_SIGNATURE_MISMATCH", str(exc))

    if external_signature is not None:
        try:
            validate_against_external_signature(all_fms, external_signature)
        except ASTValidationError as exc:
            return _rep("REJECTED_EXTERNAL_SIGNATURE_VIOLATION", str(exc))

    preds_a = _collect_predicates(candidate_a)
    preds_b = _collect_predicates(candidate_b)
    preds_bg = _collect_predicates(shared_background)
    unshared = tuple(sorted((preds_a ^ preds_b) - preds_bg))
    if require_shared_vocabulary and unshared:
        return _rep(
            "ABSTAIN_VOCABULARY_DRIFT",
            f"Unaligned predicate vocabulary between Candidate A and Candidate B: {unshared}",
            unsh=unshared,
        )

    if shared_background:
        bg_rec = check_consistency(shared_background, domain_mode=domain_mode, epistemic_system=epistemic_system)
        if bg_rec.verdict == QueryVerdict.INCONSISTENT:
            return _rep(
                "BACKGROUND_INCONSISTENT",
                "Shared background `Γ` is internally UNSAT; comparison halted to prevent vacuous equivalence.",
                ab="INCONSISTENT",
                ba="INCONSISTENT",
                unsh=unshared,
            )
        if bg_rec.verdict == QueryVerdict.UNDETERMINED:
            return _rep(
                "ABSTAIN_UNDETERMINED_BACKGROUND",
                "Shared background `Γ` exceeded bounded search horizon; comparison abstains.",
                unsh=unshared,
            )

    a_self = check_consistency([*shared_background, *candidate_a], domain_mode=domain_mode, epistemic_system=epistemic_system).verdict.value
    b_self = check_consistency([*shared_background, *candidate_b], domain_mode=domain_mode, epistemic_system=epistemic_system).verdict.value
    rec_ab = check_entailment([*shared_background, *candidate_a], conj_b, domain_mode=domain_mode, epistemic_system=epistemic_system)
    rec_ba = check_entailment([*shared_background, *candidate_b], conj_a, domain_mode=domain_mode, epistemic_system=epistemic_system)

    scenarios: List[DifferenceScenario] = []
    for direction, rec, prem_side, neg_goal in (
        ("A_TRUE_B_FALSE", rec_ab, candidate_a, conj_b),
        ("B_TRUE_A_FALSE", rec_ba, candidate_b, conj_a),
    ):
        if rec.verdict in (QueryVerdict.NOT_ENTAILED, QueryVerdict.REFUTED) and rec.countermodel is not None:
            cm = rec.countermodel
            lane_fms = [*shared_background, *prem_side, neg_goal]
            ok_wf, _ = verify_countermodel_well_formed(
                cm, epistemic_system=epistemic_system, formulas=lane_fms, expected_domain_mode=domain_mode
            )
            try:
                replay_ok = (
                    ok_wf
                    and all(eval_in_model(cm, cm.root_world, g, strict_vocabulary=True) for g in [*shared_background, *prem_side])
                    and not eval_in_model(cm, cm.root_world, neg_goal, strict_vocabulary=True)
                )
            except Exception:
                replay_ok = False
            if replay_ok:
                scenarios.append(DifferenceScenario(direction=direction, countermodel=cm, serialized_model=countermodel_to_dict(cm)))

    ab_v, ba_v = rec_ab.verdict.value, rec_ba.verdict.value
    if scenarios:
        return _rep(
            "DIVERGENT_WITH_COUNTERMODEL",
            "Replay-verified Kripke countermodel(s) witness semantic divergence between Candidate A and Candidate B.",
            ab=ab_v, ba=ba_v, unsh=unshared, scens=tuple(scenarios), sa=a_self, sb=b_self,
        )
    if rec_ab.verdict == QueryVerdict.INCONSISTENT or rec_ba.verdict == QueryVerdict.INCONSISTENT:
        return _rep(
            "CANDIDATE_INCONSISTENT_WITH_BACKGROUND",
            "At least one candidate formalization is UNSAT under shared background `Γ`.",
            ab=ab_v, ba=ba_v, unsh=unshared, sa=a_self, sb=b_self,
        )
    if rec_ab.verdict == QueryVerdict.ENTAILED and rec_ba.verdict == QueryVerdict.ENTAILED:
        return _rep(
            "SEMANTICALLY_EQUIVALENT_UNDER_GAMMA",
            "Both directions entailed under `Γ` (subject to span/evidence grounding checks for shared omissions).",
            ab=ab_v, ba=ba_v, unsh=unshared, sa=a_self, sb=b_self,
        )
    return _rep(
        "ABSTAIN_UNDETERMINED_EQUIVALENCE",
        "Bounded search could not prove equivalence or construct a finite countermodel; fail-passive abstention.",
        ab=ab_v, ba=ba_v, unsh=unshared, sa=a_self, sb=b_self,
    )
