# -*- coding: utf-8 -*-
"""L0 Core Calculus: Recursive Formula AST, Kripke/FOL Tableau & Finite Countermodel Finder.

Solves all representation & proof-checking defects identified in v0.1 blind review:
1. Full operator nesting: `Not`, `And`, `Or`, `Implies`, `ForAll`, `Exists`, `ModalOp`, `Says`.
   Conditionals `Implies(A, B)` and attributions `Says(speaker, A)` never leak unasserted
   subformulas into global facts.
2. Sound deductive checking + verified countermodel generation over multi-sorted domains
   and Kripke possible worlds (epistemic reflexive T-frames, deontic serial KD-frames,
   and non-factive speaker report frames).
3. Multi-reading preservation (`AmbiguousClaim`): distinguishes unanimous inconsistency/entailment
   from reading-contingent outcomes (`AMBIGUOUS_CONTINGENT`).
"""
from __future__ import annotations

from dataclasses import dataclass, field, replace
from enum import Enum
from fractions import Fraction
import hashlib
import itertools
import json
import math
from typing import Any, Callable, Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple, Union


# ============================================================================
# 1. Dual Status Contract (Replaces v0.1 single boolean `pass`)
# ============================================================================

class ParseStatus(str, Enum):
    RESOLVED = "RESOLVED"                  # Unique well-typed formula
    AMBIGUOUS = "AMBIGUOUS"                # Multiple preserved candidate readings
    NEEDS_CONTEXT = "NEEDS_CONTEXT"        # Elliptical fragment requiring prior discourse
    UNSUPPORTED = "UNSUPPORTED"            # Outside supported logical/linguistic fragment
    INVALID_INPUT = "INVALID_INPUT"        # Malformed reference, NaN, illegal retraction, etc.


class QueryVerdict(str, Enum):
    ENTAILED = "ENTAILED"                  # Premises validly entail target across all readings
    REFUTED = "REFUTED"                    # Premises validly entail ¬target (target is falsified)
    NOT_ENTAILED = "NOT_ENTAILED"          # Target is neither entailed nor refuted (countermodel found)
    NEEDS_ASSUMPTION = "NEEDS_ASSUMPTION"  # Not entailed; explicit candidate bridge synthesized by L2
    CONSISTENT = "CONSISTENT"              # Premise set has at least one verified model
    INCONSISTENT = "INCONSISTENT"          # Premise set has no model (contradiction across all readings)
    AMBIGUOUS_CONTINGENT = "AMBIGUOUS_CONTINGENT"  # Outcome flips depending on preserved reading choice
    UNDETERMINED = "UNDETERMINED"          # Search bound reached without proof or countermodel


# ============================================================================
# 2. Typed Terms & Recursive Formula AST
# ============================================================================

@dataclass(frozen=True)
class Const:
    name: str
    sort: str = "Entity"
    concept_scope: str = "default"

    def __str__(self) -> str:
        if self.concept_scope != "default":
            return f"{self.name}@{self.concept_scope}"
        return self.name


@dataclass(frozen=True)
class Var:
    name: str
    sort: str = "Entity"

    def __str__(self) -> str:
        return f"?{self.name}"


Term = Union[Const, Var]


class ModalKind(str, Enum):
    EPISTEMIC_NECESSARY = "□"      # Reflexive T-frame: □P -> P
    EPISTEMIC_POSSIBLE = "◇"       # Dual of □: ◇P <-> ¬□¬P
    DEONTIC_OBLIGATORY = "O"       # Serial KD-frame: O(P) -> P_permitted, NOT O(P) -> P
    DEONTIC_PERMITTED = "P"        # Dual of O: P(φ) <-> ¬O(¬φ)


@dataclass(frozen=True)
class Atom:
    predicate: str
    args: Tuple[Term, ...] = ()
    event_id: Optional[str] = None

    def __str__(self) -> str:
        inner = ", ".join(str(a) for a in self.args)
        ev = f"@{self.event_id}" if self.event_id else ""
        return f"{self.predicate}({inner}){ev}"


@dataclass(frozen=True)
class Not:
    sub: "Formula"

    def __str__(self) -> str:
        return f"¬({self.sub})"


@dataclass(frozen=True)
class And:
    left: "Formula"
    right: "Formula"

    def __str__(self) -> str:
        return f"({self.left} ∧ {self.right})"


@dataclass(frozen=True)
class Or:
    left: "Formula"
    right: "Formula"

    def __str__(self) -> str:
        return f"({self.left} ∨ {self.right})"


@dataclass(frozen=True)
class Implies:
    antecedent: "Formula"
    consequent: "Formula"

    def __str__(self) -> str:
        return f"({self.antecedent} -> {self.consequent})"


@dataclass(frozen=True)
class ForAll:
    var: str
    sort: str
    body: "Formula"

    def __str__(self) -> str:
        return f"∀{self.var}:{self.sort}.({self.body})"


@dataclass(frozen=True)
class Exists:
    var: str
    sort: str
    body: "Formula"

    def __str__(self) -> str:
        return f"∃{self.var}:{self.sort}.({self.body})"


@dataclass(frozen=True)
class ModalOp:
    kind: ModalKind
    body: "Formula"

    def __str__(self) -> str:
        return f"{self.kind.value}({self.body})"


@dataclass(frozen=True)
class Says:
    """Non-factive attribution shell: speaker commits to `body` without making `body` globally true."""
    speaker: str
    body: "Formula"
    event_id: Optional[str] = None

    def __str__(self) -> str:
        ev = f"@{self.event_id}" if self.event_id else ""
        return f"Says({self.speaker}{ev}, {self.body})"


@dataclass(frozen=True)
class CondObl:
    """Hansson (1969) dyadic conditional obligation `O(consequent | condition)` over ranked worlds."""
    consequent: "Formula"
    condition: "Formula"

    def __str__(self) -> str:
        return f"O({self.consequent} | {self.condition})"


@dataclass(frozen=True)
class Knows:
    """Indexed multi-agent epistemic operator `K_agent(body)` under configurable T/S4/S5 frames."""
    agent: str
    body: "Formula"

    def __str__(self) -> str:
        return f"K_{self.agent}({self.body})"


Formula = Union[Atom, Not, And, Or, Implies, ForAll, Exists, ModalOp, Says, CondObl, Knows]


@dataclass(frozen=True)
class AmbiguousClaim:
    """Preserves multiple legitimate linguistic readings instead of forcing a single commitment."""
    claim_id: str
    readings: Tuple[Formula, ...]
    source_span: str = ""
    ambiguity_note: str = ""


# ============================================================================
# 3. Formula Substitution & Vocabulary Helpers
# ============================================================================

def subst_formula(f: Formula, var_name: str, replacement: Const) -> Formula:
    if isinstance(f, Atom):
        args = []
        for term in f.args:
            if isinstance(term, Var) and term.name == var_name:
                if term.sort != replacement.sort:
                    raise ValueError(f"Cannot substitute {replacement.sort!r} for variable of sort {term.sort!r}")
                term = replacement
            args.append(term)
        return Atom(f.predicate, tuple(args), f.event_id)
    if isinstance(f, Not):
        return Not(subst_formula(f.sub, var_name, replacement))
    if isinstance(f, And):
        return And(subst_formula(f.left, var_name, replacement), subst_formula(f.right, var_name, replacement))
    if isinstance(f, Or):
        return Or(subst_formula(f.left, var_name, replacement), subst_formula(f.right, var_name, replacement))
    if isinstance(f, Implies):
        return Implies(
            subst_formula(f.antecedent, var_name, replacement),
            subst_formula(f.consequent, var_name, replacement),
        )
    if isinstance(f, ForAll):
        if f.var == var_name:
            return f
        return ForAll(f.var, f.sort, subst_formula(f.body, var_name, replacement))
    if isinstance(f, Exists):
        if f.var == var_name:
            return f
        return Exists(f.var, f.sort, subst_formula(f.body, var_name, replacement))
    if isinstance(f, ModalOp):
        return ModalOp(f.kind, subst_formula(f.body, var_name, replacement))
    if isinstance(f, Says):
        return Says(f.speaker, subst_formula(f.body, var_name, replacement), f.event_id)
    if isinstance(f, CondObl):
        return CondObl(
            subst_formula(f.consequent, var_name, replacement),
            subst_formula(f.condition, var_name, replacement),
        )
    if isinstance(f, Knows):
        return Knows(f.agent, subst_formula(f.body, var_name, replacement))
    raise TypeError(f"Unsupported formula node: {type(f)}")


SpeakerKey = Union[str, Tuple[str, str]]


def _speaker_key(speaker: str, event_id: Optional[str]) -> SpeakerKey:
    """Disjoint typed speaker/event channel key: `str` when unindexed, `(speaker, event_id)` tuple when indexed."""
    if event_id is None:
        return speaker
    return (speaker, event_id)


def collect_constants_and_sorts(formulas: Iterable[Formula]) -> Tuple[Dict[str, Set[Const]], Set[SpeakerKey]]:
    by_sort: Dict[str, Set[Const]] = {}
    speakers: Set[SpeakerKey] = set()

    def walk(f: Formula) -> None:
        if isinstance(f, Atom):
            for a in f.args:
                if isinstance(a, Const):
                    by_sort.setdefault(a.sort, set()).add(a)
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or, Implies)):
            left = f.antecedent if isinstance(f, Implies) else f.left
            right = f.consequent if isinstance(f, Implies) else f.right
            walk(left)
            walk(right)
        elif isinstance(f, (ForAll, Exists)):
            by_sort.setdefault(f.sort, set())
            walk(f.body)
        elif isinstance(f, ModalOp):
            walk(f.body)
        elif isinstance(f, Says):
            speakers.add(_speaker_key(f.speaker, f.event_id))
            walk(f.body)
        elif isinstance(f, CondObl):
            walk(f.consequent)
            walk(f.condition)
        elif isinstance(f, Knows):
            walk(f.body)

    for fm in formulas:
        walk(fm)
    if not by_sort:
        by_sort["Entity"] = set()
    return by_sort, speakers


def _collect_agents(formulas: Iterable[Formula]) -> Set[str]:
    agents: Set[str] = set()

    def walk(f: Formula) -> None:
        if isinstance(f, Knows):
            agents.add(f.agent)
            walk(f.body)
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or, Implies)):
            walk(f.antecedent if isinstance(f, Implies) else f.left)
            walk(f.consequent if isinstance(f, Implies) else f.right)
        elif isinstance(f, (ForAll, Exists, ModalOp, Says)):
            walk(f.body)
        elif isinstance(f, CondObl):
            walk(f.consequent)
            walk(f.condition)

    for fm in formulas:
        walk(fm)
    return agents


# ============================================================================
# 4. Kripke Model Representation & Independent Truth Evaluator (Oracle Guard)
# ============================================================================

@dataclass(frozen=True)
class Countermodel:
    """Concrete finite multi-sorted Kripke model witnessing satisfiability / non-entailment."""
    worlds: Tuple[str, ...]
    root_world: str
    domains: Dict[str, Tuple[Const, ...]]
    epistemic_edges: FrozenSet[Tuple[str, str]]
    deontic_edges: FrozenSet[Tuple[str, str]]
    speaker_edges: Dict[SpeakerKey, FrozenSet[Tuple[str, str]]]
    true_atoms: FrozenSet[Tuple[str, Atom]]  # (world, ground_atom)
    world_ranks: Optional[Dict[str, int]] = None  # Hansson ideality preorder (higher int = more ideal)
    agent_epistemic_edges: Dict[str, FrozenSet[Tuple[str, str]]] = field(default_factory=dict)
    world_domains: Optional[Dict[str, Dict[str, Tuple[Const, ...]]]] = None

    def summary(self) -> Dict[str, object]:
        spk_fmt: Dict[str, List[Tuple[str, str]]] = {}
        for k, v in self.speaker_edges.items():
            if isinstance(k, tuple):
                label = json.dumps({"speaker": k[0], "event_id": k[1]}, ensure_ascii=False)
                # Pair labels start with '{'; skip literal names, including ones already prefixed with '#'.
                while label in self.speaker_edges:
                    label = "#" + label
            else:
                label = k
            spk_fmt[label] = sorted(v)
        out: Dict[str, object] = {
            "worlds": list(self.worlds),
            "root_world": self.root_world,
            "domains": {s: [str(c) for c in cs] for s, cs in self.domains.items()},
            "epistemic_edges": sorted(list(self.epistemic_edges)),
            "deontic_edges": sorted(list(self.deontic_edges)),
            "speaker_edges": spk_fmt,
            "true_atoms_at_worlds": [f"{w}: {atom}" for w, atom in sorted(self.true_atoms, key=str)],
        }
        if self.world_ranks is not None:
            out["world_ranks"] = dict(self.world_ranks)
        if self.agent_epistemic_edges:
            out["agent_epistemic_edges"] = {ag: sorted(list(es)) for ag, es in sorted(self.agent_epistemic_edges.items())}
        if self.world_domains is not None:
            out["world_domains"] = {
                w: {s: [str(c) for c in cs] for s, cs in sorted(smap.items())}
                for w, smap in sorted(self.world_domains.items())
            }
        return out


def _verify_world_edge_set(
    edges: Any,
    wset: Set[str],
    label: str,
    *,
    require_serial_on: Sequence[str] = (),
) -> Optional[str]:
    if not isinstance(edges, (set, frozenset)):
        return f"{label} edges must be a set or frozenset"
    for item in edges:
        if not isinstance(item, tuple) or len(item) != 2 or item[0] not in wset or item[1] not in wset:
            return f"{label} edge `{item!r}` references unknown world or malformed pair"
    for w in require_serial_on:
        if not any(u == w for u, _ in edges):
            return f"{label} KD-seriality violated: world `{w}` has no successor"
    return None


def _verify_epistemic_frame_laws(
    edges: FrozenSet[Tuple[str, str]],
    worlds: Tuple[str, ...],
    wset: Set[str],
    epistemic_system: str,
    label: str,
) -> Tuple[bool, str]:
    err = _verify_world_edge_set(edges, wset, label)
    if err is not None:
        return False, err
    for w in worlds:
        if (w, w) not in edges:
            return False, f"{label} T-reflexivity violated: missing `({w}, {w})`"
    if epistemic_system in ("S4", "S5"):
        for u, v in edges:
            for x, z in edges:
                if v == x and (u, z) not in edges:
                    return False, f"{label} {epistemic_system} transitivity violated: `({u},{v})` & `({v},{z})` missing `({u},{z})`"
    if epistemic_system == "S5":
        for u, v in edges:
            if (v, u) not in edges:
                return False, f"{label} S5 symmetry violated: `({u},{v})` missing `({v},{u})`"
    return True, "OK"


def _validate_closed_well_sorted_formulas(
    formulas: Sequence[Formula],
    *,
    check_cross_signature: bool = True,
    reject_reserved_prefixes: Tuple[str, ...] = (),
    max_depth: Optional[int] = None,
    max_nodes: Optional[int] = None,
    max_ident_chars: Optional[int] = None,
) -> Tuple[bool, str]:
    """Validates that every formula is closed, well-sorted, and within optional AST depth/node/ident bounds."""
    pred_sigs: Dict[str, Tuple[str, ...]] = {}
    const_sorts: Dict[str, str] = {}
    nodes_used = [0]

    def _ok_str(val: Any) -> bool:
        return (
            isinstance(val, str)
            and bool(val.strip())
            and (max_ident_chars is None or len(val) <= max_ident_chars)
        )

    def check_fm(f: Formula, env: Dict[str, str], depth: int) -> Optional[str]:
        if max_depth is not None and depth > max_depth:
            return f"Formula nesting exceeds MAX_AST_DEPTH={max_depth}"
        nodes_used[0] += 1
        if max_nodes is not None and nodes_used[0] > max_nodes:
            return f"AST exceeds MAX_TOTAL_AST_NODES={max_nodes}"
        if isinstance(f, Atom):
            if not _ok_str(f.predicate):
                return "Atom predicate must be a non-empty string"
            if f.event_id is not None and not _ok_str(f.event_id):
                return "Atom event_id must be None or a non-empty string"
            if not isinstance(f.args, tuple):
                return "Atom args must be a tuple"
            for a in f.args:
                nodes_used[0] += 1
                if max_nodes is not None and nodes_used[0] > max_nodes:
                    return f"AST exceeds MAX_TOTAL_AST_NODES={max_nodes}"
                if not isinstance(a, (Const, Var)):
                    return f"Invalid term `{a!r}`"
                if not _ok_str(a.name) or not _ok_str(a.sort):
                    return f"Term `{a!r}` has empty/non-string name or sort"
                if reject_reserved_prefixes and a.name.startswith(reject_reserved_prefixes):
                    return f"Identifier `{a.name}` uses reserved solver witness prefix"
                if isinstance(a, Var):
                    if a.name not in env:
                        return f"Unbound free variable `{a.name}` of sort `{a.sort}`"
                    if env[a.name] != a.sort:
                        return f"Bound variable `{a.name}` sort `{a.sort}` mismatches quantifier sort `{env[a.name]}`"
                else:
                    if not _ok_str(a.concept_scope):
                        return f"Constant `{a.name}` has invalid concept_scope"
                    if check_cross_signature:
                        if a.name in const_sorts and const_sorts[a.name] != a.sort:
                            return f"Constant `{a.name}` sort collision: `{const_sorts[a.name]}` vs `{a.sort}`"
                        const_sorts[a.name] = a.sort
            if check_cross_signature:
                arg_sorts = tuple(a.sort for a in f.args)
                if f.predicate in pred_sigs and pred_sigs[f.predicate] != arg_sorts:
                    return f"Predicate `{f.predicate}` signature collision: {pred_sigs[f.predicate]} vs {arg_sorts}"
                pred_sigs[f.predicate] = arg_sorts
            return None
        if isinstance(f, Not):
            return check_fm(f.sub, env, depth + 1)
        if isinstance(f, (And, Or)):
            return check_fm(f.left, env, depth + 1) or check_fm(f.right, env, depth + 1)
        if isinstance(f, Implies):
            return check_fm(f.antecedent, env, depth + 1) or check_fm(f.consequent, env, depth + 1)
        if isinstance(f, (ForAll, Exists)):
            if not _ok_str(f.var) or not _ok_str(f.sort):
                return "Quantifier variable and sort must be non-empty strings"
            if reject_reserved_prefixes and f.var.startswith(reject_reserved_prefixes):
                return f"Variable `{f.var}` uses reserved solver witness prefix"
            return check_fm(f.body, {**env, f.var: f.sort}, depth + 1)
        if isinstance(f, ModalOp):
            if not isinstance(f.kind, ModalKind):
                return "ModalOp kind must be a ModalKind"
            return check_fm(f.body, env, depth + 1)
        if isinstance(f, Says):
            if not _ok_str(f.speaker):
                return "Says speaker must be a non-empty string"
            if f.event_id is not None and not _ok_str(f.event_id):
                return "Says event_id must be None or a non-empty string"
            return check_fm(f.body, env, depth + 1)
        if isinstance(f, Knows):
            if not _ok_str(f.agent):
                return "Knows agent must be a non-empty string"
            return check_fm(f.body, env, depth + 1)
        if isinstance(f, CondObl):
            return check_fm(f.consequent, env, depth + 1) or check_fm(f.condition, env, depth + 1)
        return f"Unsupported formula node `{type(f).__name__}`"

    for fm in formulas:
        if not isinstance(fm, Formula):
            return False, f"Expected Formula, got `{type(fm).__name__}`"
        err = check_fm(fm, {}, 0)
        if err is not None:
            return False, err
    return True, "OK"


def _collect_formula_vocab(
    formulas: Sequence[Formula],
) -> Tuple[Set[SpeakerKey], Set[str], Set[Const], Set[str], Dict[str, Tuple[str, ...]]]:
    speakers: Set[SpeakerKey] = set()
    agents: Set[str] = set()
    consts: Set[Const] = set()
    sorts: Set[str] = set()
    pred_sigs: Dict[str, Tuple[str, ...]] = {}

    def walk(f: Formula) -> None:
        if isinstance(f, Atom):
            pred_sigs.setdefault(f.predicate, tuple(a.sort for a in f.args))
            for a in f.args:
                sorts.add(a.sort)
                if isinstance(a, Const):
                    consts.add(a)
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or)):
            walk(f.left)
            walk(f.right)
        elif isinstance(f, Implies):
            walk(f.antecedent)
            walk(f.consequent)
        elif isinstance(f, (ForAll, Exists)):
            sorts.add(f.sort)
            walk(f.body)
        elif isinstance(f, ModalOp):
            walk(f.body)
        elif isinstance(f, Says):
            speakers.add(_speaker_key(f.speaker, f.event_id))
            walk(f.body)
        elif isinstance(f, Knows):
            agents.add(f.agent)
            walk(f.body)
        elif isinstance(f, CondObl):
            walk(f.consequent)
            walk(f.condition)

    for fm in formulas:
        walk(fm)
    return speakers, agents, consts, sorts, pred_sigs


def verify_countermodel_well_formed(
    model: Countermodel,
    epistemic_system: str = "T",
    formulas: Optional[Sequence[Formula]] = None,
    *,
    expected_domain_mode: Optional[str] = None,
    expected_signature: Optional[Dict[str, Tuple[str, ...]]] = None,
) -> Tuple[bool, str]:
    """Independent structural frame, domain & formula-vocabulary oracle guard for every Countermodel."""
    if not isinstance(model, Countermodel):
        return False, f"Expected `Countermodel` instance, got `{type(model).__name__}`"
    if epistemic_system not in ("T", "S4", "S5"):
        return False, f"Unsupported epistemic_system `{epistemic_system}`"
    if expected_domain_mode is not None and expected_domain_mode not in ("constant", "variable"):
        return False, f"Unsupported expected_domain_mode `{expected_domain_mode}`"
    if (
        not isinstance(model.worlds, tuple)
        or not model.worlds
        or any(not isinstance(w, str) or not w for w in model.worlds)
        or len(set(model.worlds)) != len(model.worlds)
    ):
        return False, "Countermodel must have a non-empty duplicate-free world tuple of strings"
    wset = set(model.worlds)
    if not isinstance(model.root_world, str) or model.root_world not in wset:
        return False, f"Root world `{model.root_world!r}` not in `worlds`"
    if (
        not isinstance(model.domains, dict)
        or not model.domains
        or not isinstance(model.deontic_edges, (set, frozenset))
        or not isinstance(model.speaker_edges, dict)
        or not isinstance(model.agent_epistemic_edges, dict)
        or not isinstance(model.true_atoms, (set, frozenset))
    ):
        return False, "Countermodel carries invalid container field types"
    for sname, dom in model.domains.items():
        if not isinstance(sname, str) or not sname or not isinstance(dom, tuple) or not dom:
            return False, f"Sort `{sname!r}` has empty or non-tuple domain"
        for c in dom:
            if (
                not isinstance(c, Const)
                or not isinstance(c.name, str)
                or not c.name
                or not isinstance(c.concept_scope, str)
                or not c.concept_scope
                or c.sort != sname
            ):
                return False, f"Invalid domain element `{c!r}` in sort `{sname}`"
    req_pred_sigs: Dict[str, Tuple[str, ...]] = dict(expected_signature or {})
    if formulas is not None:
        ok_closed, closed_msg = _validate_closed_well_sorted_formulas(formulas)
        if not ok_closed:
            return False, f"Invalid formula in countermodel check: {closed_msg}"
        req_spks, req_ags, req_consts, req_sorts, fm_preds = _collect_formula_vocab(formulas)
        for pname, psorts in fm_preds.items():
            if pname in req_pred_sigs and req_pred_sigs[pname] != psorts:
                return False, f"Predicate `{pname}` signature mismatch: {req_pred_sigs[pname]} vs {psorts}"
            req_pred_sigs[pname] = psorts
        for sname in req_sorts:
            if sname not in model.domains or not model.domains[sname]:
                return False, f"Countermodel missing required quantified/term sort `{sname}`"
        for c in req_consts:
            if c not in model.domains.get(c.sort, ()):
                return False, f"Countermodel missing required formula constant `{c!r}` in sort `{c.sort}`"
        for skey in req_spks:
            if skey not in model.speaker_edges:
                return False, f"Countermodel missing required speaker channel `{skey!r}` in `speaker_edges`"
        for ag in req_ags:
            if ag not in model.agent_epistemic_edges:
                return False, f"Countermodel missing required epistemic agent `{ag!r}` in `agent_epistemic_edges`"
    ok_ep, msg_ep = _verify_epistemic_frame_laws(model.epistemic_edges, model.worlds, wset, epistemic_system, "Epistemic")
    if not ok_ep:
        return False, msg_ep
    for ag, ag_edges in model.agent_epistemic_edges.items():
        if not isinstance(ag, str) or not ag:
            return False, f"Invalid epistemic agent identifier `{ag!r}`"
        ok_ag, msg_ag = _verify_epistemic_frame_laws(ag_edges, model.worlds, wset, epistemic_system, f"Agent `{ag}` epistemic")
        if not ok_ag:
            return False, msg_ag
    err_deo = _verify_world_edge_set(model.deontic_edges, wset, "Deontic", require_serial_on=model.worlds)
    if err_deo is not None:
        return False, err_deo
    for skey, edges in model.speaker_edges.items():
        err_spk = _verify_world_edge_set(edges, wset, f"Speaker `{skey!r}`", require_serial_on=model.worlds)
        if err_spk is not None:
            return False, err_spk
    if model.world_ranks is not None:
        if not isinstance(model.world_ranks, dict) or set(model.world_ranks.keys()) != wset:
            return False, "Countermodel `world_ranks` must be a dict whose keys match `worlds` exactly"
        for w, rk in model.world_ranks.items():
            if isinstance(rk, bool) or not isinstance(rk, int):
                return False, f"Invalid rank `{rk!r}` for world `{w}` (must be int)"
    if model.world_domains is not None:
        if not isinstance(model.world_domains, dict) or set(model.world_domains.keys()) != wset:
            return False, "Countermodel `world_domains` must be a dict whose keys match `worlds` exactly"
        expected_sorts = set(model.domains.keys())
        for w, smap in model.world_domains.items():
            if not isinstance(smap, dict) or set(smap.keys()) != expected_sorts:
                return False, f"World `{w}` domain sorts mismatch global sorts"
            for sname, wdom in smap.items():
                if not isinstance(wdom, tuple) or not wdom:
                    return False, f"World `{w}` has empty or non-tuple local domain for sort `{sname}`"
                global_pool = set(model.domains[sname])
                for c in wdom:
                    if not isinstance(c, Const) or c not in global_pool:
                        return False, f"World `{w}` local domain element `{c!r}` not in global sort `{sname}`"
                if expected_domain_mode == "constant" and set(wdom) != global_pool:
                    return False, f"Constant-domain mode violated: world `{w}` sort `{sname}` local domain differs from global domain"
    seen_atom_sigs: Dict[str, Tuple[str, ...]] = dict(req_pred_sigs)
    for item in model.true_atoms:
        if not isinstance(item, tuple) or len(item) != 2:
            return False, f"Invalid true_atoms entry `{item!r}`"
        w, atom = item
        if (
            not isinstance(atom, Atom)
            or not isinstance(atom.predicate, str)
            or not atom.predicate
            or not isinstance(atom.args, tuple)
        ):
            return False, f"True atom entry at `{w}` must be a well-typed `Atom`, got `{atom!r}`"
        if w not in wset:
            return False, f"True atom `{atom}` references unknown world `{w}`"
        arg_sorts = tuple(a.sort for a in atom.args if isinstance(a, Const))
        if len(arg_sorts) != len(atom.args):
            return False, f"Atom `{atom}` contains non-Const argument"
        if atom.predicate in seen_atom_sigs and seen_atom_sigs[atom.predicate] != arg_sorts:
            return False, f"True atom `{atom}` violates predicate signature {seen_atom_sigs[atom.predicate]}"
        seen_atom_sigs[atom.predicate] = arg_sorts
        for a in atom.args:
            if not isinstance(a, Const) or a not in model.domains.get(a.sort, ()):
                return False, f"Atom `{atom}` uses undeclared constant `{a!r}`"
            if model.world_domains is not None and a not in model.world_domains[w][a.sort]:
                return False, f"Serious actualism violated: true atom `{atom}` at `{w}` uses `{a!r}` outside local domain"
    return True, "OK"


MAX_MODEL_EVAL_STEPS = 200_000


class EvalBudgetExceededError(RuntimeError):
    """Raised when finite-model truth evaluation exceeds `MAX_MODEL_EVAL_STEPS` on nested quantifiers."""


class _SliceSpent(Exception):
    """Internal scheduling signal, never a truth value."""


def _successors(edges, world):
    return sorted(v for u, v in edges if u == world)


def eval_in_model(
    model: Countermodel,
    world: str,
    f: Formula,
    *,
    strict_vocabulary: bool = False,
    _step_budget: Optional[List[int]] = None,
) -> bool:
    """Exact finite-model replay; successor searches share one node budget."""
    _require_bool("strict_vocabulary", strict_vocabulary)
    budget = [MAX_MODEL_EVAL_STEPS] if _step_budget is None else _step_budget

    def across(worlds, body, universal, floor):
        # Try every world on a small slice before an expensive sibling can starve
        # a cheap witness. Retry only unfinished worlds, charging *all* retries
        # to the same budget. No suspended tree of nested modal continuations.
        quantum = 16
        while len(worlds) > 1:
            unfinished = []
            for w in worlds:
                stop = max(floor, budget[0] - quantum)
                try:
                    value = visit(w, body, stop)
                except _SliceSpent:
                    if stop == floor:
                        raise
                    unfinished.append(w)
                else:
                    if value != universal:
                        return not universal
            worlds = unfinished
            quantum *= 2
        return visit(worlds[0], body, floor) if worlds else universal

    def visit(w, fm, floor):
        if budget[0] <= floor:
            raise _SliceSpent
        budget[0] -= 1
        if isinstance(fm, Atom):
            if any(isinstance(a, Var) for a in fm.args):
                raise ValueError(f"Cannot evaluate open formula with free variable: {fm}")
            if strict_vocabulary:
                for a in fm.args:
                    if isinstance(a, Const) and a not in model.domains.get(a.sort, ()):
                        raise ValueError(f"Unregistered constant in Countermodel: {a!r}")
            return (w, fm) in model.true_atoms
        if isinstance(fm, Not):
            return not visit(w, fm.sub, floor)
        if isinstance(fm, And):
            return visit(w, fm.left, floor) and visit(w, fm.right, floor)
        if isinstance(fm, Or):
            return visit(w, fm.left, floor) or visit(w, fm.right, floor)
        if isinstance(fm, Implies):
            return not visit(w, fm.antecedent, floor) or visit(w, fm.consequent, floor)
        if isinstance(fm, (ForAll, Exists)):
            if not all(isinstance(s, str) and s.strip() for s in (fm.var, fm.sort)):
                raise ValueError("Quantifier variable and sort must be non-empty strings")
            if strict_vocabulary and fm.sort not in model.domains:
                raise ValueError(f"Unregistered sort in Countermodel: {fm.sort!r}")
            domains = model.world_domains[w] if model.world_domains is not None else model.domains
            universal = isinstance(fm, ForAll)
            for c in domains.get(fm.sort, ()):
                if not isinstance(c, Const) or c.sort != fm.sort:
                    raise ValueError(f"Invalid domain element for quantifier sort {fm.sort!r}")
                if visit(w, subst_formula(fm.body, fm.var, c), floor) != universal:
                    return not universal
            return universal
        if isinstance(fm, ModalOp):
            if fm.kind in (ModalKind.EPISTEMIC_NECESSARY, ModalKind.EPISTEMIC_POSSIBLE):
                edges = model.epistemic_edges
            elif fm.kind in (ModalKind.DEONTIC_OBLIGATORY, ModalKind.DEONTIC_PERMITTED):
                edges = model.deontic_edges
            else:
                raise TypeError(f"Unknown modality: {fm.kind!r}")
            universal = fm.kind in (ModalKind.EPISTEMIC_NECESSARY, ModalKind.DEONTIC_OBLIGATORY)
            return across(_successors(edges, w), fm.body, universal, floor)
        if isinstance(fm, (Says, Knows)):
            if isinstance(fm, Says):
                key = _speaker_key(fm.speaker, fm.event_id)
                edges, label = model.speaker_edges.get(key), "speaker channel"
            else:
                key = fm.agent
                edges, label = model.agent_epistemic_edges.get(fm.agent), "epistemic agent"
            if edges is None and strict_vocabulary:
                raise ValueError(f"Unregistered {label} in Countermodel: {key!r}")
            succs = _successors(edges, w) if edges is not None else [w]
            return bool(succs) and across(succs, fm.body, True, floor)
        if isinstance(fm, CondObl):
            sat = []
            for u in model.worlds:
                if visit(u, fm.condition, floor):
                    sat.append(u)
            if sat and model.world_ranks is not None:
                best = max(model.world_ranks[u] for u in sat)
                sat = [u for u in sat if model.world_ranks[u] == best]
            elif sat:
                targets = {v for _, v in model.deontic_edges}
                sat = [u for u in sat if u in targets] or sat
            return across(sat, fm.consequent, True, floor)
        raise TypeError(f"Unknown formula type: {type(fm)}")

    try:
        return visit(world, f, 0)
    except _SliceSpent:
        budget[0] -= 1
        raise EvalBudgetExceededError("Model truth evaluation exceeded bounded step budget") from None


# ============================================================================
# 5. Analytic World-Labeled Tableau Prover + Countermodel Extractor
# ============================================================================

@dataclass(frozen=True)
class SignedNode:
    world: str
    sign: bool   # True = T, False = F
    formula: Formula


@dataclass
class TableauBranch:
    nodes: List[SignedNode]
    node_set: Set[SignedNode]
    worlds: List[str]
    domains: Dict[str, List[Const]]
    epistemic_edges: Set[Tuple[str, str]]
    deontic_edges: Set[Tuple[str, str]]
    speaker_edges: Dict[SpeakerKey, Set[Tuple[str, str]]]
    agent_epistemic_edges: Dict[str, Set[Tuple[str, str]]] = field(default_factory=dict)
    world_domains: Optional[Dict[str, Dict[str, List[Const]]]] = None
    expanded_once: Set[SignedNode] = field(default_factory=set)
    gamma_instantiated: Set[Tuple[SignedNode, Const]] = field(default_factory=set)
    box_instantiated: Set[Tuple[SignedNode, str]] = field(default_factory=set)
    best_worlds_for: Dict[str, Set[Formula]] = field(default_factory=dict)
    realized_conds: Set[Formula] = field(default_factory=set)
    decided_conds: Set[Formula] = field(default_factory=set)
    globally_false_conds: List[Formula] = field(default_factory=list)
    closed: bool = False

    def clone(self) -> "TableauBranch":
        return TableauBranch(
            nodes=list(self.nodes),
            node_set=set(self.node_set),
            worlds=list(self.worlds),
            domains={k: list(v) for k, v in self.domains.items()},
            epistemic_edges=set(self.epistemic_edges),
            deontic_edges=set(self.deontic_edges),
            speaker_edges={k: set(v) for k, v in self.speaker_edges.items()},
            agent_epistemic_edges={k: set(v) for k, v in self.agent_epistemic_edges.items()},
            world_domains=(
                {w: {s: list(cs) for s, cs in smap.items()} for w, smap in self.world_domains.items()}
                if self.world_domains is not None
                else None
            ),
            expanded_once=set(self.expanded_once),
            gamma_instantiated=set(self.gamma_instantiated),
            box_instantiated=set(self.box_instantiated),
            best_worlds_for={k: set(v) for k, v in self.best_worlds_for.items()},
            realized_conds=set(self.realized_conds),
            decided_conds=set(self.decided_conds),
            globally_false_conds=list(self.globally_false_conds),
            closed=self.closed,
        )

    def add_node(self, node: SignedNode) -> None:
        if self.closed:
            return
        opposite = SignedNode(node.world, not node.sign, node.formula)
        if isinstance(node.formula, Atom) and opposite in self.node_set:
            self.closed = True
            return
        if opposite in self.node_set:
            self.closed = True
            return
        if node not in self.node_set:
            self.node_set.add(node)
            self.nodes.append(node)
            # Serious Actualism in variable-domain mode: positive ground atom implies local domain membership!
            if self.world_domains is not None and node.sign is True and isinstance(node.formula, Atom):
                w_smap = self.world_domains.setdefault(node.world, {})
                for a in node.formula.args:
                    if isinstance(a, Const):
                        s_dom = w_smap.setdefault(a.sort, [])
                        if a not in s_dom:
                            s_dom.append(a)
                        g_dom = self.domains.setdefault(a.sort, [])
                        if a not in g_dom:
                            g_dom.append(a)


@dataclass(frozen=True)
class ProofSignedFormula:
    node_id: int
    world: str
    sign: bool
    formula: Formula


@dataclass(frozen=True)
class ProofClose:
    positive_id: int
    negative_id: int


@dataclass(frozen=True)
class ProofAlpha:
    rule_id: str
    principal_id: int
    derived_nodes: Tuple[ProofSignedFormula, ...]
    child: "ProofStep"


@dataclass(frozen=True)
class ProofBeta:
    rule_id: str
    principal_id: int
    left_node: ProofSignedFormula
    left_child: Optional["ProofStep"]
    right_node: ProofSignedFormula
    right_child: Optional["ProofStep"]


@dataclass(frozen=True)
class ProofGamma:
    rule_id: str
    principal_id: int
    term: Const
    derived_node: ProofSignedFormula
    child: "ProofStep"


@dataclass(frozen=True)
class ProofDelta:
    rule_id: str
    principal_id: int
    fresh_const: Const
    derived_node: ProofSignedFormula
    child: "ProofStep"


ProofStep = Union[ProofClose, ProofAlpha, ProofBeta, ProofGamma, ProofDelta]


@dataclass(frozen=True)
class TableauClosureProof:
    format_version: str
    query_kind: str
    input_sha256: str
    fragment: str
    domain_mode: str
    epistemic_system: str
    root_nodes: Tuple[ProofSignedFormula, ...]
    root_step: ProofStep


@dataclass(frozen=True)
class InfiniteModelWitness:
    """Symbolic witness for formulas satisfied in a decidable canonical infinite structure."""
    carrier: str
    sort: str
    binary_relation: str
    constant_assignment: Dict[Const, str] = field(default_factory=dict)


@dataclass(frozen=True)
class EvaluationReceipt:
    parse_status: ParseStatus
    verdict: QueryVerdict
    closed_all_branches: bool
    countermodel: Optional[Countermodel] = None
    notes: Tuple[str, ...] = ()
    infinite_model: Optional[InfiniteModelWitness] = None
    proof_certificate: Optional[TableauClosureProof] = None
    premise_sat_witness: Optional[Countermodel] = None


def _close_epistemic_edges(
    edges: Set[Tuple[str, str]],
    worlds: Sequence[str],
    epistemic_system: str,
) -> None:
    for w in worlds:
        edges.add((w, w))
    if epistemic_system == "T":
        return
    changed = True
    while changed:
        changed = False
        if epistemic_system == "S5":
            for u, v in list(edges):
                if (v, u) not in edges:
                    edges.add((v, u))
                    changed = True
        if epistemic_system in ("S4", "S5"):
            for u, v in list(edges):
                for x, z in list(edges):
                    if v == x and (u, z) not in edges:
                        edges.add((u, z))
                        changed = True


def _alloc_witness_const(prefix: str, sort_name: str, used_names: Set[str], seq: List[int]) -> Const:
    s_tag = (
        sort_name
        if len(sort_name) <= 192
        else f"{sort_name[:64]}_{hashlib.sha256(sort_name.encode('utf-8')).hexdigest()[:12]}"
    )
    while True:
        seq[0] += 1
        cand = f"{prefix}_{s_tag}_{seq[0]}__"
        if cand not in used_names:
            used_names.add(cand)
            return Const(cand, sort=sort_name)


def _extract_model_from_branch(
    br: TableauBranch,
    include_ranks: bool = False,
    epistemic_system: str = "T",
    initial_signed: Optional[Sequence[Tuple[bool, Formula]]] = None,
) -> Countermodel:
    req_spks, req_ags = (
        _collect_formula_vocab([fm for _, fm in initial_signed])[:2]
        if initial_signed is not None
        else (set(), set())
    )
    ep_closed = set(br.epistemic_edges)
    _close_epistemic_edges(ep_closed, br.worlds, epistemic_system)
    ag_closed: Dict[str, FrozenSet[Tuple[str, str]]] = {}
    for ag in sorted(set(br.agent_epistemic_edges) | req_ags):
        ec = set(br.agent_epistemic_edges.get(ag, set()))
        _close_epistemic_edges(ec, br.worlds, epistemic_system)
        ag_closed[ag] = frozenset(ec)

    # Ensure deontic KD seriality: if a world has no deontic successor, point to self
    deontic = set(br.deontic_edges)
    for w in br.worlds:
        if not any(u == w for u, _ in deontic):
            deontic.add((w, w))
    # Ensure global KD seriality on every registered or formula-referenced speaker channel (fixes L0-02 & P0-4):
    spk_out: Dict[SpeakerKey, FrozenSet[Tuple[str, str]]] = {}
    for skey in sorted(set(br.speaker_edges) | req_spks, key=repr):
        eset = set(br.speaker_edges.get(skey, set()))
        default_target = min((v for _, v in eset), default="w0")
        for w in br.worlds:
            if not any(u == w for u, _ in eset):
                eset.add((w, default_target if w == "w0" and eset else w))
        spk_out[skey] = frozenset(eset)
    true_atoms = frozenset(
        (n.world, n.formula)
        for n in br.nodes
        if n.sign is True and isinstance(n.formula, Atom)
    )
    ranks = {w: (1 if w in br.best_worlds_for else 0) for w in br.worlds} if include_ranks else None
    wdom_out = (
        {w: {s: tuple(cs) for s, cs in smap.items()} for w, smap in br.world_domains.items()}
        if br.world_domains is not None
        else None
    )
    base_cm = Countermodel(
        worlds=tuple(br.worlds),
        root_world="w0",
        domains={s: tuple(cs) for s, cs in br.domains.items()},
        epistemic_edges=frozenset(ep_closed),
        deontic_edges=frozenset(deontic),
        speaker_edges=spk_out,
        true_atoms=true_atoms,
        world_ranks=ranks,
        agent_epistemic_edges=ag_closed,
        world_domains=wdom_out,
    )
    if include_ranks and initial_signed and len(br.worlds) <= 4:
        rank_budget = [MAX_MODEL_EVAL_STEPS]
        try:
            if verify_countermodel_well_formed(base_cm, epistemic_system=epistemic_system)[0] and all(
                eval_in_model(base_cm, "w0", fm, _step_budget=rank_budget) == sg for sg, fm in initial_signed
            ):
                return base_cm
            nw_len = len(br.worlds)
            for rk_tup in itertools.product(range(nw_len), repeat=nw_len):
                trial_cm = replace(base_cm, world_ranks={br.worlds[i]: rk_tup[i] for i in range(nw_len)})
                if verify_countermodel_well_formed(trial_cm, epistemic_system=epistemic_system)[0] and all(
                    eval_in_model(trial_cm, "w0", fm, _step_budget=rank_budget) == sg for sg, fm in initial_signed
                ):
                    return trial_cm
        except EvalBudgetExceededError:
            return base_cm
    return base_cm


def _contains_cond_obl(f: Formula) -> bool:
    if isinstance(f, CondObl):
        return True
    if isinstance(f, Not):
        return _contains_cond_obl(f.sub)
    if isinstance(f, (And, Or, Implies)):
        l = f.antecedent if isinstance(f, Implies) else f.left
        r = f.consequent if isinstance(f, Implies) else f.right
        return _contains_cond_obl(l) or _contains_cond_obl(r)
    if isinstance(f, (ForAll, Exists, ModalOp, Says, Knows)):
        return _contains_cond_obl(f.body)
    return False


_COND_ENTAIL_CACHE: Dict[Tuple[Formula, Formula, str, str], bool] = {}


def _cond_entails(
    a: Formula,
    b: Formula,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    _depth: int = 0,
) -> bool:
    if a == b:
        return True
    if _depth >= 2:
        return False
    key = (a, b, domain_mode, epistemic_system)
    cached = _COND_ENTAIL_CACHE.get(key)
    if cached is not None:
        return cached
    st, _ = _solve_signed_tableau(
        [(True, a), (False, b)],
        max_steps=400,
        max_fresh_per_sort=6,
        max_worlds=6,
        domain_mode=domain_mode,
        epistemic_system=epistemic_system,
        _cond_depth=_depth + 1,
    )
    if st in ("UNSAT", "SAT"):
        res = st == "UNSAT"
        if len(_COND_ENTAIL_CACHE) < 4096:
            _COND_ENTAIL_CACHE[key] = res
        return res
    return False


def _cond_equiv(
    a: Formula,
    b: Formula,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    _depth: int = 0,
) -> bool:
    return a == b or (
        _cond_entails(a, b, domain_mode=domain_mode, epistemic_system=epistemic_system, _depth=_depth)
        and _cond_entails(b, a, domain_mode=domain_mode, epistemic_system=epistemic_system, _depth=_depth)
    )


def _world_manifestly_satisfies(br: TableauBranch, w: str, fm: Formula) -> bool:
    if SignedNode(w, True, fm) in br.node_set:
        return True
    if isinstance(fm, Not):
        return _world_manifestly_falsifies(br, w, fm.sub)
    if isinstance(fm, And):
        return _world_manifestly_satisfies(br, w, fm.left) and _world_manifestly_satisfies(br, w, fm.right)
    if isinstance(fm, Or):
        return _world_manifestly_satisfies(br, w, fm.left) or _world_manifestly_satisfies(br, w, fm.right)
    if isinstance(fm, Implies):
        return _world_manifestly_falsifies(br, w, fm.antecedent) or _world_manifestly_satisfies(br, w, fm.consequent)
    return False


def _world_manifestly_falsifies(br: TableauBranch, w: str, fm: Formula) -> bool:
    if SignedNode(w, False, fm) in br.node_set:
        return True
    if isinstance(fm, Not):
        return _world_manifestly_satisfies(br, w, fm.sub)
    if isinstance(fm, And):
        return _world_manifestly_falsifies(br, w, fm.left) or _world_manifestly_falsifies(br, w, fm.right)
    if isinstance(fm, Or):
        return _world_manifestly_falsifies(br, w, fm.left) and _world_manifestly_falsifies(br, w, fm.right)
    if isinstance(fm, Implies):
        return _world_manifestly_satisfies(br, w, fm.antecedent) and _world_manifestly_falsifies(br, w, fm.consequent)
    return False


def _node_immediately_refuted(br: TableauBranch, cand: SignedNode) -> bool:
    if cand.sign is True:
        return _world_manifestly_falsifies(br, cand.world, cand.formula)
    return _world_manifestly_satisfies(br, cand.world, cand.formula)


def _solve_signed_tableau(
    initial_signed: Sequence[Tuple[bool, Formula]],
    max_steps: int = 800,
    max_fresh_per_sort: int = 6,
    max_worlds: int = 10,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    _cond_depth: int = 0,
    _step_counter: Optional[List[int]] = None,
    _unsat_only: bool = False,
) -> Tuple[str, Optional[Countermodel]]:
    """Run world-labeled analytic tableau from root w0.

    Returns:
      - ("UNSAT", None) iff EVERY branch strictly closes (100% sound proof of unsatisfiability).
      - ("SAT", Countermodel) iff an open branch yields a Countermodel verified by `eval_in_model`.
      - ("UNKNOWN", None) if bounds are hit without closure or verified model.
    """
    if domain_mode not in ("constant", "variable"):
        raise ValueError(f"Unsupported domain_mode `{domain_mode}` (expected 'constant' or 'variable')")
    if epistemic_system not in ("T", "S4", "S5"):
        raise ValueError(f"Unsupported epistemic_system `{epistemic_system}` (expected 'T', 'S4', or 'S5')")

    all_fms = [f for _, f in initial_signed]
    shared_eval_budget = [MAX_MODEL_EVAL_STEPS]
    sorts_map, speakers = collect_constants_and_sorts(all_fms)
    agents = _collect_agents(all_fms)
    used_const_names: Set[str] = {c.name for cset in sorts_map.values() for c in cset}
    fresh_counter = [0]

    def alloc_fresh_const(sort_name: str) -> Const:
        return _alloc_witness_const("__eig", sort_name, used_const_names, fresh_counter)

    domains: Dict[str, List[Const]] = {}
    root_world_domains: Dict[str, List[Const]] = {}
    for s, cset in sorts_map.items():
        lst = sorted(cset, key=lambda c: (c.name, c.concept_scope))
        if domain_mode == "variable":
            w0_seed = alloc_fresh_const(s)
            domains[s] = list(lst) + [w0_seed]
            root_world_domains[s] = [w0_seed]
        else:
            if not lst:
                lst = [alloc_fresh_const(s)]
            domains[s] = list(lst)

    def init_new_world(br_obj: TableauBranch, nw_name: str) -> None:
        br_obj.worlds.append(nw_name)
        br_obj.epistemic_edges.add((nw_name, nw_name))
        for ag in agents:
            br_obj.agent_epistemic_edges.setdefault(ag, set()).add((nw_name, nw_name))
        if br_obj.world_domains is not None:
            nw_smap: Dict[str, List[Const]] = {}
            for s in list(br_obj.domains.keys()):
                nw_seed = alloc_fresh_const(s)
                br_obj.domains[s].append(nw_seed)
                nw_smap[s] = [nw_seed]
            br_obj.world_domains[nw_name] = nw_smap
        for gfc in list(br_obj.globally_false_conds):
            br_obj.add_node(SignedNode(nw_name, False, gfc))

    root = TableauBranch(
        nodes=[],
        node_set=set(),
        worlds=["w0"],
        domains=domains,
        epistemic_edges={("w0", "w0")},
        deontic_edges=set(),
        speaker_edges={sp: set() for sp in speakers},
        agent_epistemic_edges={ag: {("w0", "w0")} for ag in agents},
        world_domains=(
            {"w0": {s: list(cs) for s, cs in root_world_domains.items()}}
            if domain_mode == "variable"
            else None
        ),
    )
    for sign, fm in initial_signed:
        root.add_node(SignedNode("w0", sign, fm))

    open_branches: List[TableauBranch] = [root]
    world_counter = 0
    steps = 0
    dropped_open_branch = False

    while open_branches and steps < max_steps:
        steps += 1
        if _step_counter is not None:
            _step_counter[0] += 1
        br = open_branches[-1]
        if br.closed:
            open_branches.pop()
            continue

        progressed = False

        # Priority 1: Non-branching α-rules & Negation
        for node in list(br.nodes):
            if node in br.expanded_once:
                continue
            w, sg, fm = node.world, node.sign, node.formula
            if isinstance(fm, Not):
                br.expanded_once.add(node)
                br.add_node(SignedNode(w, not sg, fm.sub))
                progressed = True
                break
            if isinstance(fm, And) and sg is True:
                br.expanded_once.add(node)
                br.add_node(SignedNode(w, True, fm.left))
                br.add_node(SignedNode(w, True, fm.right))
                progressed = True
                break
            if isinstance(fm, Or) and sg is False:
                br.expanded_once.add(node)
                br.add_node(SignedNode(w, False, fm.left))
                br.add_node(SignedNode(w, False, fm.right))
                progressed = True
                break
            if isinstance(fm, Implies) and sg is False:
                br.expanded_once.add(node)
                br.add_node(SignedNode(w, True, fm.antecedent))
                br.add_node(SignedNode(w, False, fm.consequent))
                progressed = True
                break

        if progressed:
            if br.closed:
                open_branches.pop()
            continue

        # Priority 2a: Deterministic β unit-propagation (closed_kids >= 1, including Horn conjunction antecedents!)
        branched = False
        beta_candidates: List[Tuple[int, SignedNode, Tuple[SignedNode, SignedNode]]] = []
        for node in list(br.nodes):
            if node in br.expanded_once:
                continue
            w, sg, fm = node.world, node.sign, node.formula
            split_pair: Optional[Tuple[SignedNode, SignedNode]] = None
            if isinstance(fm, And) and sg is False:
                split_pair = (SignedNode(w, False, fm.left), SignedNode(w, False, fm.right))
            elif isinstance(fm, Or) and sg is True:
                split_pair = (SignedNode(w, True, fm.left), SignedNode(w, True, fm.right))
            elif isinstance(fm, Implies) and sg is True:
                split_pair = (SignedNode(w, False, fm.antecedent), SignedNode(w, True, fm.consequent))

            if split_pair is not None:
                c0, c1 = split_pair
                closed_kids = int(_node_immediately_refuted(br, c0)) + int(_node_immediately_refuted(br, c1))
                beta_candidates.append((closed_kids, node, split_pair))
                if closed_kids == 2:
                    break

        if beta_candidates:
            beta_candidates.sort(key=lambda item: -item[0])
            closed_kids, chosen_node, chosen_pair = beta_candidates[0]
            if closed_kids >= 1:
                br.expanded_once.add(chosen_node)
                if closed_kids == 2:
                    open_branches.pop()
                else:
                    c0, c1 = chosen_pair
                    surviving = c1 if _node_immediately_refuted(br, c0) else c0
                    br.add_node(surviving)
                    if br.closed:
                        open_branches.pop()
                branched = True

        if branched:
            continue

        # Priority 3: Quantifier δ-rules (T Exists, F ForAll) -> Fresh Witness Constant
        for node in list(br.nodes):
            if node in br.expanded_once:
                continue
            w, sg, fm = node.world, node.sign, node.formula
            if (isinstance(fm, Exists) and sg is True) or (isinstance(fm, ForAll) and sg is False):
                sort_dom = br.domains.setdefault(fm.sort, [])
                # An asserted instance in the quantifier's own domain already
                # witnesses this signed delta; reserve fresh names for unmet ones.
                local = sort_dom if br.world_domains is None else br.world_domains[w].get(fm.sort, ())
                if any(SignedNode(w, sg, subst_formula(fm.body, fm.var, c)) in br.node_set for c in local):
                    br.expanded_once.add(node)
                    continue
                # Budget counts genuinely synthesized δ-witnesses on this branch (fixes L0-03 existing constants crowding out fresh cap)
                init_count = len(sorts_map.get(fm.sort, set())) or 1
                if (len(sort_dom) - init_count) >= max_fresh_per_sort:
                    continue
                br.expanded_once.add(node)
                witness = alloc_fresh_const(fm.sort)
                sort_dom.append(witness)
                if br.world_domains is not None:
                    br.world_domains.setdefault(w, {}).setdefault(fm.sort, []).append(witness)
                br.add_node(SignedNode(w, sg, subst_formula(fm.body, fm.var, witness)))
                progressed = True
                break

        if progressed:
            if br.closed:
                open_branches.pop()
            continue

        # Priority 4: Modal / Attribution δ-rules (Create accessible world)
        # - (w, T, ◇B) or (w, F, □B) -> new epistemic world v with (w,v) & (v,v)
        # - (w, T, P(B)) or (w, F, O(B)) -> new deontic world v with (w,v)
        # - (w, F, Says(s, B)) -> new speaker world v with (w,v) in speaker_edges[s] & (v, F, B)
        # - Deontic seriality: if (w, T, O(B)) exists and w has NO deontic successor yet, create one!
        for node in list(br.nodes):
            w, sg, fm = node.world, node.sign, node.formula
            if isinstance(fm, ModalOp) and node not in br.expanded_once:
                is_ep_dia = (fm.kind == ModalKind.EPISTEMIC_POSSIBLE and sg is True) or (
                    fm.kind == ModalKind.EPISTEMIC_NECESSARY and sg is False
                )
                is_de_dia = (fm.kind == ModalKind.DEONTIC_PERMITTED and sg is True) or (
                    fm.kind == ModalKind.DEONTIC_OBLIGATORY and sg is False
                )
                if is_ep_dia or is_de_dia:
                    if len(br.worlds) >= max_worlds:
                        continue
                    br.expanded_once.add(node)
                    world_counter += 1
                    nw = f"w{world_counter}"
                    init_new_world(br, nw)
                    target_sign = True if sg is True else False
                    if is_ep_dia:
                        br.epistemic_edges.add((w, nw))
                        _close_epistemic_edges(br.epistemic_edges, br.worlds, epistemic_system)
                    else:
                        br.deontic_edges.add((w, nw))
                    br.add_node(SignedNode(nw, target_sign, fm.body))
                    progressed = True
                    break

                # Seriality KD for Deontic Box ((T, O(B)) or its dual (F, P(B))): every world has >=1 ideal world!
                if (fm.kind == ModalKind.DEONTIC_OBLIGATORY and sg is True) or (
                    fm.kind == ModalKind.DEONTIC_PERMITTED and sg is False
                ):
                    if not any(u == w for u, _ in br.deontic_edges):
                        if len(br.worlds) >= max_worlds:
                            continue
                        world_counter += 1
                        nw = f"w{world_counter}"
                        init_new_world(br, nw)
                        br.deontic_edges.add((w, nw))
                        progressed = True
                        break

            elif isinstance(fm, Knows) and sg is False and node not in br.expanded_once:
                if len(br.worlds) >= max_worlds:
                    continue
                br.expanded_once.add(node)
                world_counter += 1
                nw = f"w{world_counter}"
                init_new_world(br, nw)
                ag_set = br.agent_epistemic_edges.setdefault(fm.agent, {(uw, uw) for uw in br.worlds})
                ag_set.add((w, nw))
                _close_epistemic_edges(ag_set, br.worlds, epistemic_system)
                br.add_node(SignedNode(nw, False, fm.body))
                progressed = True
                break

            elif isinstance(fm, Says) and node not in br.expanded_once:
                skey = _speaker_key(fm.speaker, fm.event_id)
                if sg is False:
                    if len(br.worlds) >= max_worlds:
                        continue
                    br.expanded_once.add(node)
                    world_counter += 1
                    nw = f"w{world_counter}"
                    init_new_world(br, nw)
                    br.speaker_edges.setdefault(skey, set()).add((w, nw))
                    br.add_node(SignedNode(nw, False, fm.body))
                    progressed = True
                    break
                else:
                    edges = br.speaker_edges.setdefault(skey, set())
                    if not any(u == w for u, _ in edges):
                        if len(br.worlds) >= max_worlds:
                            continue
                        world_counter += 1
                        nw = f"w{world_counter}"
                        init_new_world(br, nw)
                        edges.add((w, nw))
                        progressed = True
                        break

            elif isinstance(fm, CondObl):
                if sg is False and node not in br.expanded_once:
                    if len(br.worlds) >= max_worlds:
                        continue
                    br.expanded_once.add(node)
                    world_counter += 1
                    nw = f"w{world_counter}"
                    init_new_world(br, nw)
                    br.best_worlds_for.setdefault(nw, set()).add(fm.condition)
                    br.realized_conds.add(fm.condition)
                    br.decided_conds.add(fm.condition)
                    br.add_node(SignedNode(nw, True, fm.condition))
                    br.add_node(SignedNode(nw, False, fm.consequent))
                    progressed = True
                    break
                elif sg is True and fm.condition not in br.realized_conds:
                    # Rule D2: if condition φ is already manifestly realized at some world, Best(φ) is deterministically non-empty!
                    already_has_best = any(
                        _cond_equiv(
                            c,
                            fm.condition,
                            domain_mode=domain_mode,
                            epistemic_system=epistemic_system,
                            _depth=_cond_depth,
                        )
                        for cset in br.best_worlds_for.values()
                        for c in sorted(cset, key=repr)
                    )
                    if already_has_best:
                        br.realized_conds.add(fm.condition)
                        br.decided_conds.add(fm.condition)
                    elif any(_world_manifestly_satisfies(br, uw, fm.condition) for uw in br.worlds):
                        if len(br.worlds) >= max_worlds:
                            continue
                        br.realized_conds.add(fm.condition)
                        br.decided_conds.add(fm.condition)
                        world_counter += 1
                        nw = f"w{world_counter}"
                        init_new_world(br, nw)
                        br.best_worlds_for.setdefault(nw, set()).add(fm.condition)
                        br.add_node(SignedNode(nw, True, fm.condition))
                        progressed = True
                        break

        if progressed:
            if br.closed:
                open_branches.pop()
            continue

        # Priority 5: Universal γ-rules (T ForAll, F Exists) & Modal Box propagation
        for node in list(br.nodes):
            w, sg, fm = node.world, node.sign, node.formula
            if (isinstance(fm, ForAll) and sg is True) or (isinstance(fm, Exists) and sg is False):
                if fm.sort not in br.domains or not br.domains[fm.sort]:
                    fresh_init = alloc_fresh_const(fm.sort)
                    br.domains[fm.sort] = [fresh_init]
                    if br.world_domains is not None:
                        for uw in br.worlds:
                            uw_seed = alloc_fresh_const(fm.sort)
                            br.domains[fm.sort].append(uw_seed)
                            br.world_domains.setdefault(uw, {}).setdefault(fm.sort, [uw_seed])
                if br.world_domains is not None:
                    sort_dom = br.world_domains.setdefault(w, {}).get(fm.sort)
                    if not sort_dom:
                        w_seed = alloc_fresh_const(fm.sort)
                        br.domains[fm.sort].append(w_seed)
                        sort_dom = [w_seed]
                        br.world_domains[w][fm.sort] = sort_dom
                else:
                    sort_dom = br.domains[fm.sort]
                for c in list(sort_dom):
                    if (node, c) not in br.gamma_instantiated:
                        br.gamma_instantiated.add((node, c))
                        br.add_node(SignedNode(w, sg, subst_formula(fm.body, fm.var, c)))
                        progressed = True
                if progressed:
                    break

            elif isinstance(fm, (ModalOp, Knows, Says)):
                if isinstance(fm, ModalOp):
                    box = ModalKind.EPISTEMIC_NECESSARY if sg else ModalKind.EPISTEMIC_POSSIBLE
                    obligation = ModalKind.DEONTIC_OBLIGATORY if sg else ModalKind.DEONTIC_PERMITTED
                    if fm.kind == box:
                        edges = br.epistemic_edges
                    elif fm.kind == obligation:
                        edges = br.deontic_edges
                    else:
                        continue
                elif not sg:
                    continue
                elif isinstance(fm, Knows):
                    edges = br.agent_epistemic_edges.setdefault(fm.agent, {(uw, uw) for uw in br.worlds})
                else:
                    edges = br.speaker_edges.get(_speaker_key(fm.speaker, fm.event_id), set())
                for v in _successors(edges, w):
                    if (node, v) not in br.box_instantiated:
                        br.box_instantiated.add((node, v))
                        br.add_node(SignedNode(v, sg, fm.body))
                        progressed = True
                if progressed:
                    break

            elif isinstance(fm, CondObl) and sg is True and br.best_worlds_for:
                # Rule D4 (Arrow/Sen Choice Consistency on Total Preorders):
                # If w1 in Best(alpha) also satisfies psi where |= psi -> alpha, then any w2 in Best(psi) is in Best(alpha).
                for w1, cset1 in list(br.best_worlds_for.items()):
                    for alpha in sorted(cset1, key=repr):
                        for w2, cset2 in list(br.best_worlds_for.items()):
                            if alpha in cset2:
                                continue
                            for psi in sorted(cset2, key=repr):
                                if _cond_entails(
                                    psi,
                                    alpha,
                                    domain_mode=domain_mode,
                                    epistemic_system=epistemic_system,
                                    _depth=_cond_depth,
                                ) and _world_manifestly_satisfies(br, w1, psi):
                                    cset2.add(alpha)
                # Rule D3 (Positive CondObl propagation + LLE):
                for uw, cset in list(br.best_worlds_for.items()):
                    if (node, uw) not in br.box_instantiated and any(
                        _cond_equiv(
                            c,
                            fm.condition,
                            domain_mode=domain_mode,
                            epistemic_system=epistemic_system,
                            _depth=_cond_depth,
                        )
                        for c in sorted(cset, key=repr)
                    ):
                        br.box_instantiated.add((node, uw))
                        br.add_node(SignedNode(uw, True, fm.consequent))
                        progressed = True
                if progressed:
                    break

        if progressed:
            if br.closed:
                open_branches.pop()
            continue

        # Priority 6: Genuine guessing β-splits (closed_kids == 0) AFTER existing-domain γ/Box rules!
        if beta_candidates:
            _, chosen_node, chosen_pair = beta_candidates[0]
            open_branches.pop()
            br.expanded_once.add(chosen_node)
            b_left = br.clone()
            b_right = br.clone()
            b_left.add_node(chosen_pair[0])
            b_right.add_node(chosen_pair[1])
            if not b_right.closed:
                open_branches.append(b_right)
            if not b_left.closed:
                open_branches.append(b_left)
            continue

        # Priority 7 (Rule D2*): Constrained vacuity / non-empty Best(φ) split for undecided positive CondObl!
        undecided_cond_node: Optional[SignedNode] = None
        for node in list(br.nodes):
            if node.sign is True and isinstance(node.formula, CondObl):
                cond_f = node.formula.condition
                if cond_f in br.decided_conds or cond_f in br.globally_false_conds:
                    continue
                if any(
                    _cond_equiv(
                        c,
                        cond_f,
                        domain_mode=domain_mode,
                        epistemic_system=epistemic_system,
                        _depth=_cond_depth,
                    )
                    for cset in br.best_worlds_for.values()
                    for c in sorted(cset, key=repr)
                ):
                    br.decided_conds.add(cond_f)
                    continue
                undecided_cond_node = node
                break

        if undecided_cond_node is not None and len(br.worlds) < max_worlds:
            assert isinstance(undecided_cond_node.formula, CondObl)
            cond_f = undecided_cond_node.formula.condition
            cons_f = undecided_cond_node.formula.consequent
            open_branches.pop()
            # Left branch: condition is globally impossible across ALL worlds (present and future)
            b_vac = br.clone()
            b_vac.decided_conds.add(cond_f)
            b_vac.globally_false_conds.append(cond_f)
            for uw in list(b_vac.worlds):
                b_vac.add_node(SignedNode(uw, False, cond_f))
            # Right branch: condition is realized somewhere, so Best(cond_f) is non-empty!
            b_real = br.clone()
            b_real.decided_conds.add(cond_f)
            b_real.realized_conds.add(cond_f)
            world_counter += 1
            nw = f"w{world_counter}"
            init_new_world(b_real, nw)
            b_real.best_worlds_for.setdefault(nw, set()).add(cond_f)
            b_real.add_node(SignedNode(nw, True, cond_f))
            b_real.add_node(SignedNode(nw, True, cons_f))
            if not b_real.closed:
                open_branches.append(b_real)
            if not b_vac.closed:
                open_branches.append(b_vac)
            continue

        # Saturated open branch! Extract candidate model and verify with unified `_accept_signed_model`!
        has_co = any(_contains_cond_obl(f) for _, f in initial_signed)
        cand_model = _extract_model_from_branch(
            br,
            include_ranks=has_co,
            epistemic_system=epistemic_system,
            initial_signed=initial_signed,
        )
        if _unsat_only:
            return "UNKNOWN", None
        try:
            if _accept_signed_model(
                cand_model,
                initial_signed,
                domain_mode=domain_mode,
                epistemic_system=epistemic_system,
                _eval_budget=shared_eval_budget,
            ):
                return "SAT", cand_model

            # Fallback finite-domain search (respecting `max_worlds`)
            fm_found = _small_finite_model_search(
                initial_signed,
                domain_mode=domain_mode,
                epistemic_system=epistemic_system,
                max_worlds=max_worlds,
                _eval_budget=shared_eval_budget,
            )
        except EvalBudgetExceededError:
            return "UNKNOWN", None
        if fm_found is not None:
            return "SAT", fm_found
        open_branches.pop()
        dropped_open_branch = True

    if not open_branches and not dropped_open_branch:
        return "UNSAT", None
    if _unsat_only:
        return "UNKNOWN", None

    # Try small finite model finder before declaring UNKNOWN
    try:
        fm_found = _small_finite_model_search(
            initial_signed,
            domain_mode=domain_mode,
            epistemic_system=epistemic_system,
            max_worlds=max_worlds,
            _eval_budget=shared_eval_budget,
        )
    except EvalBudgetExceededError:
        return "UNKNOWN", None
    if fm_found is not None:
        return "SAT", fm_found
    return "UNKNOWN", None


def _has_modal_or_says(formulas: Iterable[Formula]) -> Tuple[bool, bool]:
    has_ep_or_says = False
    has_deontic = False

    def walk(f: Formula) -> None:
        nonlocal has_ep_or_says, has_deontic
        if isinstance(f, ModalOp):
            if f.kind in (ModalKind.DEONTIC_OBLIGATORY, ModalKind.DEONTIC_PERMITTED):
                has_deontic = True
            else:
                has_ep_or_says = True
            walk(f.body)
        elif isinstance(f, Says):
            has_ep_or_says = True
            walk(f.body)
        elif isinstance(f, CondObl):
            has_deontic = True
            walk(f.consequent)
            walk(f.condition)
        elif isinstance(f, Knows):
            has_ep_or_says = True
            walk(f.body)
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or, Implies)):
            walk(f.antecedent if isinstance(f, Implies) else f.left)
            walk(f.consequent if isinstance(f, Implies) else f.right)
        elif isinstance(f, (ForAll, Exists)):
            walk(f.body)

    for fm in formulas:
        walk(fm)
    return (has_ep_or_says or has_deontic), has_deontic


def _small_finite_model_search(
    initial_signed: Sequence[Tuple[bool, Formula]],
    max_domain_size: int = 2,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    max_worlds: int = 10,
    _eval_budget: Optional[List[int]] = None,
) -> Optional[Countermodel]:
    """Mace4-lite bounded 1-world, 2-world & 3-world Kripke model search."""
    if max_worlds < 1:
        return None
    eval_budget = [MAX_MODEL_EVAL_STEPS] if _eval_budget is None else _eval_budget
    formulas = [f for _, f in initial_signed]
    sorts_map, speakers = collect_constants_and_sorts(formulas)
    agents = _collect_agents(formulas)
    used_names: Set[str] = {c.name for cset in sorts_map.values() for c in cset}
    pad_idx = [0]

    def fresh_pad(sort_name: str) -> Const:
        return _alloc_witness_const("__fm", sort_name, used_names, pad_idx)

    # Collect predicate signatures (predicate, arity_sorts, event_id), descending into ModalOp & Says
    pred_sigs: Set[Tuple[str, Tuple[str, ...], Optional[str]]] = set()

    def collect_preds(f: Formula, env: Dict[str, str]) -> None:
        if isinstance(f, Atom):
            arg_sorts = tuple(
                a.sort if isinstance(a, Const) else env.get(a.name, "Entity")
                for a in f.args
            )
            pred_sigs.add((f.predicate, arg_sorts, f.event_id))
        elif isinstance(f, Not):
            collect_preds(f.sub, env)
        elif isinstance(f, (ModalOp, Says, Knows)):
            collect_preds(f.body, env)
        elif isinstance(f, CondObl):
            collect_preds(f.consequent, env)
            collect_preds(f.condition, env)
        elif isinstance(f, (And, Or, Implies)):
            l = f.antecedent if isinstance(f, Implies) else f.left
            r = f.consequent if isinstance(f, Implies) else f.right
            collect_preds(l, env)
            collect_preds(r, env)
        elif isinstance(f, (ForAll, Exists)):
            e2 = dict(env)
            e2[f.var] = f.sort
            collect_preds(f.body, e2)

    for f in formulas:
        collect_preds(f, {})

    ordered_sigs = sorted(pred_sigs, key=lambda x: (x[0], x[1], 0 if x[2] is None else 1, x[2] or ""))

    def build_domains(target_sz: int) -> Dict[str, Tuple[Const, ...]]:
        doms: Dict[str, Tuple[Const, ...]] = {}
        for s, cset in sorts_map.items():
            base = sorted(cset, key=lambda c: (c.name, c.concept_scope))
            while len(base) < target_sz:
                base.append(fresh_pad(s))
            doms[s] = tuple(base)
        return doms

    def build_ground_atoms(doms: Dict[str, Tuple[Const, ...]], cap: int) -> Optional[List[Atom]]:
        est = 0
        for _, arg_sorts, _ in ordered_sigs:
            est += math.prod(len(doms.get(s, (1,))) for s in arg_sorts)
            if est > cap:
                return None
        out: List[Atom] = []
        for pred, arg_sorts, ev in ordered_sigs:
            pools = [doms[s] for s in arg_sorts]
            for tup in itertools.product(*pools):
                out.append(Atom(pred, tup, ev))
        return out if len(out) <= cap else None

    has_cond_obl = any(_contains_cond_obl(f) for f in formulas)

    # Pass 1: 1-world search incrementally from domain size 1 up to `max_domain_size` (<= 12 ground atoms)
    spk_reflexive = {sp: frozenset({("w0", "w0")}) for sp in speakers}
    ag_reflexive = {ag: frozenset({("w0", "w0")}) for ag in agents}
    rk_1w = {"w0": 0} if has_cond_obl else None
    for d1_sz in range(1, max_domain_size + 1):
        doms_1w = build_domains(d1_sz)
        ga_1w = build_ground_atoms(doms_1w, 12)
        if ga_1w is None:
            continue
        wdom_1w = {"w0": doms_1w} if domain_mode == "variable" else None
        for mask in range(1 << len(ga_1w)):
            t_atoms = frozenset(("w0", ga_1w[i]) for i in range(len(ga_1w)) if (mask >> i) & 1)
            cm = Countermodel(
                worlds=("w0",),
                root_world="w0",
                domains=doms_1w,
                epistemic_edges=frozenset({("w0", "w0")}),
                deontic_edges=frozenset({("w0", "w0")}),
                speaker_edges=spk_reflexive,
                true_atoms=t_atoms,
                world_ranks=rk_1w,
                agent_epistemic_edges=ag_reflexive,
                world_domains=wdom_1w,
            )
            if _accept_signed_model(
                cm,
                initial_signed,
                domain_mode=domain_mode,
                epistemic_system=epistemic_system,
                _eval_budget=eval_budget,
            ):
                return cm

    # Pass 2: 2-world Kripke search when modal or speaker operators are present (`2 * |GA| <= 12`)
    has_any_modal, has_deontic = _has_modal_or_says(formulas)
    if max_worlds < 2 or not has_any_modal or len(speakers) > 2 or len(agents) > 2:
        return None

    ep_templates = (
        (
            frozenset({("w0", "w0"), ("w1", "w1"), ("w0", "w1"), ("w1", "w0")}),
            frozenset({("w0", "w0"), ("w1", "w1")}),
        )
        if epistemic_system == "S5"
        else (
            frozenset({("w0", "w0"), ("w1", "w1"), ("w0", "w1")}),
            frozenset({("w0", "w0"), ("w1", "w1"), ("w0", "w1"), ("w1", "w0")}),
            frozenset({("w0", "w0"), ("w1", "w1")}),
        )
    )
    de_templates = (
        (
            frozenset({("w0", "w0"), ("w1", "w1")}),
            frozenset({("w0", "w1"), ("w1", "w1")}),
            frozenset({("w0", "w0"), ("w0", "w1"), ("w1", "w1")}),
        )
        if has_deontic
        else (frozenset({("w0", "w0"), ("w1", "w1")}),)
    )
    nonempty_2w_succs = (
        (("w0",),),
        (("w1",),),
        (("w0",), ("w1",)),
    )
    spk_edge_choices = tuple(
        frozenset([("w0", v[0]) for v in s0] + [("w1", v[0]) for v in s1])
        for s0 in nonempty_2w_succs
        for s1 in nonempty_2w_succs
    )
    spk_list = sorted(speakers, key=repr)
    spk_maps: List[Dict[SpeakerKey, FrozenSet[Tuple[str, str]]]] = [
        {spk_list[idx]: choice[idx] for idx in range(len(spk_list))}
        for choice in itertools.product(spk_edge_choices, repeat=len(spk_list))
    ]
    ag_list = sorted(agents)
    ag_maps: List[Dict[str, FrozenSet[Tuple[str, str]]]] = [
        {ag_list[idx]: choice[idx] for idx in range(len(ag_list))}
        for choice in itertools.product(ep_templates, repeat=len(ag_list))
    ]
    rank_2w_choices: Tuple[Optional[Dict[str, int]], ...] = (
        ({"w0": 0, "w1": 1}, {"w0": 1, "w1": 0}, {"w0": 0, "w1": 0})
        if has_cond_obl
        else (None,)
    )

    for dom_sz in range(1, max_domain_size + 1):
        doms_2w = build_domains(dom_sz)
        ga_2w = build_ground_atoms(doms_2w, 6)
        if ga_2w is None:
            continue
        wdom_choices: List[Optional[Dict[str, Dict[str, Tuple[Const, ...]]]]]
        if domain_mode == "variable":
            if all(len(cs) == 1 for cs in doms_2w.values()):
                wdom_choices = [{"w0": doms_2w, "w1": doms_2w}]
            else:
                wdom_choices = [
                    {"w0": {s: cs[:1] for s, cs in doms_2w.items()}, "w1": doms_2w},
                    {"w0": doms_2w, "w1": {s: cs[:1] for s, cs in doms_2w.items()}},
                    {
                        "w0": {s: cs[:1] for s, cs in doms_2w.items()},
                        "w1": {s: (cs[1:2] if len(cs) >= 2 else cs[:1]) for s, cs in doms_2w.items()},
                    },
                    {"w0": doms_2w, "w1": doms_2w},
                ]
        else:
            wdom_choices = [None]
        for ep_e in ep_templates:
            for de_e in de_templates:
                for spk_m in spk_maps:
                    for ag_m in ag_maps:
                        for rk_2w in rank_2w_choices:
                            for wd_m in wdom_choices:
                                if wd_m is None:
                                    world_atoms = [("w0", a) for a in ga_2w] + [("w1", a) for a in ga_2w]
                                else:
                                    world_atoms = [
                                        (uw, at)
                                        for uw in ("w0", "w1")
                                        for at in ga_2w
                                        if all(isinstance(arg, Const) and arg in wd_m[uw][arg.sort] for arg in at.args)
                                    ]
                                n_bits = len(world_atoms)
                                for mask in range(1 << n_bits):
                                    t_atoms = frozenset(world_atoms[i] for i in range(n_bits) if (mask >> i) & 1)
                                    cm = Countermodel(
                                        worlds=("w0", "w1"),
                                        root_world="w0",
                                        domains=doms_2w,
                                        epistemic_edges=ep_e,
                                        deontic_edges=de_e,
                                        speaker_edges=spk_m,
                                        true_atoms=t_atoms,
                                        world_ranks=rk_2w,
                                        agent_epistemic_edges=ag_m,
                                        world_domains=wd_m,
                                    )
                                    if _accept_signed_model(
                                        cm,
                                        initial_signed,
                                        domain_mode=domain_mode,
                                        epistemic_system=epistemic_system,
                                        _eval_budget=eval_budget,
                                    ):
                                        return cm

    # Pass 3: 3-world Hansson ranked preference search when `CondObl` is present (`max_worlds >= 3`, `3 * |GA| <= 12`)
    if max_worlds >= 3 and has_cond_obl and len(speakers) <= 1 and len(agents) <= 1:
        doms_3w = build_domains(1)
        ga_3w = build_ground_atoms(doms_3w, 3)
        if ga_3w is not None:
            w3 = ("w0", "w1", "w2")
            ep_3w_choices = (
                (
                    frozenset((u, v) for u in w3 for v in w3),
                    frozenset((u, u) for u in w3),
                )
                if epistemic_system == "S5"
                else (
                    frozenset((u, v) for u in w3 for v in w3),
                    frozenset({("w0", "w0"), ("w1", "w1"), ("w2", "w2"), ("w0", "w1"), ("w0", "w2")}),
                    frozenset((u, u) for u in w3),
                )
            )
            ag_3w_maps: List[Dict[str, FrozenSet[Tuple[str, str]]]] = (
                [{ag_list[0]: e3} for e3 in ep_3w_choices] if ag_list else [{}]
            )
            spk_3w_maps: List[Dict[SpeakerKey, FrozenSet[Tuple[str, str]]]] = (
                [{spk_list[0]: frozenset((u, u) for u in w3)}] if spk_list else [{}]
            )
            wdom_3w = {uw: doms_3w for uw in w3} if domain_mode == "variable" else None
            # All 27 labeled rank tuples over {0, 1, 2} cover all 13 total preorders (including tied best [1, 1, 0])!
            rank_3w_tuples = tuple(itertools.product((0, 1, 2), repeat=3))
            world_atoms_3w = [(w, a) for w in w3 for a in ga_3w]
            n_bits_3 = len(world_atoms_3w)
            for ep_3 in ep_3w_choices:
                for ag_3 in ag_3w_maps:
                    for spk_3 in spk_3w_maps:
                        for r0, r1, r2 in rank_3w_tuples:
                            rk_map = {"w0": r0, "w1": r1, "w2": r2}
                            max_r = max(r0, r1, r2)
                            best_ws = [w for w, rv in rk_map.items() if rv == max_r]
                            de_3 = frozenset((u, bw) for u in w3 for bw in best_ws)
                            for mask in range(1 << n_bits_3):
                                t_atoms = frozenset(world_atoms_3w[i] for i in range(n_bits_3) if (mask >> i) & 1)
                                cm = Countermodel(
                                    worlds=w3,
                                    root_world="w0",
                                    domains=doms_3w,
                                    epistemic_edges=ep_3,
                                    deontic_edges=de_3,
                                    speaker_edges=spk_3,
                                    true_atoms=t_atoms,
                                    world_ranks=rk_map,
                                    agent_epistemic_edges=ag_3,
                                    world_domains=wdom_3w,
                                )
                                if _accept_signed_model(
                                    cm,
                                    initial_signed,
                                    domain_mode=domain_mode,
                                    epistemic_system=epistemic_system,
                                    _eval_budget=eval_budget,
                                ):
                                    return cm
    return None


def _accept_signed_model(
    cm: Countermodel,
    initial_signed: Sequence[Tuple[bool, Formula]],
    *,
    domain_mode: str,
    epistemic_system: str,
    _eval_budget: Optional[List[int]] = None,
) -> bool:
    """Single unified SAT-exit validator enforcing full formula vocab, domain_mode & strict eval."""
    init_fms = [fm for _, fm in initial_signed]
    ok_wf, _ = verify_countermodel_well_formed(
        cm,
        epistemic_system=epistemic_system,
        formulas=init_fms,
        expected_domain_mode=domain_mode,
    )
    if not ok_wf:
        return False
    budget = [MAX_MODEL_EVAL_STEPS] if _eval_budget is None else _eval_budget
    return all(
        eval_in_model(cm, cm.root_world, fm, strict_vocabulary=True, _step_budget=budget) == sg
        for sg, fm in initial_signed
    )


def _formula_canonical_obj(f: Formula) -> Any:
    if isinstance(f, Atom):
        args_obj = [
            {"kind": "const", "name": a.name, "sort": a.sort, "scope": a.concept_scope}
            if isinstance(a, Const)
            else {"kind": "var", "name": a.name, "sort": a.sort}
            for a in f.args
        ]
        return {"op": "atom", "pred": f.predicate, "args": args_obj, "event_id": f.event_id}
    if isinstance(f, Not):
        return {"op": "not", "sub": _formula_canonical_obj(f.sub)}
    if isinstance(f, And):
        return {"op": "and", "left": _formula_canonical_obj(f.left), "right": _formula_canonical_obj(f.right)}
    if isinstance(f, Or):
        return {"op": "or", "left": _formula_canonical_obj(f.left), "right": _formula_canonical_obj(f.right)}
    if isinstance(f, Implies):
        return {"op": "implies", "ant": _formula_canonical_obj(f.antecedent), "con": _formula_canonical_obj(f.consequent)}
    if isinstance(f, ForAll):
        return {"op": "forall", "var": f.var, "sort": f.sort, "body": _formula_canonical_obj(f.body)}
    if isinstance(f, Exists):
        return {"op": "exists", "var": f.var, "sort": f.sort, "body": _formula_canonical_obj(f.body)}
    return {"op": type(f).__name__}


def compute_signed_query_sha256(
    query_kind: str,
    initial_signed: Sequence[Tuple[bool, Formula]],
    domain_mode: str = "constant",
    epistemic_system: str = "T",
) -> str:
    payload = {
        "format": "logos-proof/v1",
        "query_kind": query_kind,
        "domain_mode": domain_mode,
        "epistemic_system": epistemic_system,
        "signed_formulas": [
            {"sign": bool(sg), "formula": _formula_canonical_obj(fm)}
            for sg, fm in initial_signed
        ],
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _is_narrow_fol_formula(f: Formula) -> Tuple[bool, bool]:
    """Returns `(in_fragment, has_quantifier)` for propositional + classical FO fragment."""
    if isinstance(f, Atom):
        return True, False
    if isinstance(f, Not):
        return _is_narrow_fol_formula(f.sub)
    if isinstance(f, (And, Or)):
        ok_l, q_l = _is_narrow_fol_formula(f.left)
        ok_r, q_r = _is_narrow_fol_formula(f.right)
        return ok_l and ok_r, q_l or q_r
    if isinstance(f, Implies):
        ok_a, q_a = _is_narrow_fol_formula(f.antecedent)
        ok_c, q_c = _is_narrow_fol_formula(f.consequent)
        return ok_a and ok_c, q_a or q_c
    if isinstance(f, (ForAll, Exists)):
        ok_b, _ = _is_narrow_fol_formula(f.body)
        return ok_b, True
    return False, False


def _collect_consts_in_formula(f: Formula, out: Set[Const]) -> None:
    if isinstance(f, Atom):
        for a in f.args:
            if isinstance(a, Const):
                out.add(a)
    elif isinstance(f, Not):
        _collect_consts_in_formula(f.sub, out)
    elif isinstance(f, (And, Or)):
        _collect_consts_in_formula(f.left, out)
        _collect_consts_in_formula(f.right, out)
    elif isinstance(f, Implies):
        _collect_consts_in_formula(f.antecedent, out)
        _collect_consts_in_formula(f.consequent, out)
    elif isinstance(f, (ForAll, Exists)):
        _collect_consts_in_formula(f.body, out)


def _build_narrow_fol_closure_proof(
    query_kind: str,
    initial_signed: Sequence[Tuple[bool, Formula]],
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    max_depth: Optional[int] = None,
    max_fresh_per_sort: int = 4,
    max_total_steps: Optional[int] = None,
) -> Optional[TableauClosureProof]:
    """Constructs a bounded explicit full-branch closure proof tree for propositional & classical FO queries."""
    n_roots = len(initial_signed)
    # Must never exceed `proofcheck.py` independent verification ceiling (`depth <= 256`)
    eff_depth = min(256, max(64, n_roots * 4)) if max_depth is None else min(256, max_depth)
    eff_steps = max(2048, n_roots * 32) if max_total_steps is None else max_total_steps
    if domain_mode != "constant" or not initial_signed or eff_steps <= 0 or eff_depth <= 0:
        return None
    has_quant = False
    for _, fm in initial_signed:
        ok_frag, q_flag = _is_narrow_fol_formula(fm)
        if not ok_frag:
            return None
        has_quant = has_quant or q_flag

    root_nodes = tuple(
        ProofSignedFormula(node_id=idx, world="w0", sign=sg, formula=fm)
        for idx, (sg, fm) in enumerate(initial_signed)
    )
    next_id = [n_roots]
    fresh_seq = [0]
    fast_budget = min(max(64, n_roots * 8), eff_steps)
    steps_remaining = [fast_budget]

    all_seen_consts: Set[Const] = set()
    for _, fm in initial_signed:
        _collect_consts_in_formula(fm, all_seen_consts)

    def _init_consts_for_active(act_ids: FrozenSet[int]) -> Dict[str, List[Const]]:
        active_consts: Set[Const] = set()
        for rn in root_nodes:
            if rn.node_id in act_ids:
                _collect_consts_in_formula(rn.formula, active_consts)
        by_sort: Dict[str, List[Const]] = {}
        for c in sorted(active_consts, key=lambda x: (x.sort, x.name, x.concept_scope)):
            by_sort.setdefault(c.sort, []).append(c)
        return by_sort

    def alloc_id() -> int:
        nid = next_id[0]
        next_id[0] += 1
        return nid

    def alloc_eigen_const(sort: str, scope_nodes: Sequence[ProofSignedFormula]) -> Const:
        existing: Set[Const] = set(all_seen_consts)
        for sn in scope_nodes:
            _collect_consts_in_formula(sn.formula, existing)
        existing_names = {c.name for c in existing}
        while True:
            fresh_seq[0] += 1
            cand_name = f"_eig_{sort}_{fresh_seq[0]}"
            if len(cand_name) > 256:
                cand_name = f"_eig_{fresh_seq[0]}"
            if cand_name not in existing_names:
                return Const(cand_name, sort)

    def is_imm_refuted(sg: bool, fm: Formula, present: Set[Tuple[bool, Formula]]) -> bool:
        if (not sg, fm) in present or (sg, Not(fm)) in present:
            return True
        if isinstance(fm, Not):
            return (sg, fm.sub) in present or is_imm_refuted(not sg, fm.sub, present)
        if isinstance(fm, And) and sg is False:
            return is_imm_refuted(False, fm.left, present) and is_imm_refuted(False, fm.right, present)
        if isinstance(fm, Or) and sg is True:
            return is_imm_refuted(True, fm.left, present) and is_imm_refuted(True, fm.right, present)
        if isinstance(fm, Implies) and sg is True:
            return is_imm_refuted(False, fm.antecedent, present) and is_imm_refuted(True, fm.consequent, present)
        return False

    def find_closure_pair(nodes: Sequence[ProofSignedFormula], act_ids: FrozenSet[int]) -> Optional[ProofClose]:
        pos_map: Dict[Formula, int] = {}
        neg_map: Dict[Formula, int] = {}
        for nd in nodes:
            if nd.node_id < n_roots and nd.node_id not in act_ids:
                continue
            if nd.sign is True:
                pos_map.setdefault(nd.formula, nd.node_id)
                if nd.formula in neg_map:
                    return ProofClose(positive_id=nd.node_id, negative_id=neg_map[nd.formula])
            else:
                neg_map.setdefault(nd.formula, nd.node_id)
                if nd.formula in pos_map:
                    return ProofClose(positive_id=pos_map[nd.formula], negative_id=nd.node_id)
        return None

    def prove(
        nodes: List[ProofSignedFormula],
        act_ids: FrozenSet[int],
        expanded_once: FrozenSet[int],
        gamma_done: FrozenSet[Tuple[int, Const]],
        dom_by_sort: Dict[str, List[Const]],
        fresh_counts: Dict[str, int],
        depth: int,
    ) -> Optional[ProofStep]:
        if steps_remaining[0] <= 0:
            return None
        steps_remaining[0] -= 1

        cl = find_closure_pair(nodes, act_ids)
        if cl is not None:
            return cl
        if depth >= eff_depth:
            return None

        active_nodes = [nd for nd in nodes if nd.node_id >= n_roots or nd.node_id in act_ids]

        # 1. α-rules & Negation
        for nd in active_nodes:
            if nd.node_id in expanded_once:
                continue
            sg, fm = nd.sign, nd.formula
            rule_id: Optional[str] = None
            raw_kids: List[Tuple[bool, Formula]] = []
            if isinstance(fm, Not):
                rule_id = "NOT_T" if sg else "NOT_F"
                raw_kids = [(not sg, fm.sub)]
            elif isinstance(fm, And) and sg is True:
                rule_id = "AND_T"
                raw_kids = [(True, fm.left), (True, fm.right)]
            elif isinstance(fm, Or) and sg is False:
                rule_id = "OR_F"
                raw_kids = [(False, fm.left), (False, fm.right)]
            elif isinstance(fm, Implies) and sg is False:
                rule_id = "IMPLIES_F"
                raw_kids = [(True, fm.antecedent), (False, fm.consequent)]
            if rule_id is not None:
                d_nodes = tuple(ProofSignedFormula(alloc_id(), "w0", ksg, kfm) for ksg, kfm in raw_kids)
                sub_step = prove(
                    [*nodes, *d_nodes],
                    act_ids,
                    expanded_once | {nd.node_id},
                    gamma_done,
                    dom_by_sort,
                    fresh_counts,
                    depth + 1,
                )
                return ProofAlpha(rule_id, nd.node_id, d_nodes, sub_step) if sub_step is not None else None

        # Gather β candidates early so immediate-refutation (`imm >= 1`) runs before δ/γ expansion
        beta_list: List[Tuple[int, ProofSignedFormula, str, Tuple[bool, Formula], Tuple[bool, Formula]]] = []
        present = {(n.sign, n.formula) for n in active_nodes}
        for nd in active_nodes:
            if nd.node_id in expanded_once:
                continue
            sg, fm = nd.sign, nd.formula
            if isinstance(fm, And) and sg is False:
                lp, rp = (False, fm.left), (False, fm.right)
                r_id = "AND_F"
            elif isinstance(fm, Or) and sg is True:
                lp, rp = (True, fm.left), (True, fm.right)
                r_id = "OR_T"
            elif isinstance(fm, Implies) and sg is True:
                lp, rp = (False, fm.antecedent), (True, fm.consequent)
                r_id = "IMPLIES_T"
            else:
                continue
            imm = int(is_imm_refuted(lp[0], lp[1], present)) + int(is_imm_refuted(rp[0], rp[1], present))
            beta_list.append((imm, nd, r_id, lp, rp))
        beta_list.sort(key=lambda x: -x[0])

        # 2. Immediate-closure / unit-propagating β-rules (`imm >= 1`)
        if beta_list and beta_list[0][0] >= 1:
            _, nd, r_id, lp, rp = beta_list[0]
            l_node = ProofSignedFormula(alloc_id(), "w0", lp[0], lp[1])
            r_node = ProofSignedFormula(alloc_id(), "w0", rp[0], rp[1])
            next_exp = expanded_once | {nd.node_id}
            l_step = prove([*nodes, l_node], act_ids, next_exp, gamma_done, dom_by_sort, fresh_counts, depth + 1)
            if l_step is None:
                return None
            r_step = prove([*nodes, r_node], act_ids, next_exp, gamma_done, dom_by_sort, fresh_counts, depth + 1)
            if r_step is None:
                return None
            return ProofBeta(r_id, nd.node_id, l_node, l_step, r_node, r_step)

        # 3. δ-rules (`EXISTS_T`, `FORALL_F`) -> fresh Eigen-constant
        for nd in active_nodes:
            if nd.node_id in expanded_once:
                continue
            sg, fm = nd.sign, nd.formula
            if (isinstance(fm, Exists) and sg is True) or (isinstance(fm, ForAll) and sg is False):
                if fresh_counts.get(fm.sort, 0) >= max_fresh_per_sort:
                    continue
                r_id = "EXISTS_T" if isinstance(fm, Exists) else "FORALL_F"
                eig = alloc_eigen_const(fm.sort, nodes)
                d_nd = ProofSignedFormula(alloc_id(), "w0", sg, subst_formula(fm.body, fm.var, eig))
                next_dom = {k: list(v) for k, v in dom_by_sort.items()}
                next_dom.setdefault(fm.sort, []).append(eig)
                next_fc = dict(fresh_counts)
                next_fc[fm.sort] = next_fc.get(fm.sort, 0) + 1
                sub_step = prove(
                    [*nodes, d_nd],
                    act_ids,
                    expanded_once | {nd.node_id},
                    gamma_done,
                    next_dom,
                    next_fc,
                    depth + 1,
                )
                return ProofDelta(r_id, nd.node_id, eig, d_nd, sub_step) if sub_step is not None else None

        # 4. γ-rules (`FORALL_T`, `EXISTS_F`) -> instantiate over existing/non-empty sort constants
        for nd in active_nodes:
            sg, fm = nd.sign, nd.formula
            if (isinstance(fm, ForAll) and sg is True) or (isinstance(fm, Exists) and sg is False):
                r_id = "FORALL_T" if isinstance(fm, ForAll) else "EXISTS_F"
                s_consts = list(dom_by_sort.get(fm.sort, ()))
                if not s_consts:
                    seed_c = alloc_eigen_const(fm.sort, nodes)
                    s_consts = [seed_c]
                    dom_by_sort = {**dom_by_sort, fm.sort: [seed_c]}
                for term_c in s_consts:
                    if (nd.node_id, term_c) not in gamma_done:
                        d_nd = ProofSignedFormula(alloc_id(), "w0", sg, subst_formula(fm.body, fm.var, term_c))
                        sub_step = prove(
                            [*nodes, d_nd],
                            act_ids,
                            expanded_once,
                            gamma_done | {(nd.node_id, term_c)},
                            dom_by_sort,
                            fresh_counts,
                            depth + 1,
                        )
                        return ProofGamma(r_id, nd.node_id, term_c, d_nd, sub_step) if sub_step is not None else None

        # 5. General two-branch β-rules (`imm == 0`)
        if beta_list:
            _, nd, r_id, lp, rp = beta_list[0]
            l_node = ProofSignedFormula(alloc_id(), "w0", lp[0], lp[1])
            r_node = ProofSignedFormula(alloc_id(), "w0", rp[0], rp[1])
            next_exp = expanded_once | {nd.node_id}
            l_step = prove([*nodes, l_node], act_ids, next_exp, gamma_done, dom_by_sort, fresh_counts, depth + 1)
            if l_step is None:
                return None
            r_step = prove([*nodes, r_node], act_ids, next_exp, gamma_done, dom_by_sort, fresh_counts, depth + 1)
            if r_step is None:
                return None
            return ProofBeta(r_id, nd.node_id, l_node, l_step, r_node, r_step)

        return None

    all_ids = frozenset(rn.node_id for rn in root_nodes)
    # 1. Fast path: solves direct literal clashes & recursive Horn unit-prop β immediately
    root_step = prove(list(root_nodes), all_ids, frozenset(), frozenset(), _init_consts_for_active(all_ids), {}, 0)
    if root_step is None and eff_steps > fast_budget:
        steps_remaining[0] = eff_steps - fast_budget

        # 2. Exact equality-free FOL predicate-component decomposition (`O(N)` syntactic, 0 solver steps!):
        # Formulas with disjoint predicate vocabularies in `=`-free multi-sorted FOL are jointly UNSAT
        # iff at least one connected predicate component is UNSAT.
        def _preds_of(f: Formula, out: Set[str]) -> None:
            if isinstance(f, Atom):
                out.add(f.predicate)
            elif isinstance(f, Not):
                _preds_of(f.sub, out)
            elif isinstance(f, (And, Or)):
                _preds_of(f.left, out)
                _preds_of(f.right, out)
            elif isinstance(f, Implies):
                _preds_of(f.antecedent, out)
                _preds_of(f.consequent, out)
            elif isinstance(f, (ForAll, Exists)):
                _preds_of(f.body, out)

        parent = list(range(n_roots))

        def _find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def _union(a: int, b: int) -> None:
            ra, rb = _find(a), _find(b)
            if ra != rb:
                parent[rb] = ra

        pred_owner: Dict[str, int] = {}
        for idx, (_, fm) in enumerate(initial_signed):
            ps: Set[str] = set()
            _preds_of(fm, ps)
            for pr_name in ps:
                if pr_name in pred_owner:
                    _union(pred_owner[pr_name], idx)
                else:
                    pred_owner[pr_name] = idx

        comp_map: Dict[int, List[int]] = {}
        for idx in range(n_roots):
            comp_map.setdefault(_find(idx), []).append(idx)

        for comp_indices in sorted(comp_map.values(), key=len):
            if steps_remaining[0] <= 0 or len(comp_indices) == n_roots:
                break
            comp_ids = frozenset(root_nodes[j].node_id for j in comp_indices)
            root_step = prove(
                list(root_nodes),
                comp_ids,
                frozenset(),
                frozenset(),
                _init_consts_for_active(comp_ids),
                {},
                0,
            )
            if root_step is not None:
                break

        if root_step is None and steps_remaining[0] > 0:
            root_step = prove(list(root_nodes), all_ids, frozenset(), frozenset(), _init_consts_for_active(all_ids), {}, 0)
    if root_step is None:
        return None

    frag_name = "first-order-constant-domain" if has_quant else "propositional-or-ground-fo"
    return TableauClosureProof(
        format_version="logos-proof/v1",
        query_kind=query_kind,
        input_sha256=compute_signed_query_sha256(query_kind, initial_signed, domain_mode, epistemic_system),
        fragment=frag_name,
        domain_mode=domain_mode,
        epistemic_system=epistemic_system,
        root_nodes=root_nodes,
        root_step=root_step,
    )


# ============================================================================
# 6. Public L0 Entailment, Consistency, Ambiguity & Conservative Purification APIs
# ============================================================================

def _try_dense_linear_order_q_witness(
    initial_signed: Sequence[Tuple[bool, Formula]],
) -> Optional[InfiniteModelWitness]:
    """Exact ultrahomogeneous `(Q, <)` evaluator via `2m + 1` rational orbit representatives.

    Soundness invariant: ONLY produces positive satisfiability witnesses in the concrete
    non-empty first-order structure `(Q, <)`; NEVER claims UNSAT.
    """
    if not initial_signed:
        return None
    sorts: Set[str] = set()
    preds: Set[str] = set()
    consts: Set[Const] = set()
    valid_fragment = True
    max_q_depth = 0

    def inspect(f: Formula, bound: Set[str], qd: int) -> None:
        nonlocal valid_fragment, max_q_depth
        if not valid_fragment:
            return
        if qd > max_q_depth:
            max_q_depth = qd
        if isinstance(f, Atom):
            if f.event_id is not None or len(f.args) != 2:
                valid_fragment = False
                return
            preds.add(f.predicate)
            for a in f.args:
                sorts.add(a.sort)
                if isinstance(a, Const):
                    consts.add(a)
                elif a.name not in bound:
                    valid_fragment = False
                    return
        elif isinstance(f, Not):
            inspect(f.sub, bound, qd)
        elif isinstance(f, (And, Or, Implies)):
            l = f.antecedent if isinstance(f, Implies) else f.left
            r = f.consequent if isinstance(f, Implies) else f.right
            inspect(l, bound, qd)
            inspect(r, bound, qd)
        elif isinstance(f, (ForAll, Exists)):
            sorts.add(f.sort)
            inspect(f.body, bound | {f.var}, qd + 1)
        else:
            valid_fragment = False

    for _, fm in initial_signed:
        inspect(fm, set(), 0)
        if not valid_fragment:
            return None

    if len(sorts) != 1 or len(preds) != 1 or len(consts) > 4 or max_q_depth > 5:
        return None

    sole_sort = next(iter(sorts))
    sole_pred = next(iter(preds))
    const_list = sorted(consts, key=lambda c: (c.name, c.concept_scope))

    def eval_q(f: Formula, var_env: Dict[str, Fraction], const_env: Dict[Const, Fraction]) -> bool:
        if isinstance(f, Atom):
            a0, a1 = f.args[0], f.args[1]
            v0 = const_env[a0] if isinstance(a0, Const) else var_env[a0.name]
            v1 = const_env[a1] if isinstance(a1, Const) else var_env[a1.name]
            return v0 < v1
        if isinstance(f, Not):
            return not eval_q(f.sub, var_env, const_env)
        if isinstance(f, And):
            return eval_q(f.left, var_env, const_env) and eval_q(f.right, var_env, const_env)
        if isinstance(f, Or):
            return eval_q(f.left, var_env, const_env) or eval_q(f.right, var_env, const_env)
        if isinstance(f, Implies):
            return (not eval_q(f.antecedent, var_env, const_env)) or eval_q(f.consequent, var_env, const_env)
        if isinstance(f, (ForAll, Exists)):
            active = sorted(set(const_env.values()) | set(var_env.values()))
            if not active:
                reps = [Fraction(0)]
            else:
                reps = [active[0] - 1]
                for idx, val in enumerate(active):
                    reps.append(val)
                    if idx + 1 < len(active):
                        reps.append((val + active[idx + 1]) / 2)
                reps.append(active[-1] + 1)
            if isinstance(f, ForAll):
                for pt in reps:
                    nxt_env = dict(var_env)
                    nxt_env[f.var] = pt
                    if not eval_q(f.body, nxt_env, const_env):
                        return False
                return True
            else:
                for pt in reps:
                    nxt_env = dict(var_env)
                    nxt_env[f.var] = pt
                    if eval_q(f.body, nxt_env, const_env):
                        return True
                return False
        raise TypeError(f"Unexpected node in DLO evaluator: {type(f)}")

    pool = tuple(Fraction(i) for i in range(max(1, len(const_list))))
    for tup in itertools.product(pool, repeat=len(const_list)):
        c_env = {const_list[i]: tup[i] for i in range(len(const_list))}
        if all(eval_q(fm, {}, c_env) == sg for sg, fm in initial_signed):
            return InfiniteModelWitness(
                carrier="Q_dense_linear_order",
                sort=sole_sort,
                binary_relation=sole_pred,
                constant_assignment={c: str(c_env[c]) for c in const_list},
            )
    return None


def _require_bool(name: str, value: bool) -> None:
    if type(value) is not bool:
        raise ValueError(f"`{name}` must be a bool")


def check_consistency(
    premises: Sequence[Formula],
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    allow_infinite_model: bool = False,
) -> EvaluationReceipt:
    _require_bool("allow_infinite_model", allow_infinite_model)
    ok_in, err_in = _validate_closed_well_sorted_formulas(premises)
    if not ok_in:
        return EvaluationReceipt(
            ParseStatus.INVALID_INPUT,
            QueryVerdict.UNDETERMINED,
            False,
            None,
            notes=(err_in,),
        )
    init_signed = [(True, p) for p in premises]
    status, cm = _solve_signed_tableau(
        init_signed,
        domain_mode=domain_mode,
        epistemic_system=epistemic_system,
    )
    if status == "UNSAT":
        pcert = _build_narrow_fol_closure_proof(
            "CONSISTENCY_UNSAT",
            init_signed,
            domain_mode=domain_mode,
            epistemic_system=epistemic_system,
        )
        return EvaluationReceipt(
            ParseStatus.RESOLVED,
            QueryVerdict.INCONSISTENT,
            True,
            None,
            proof_certificate=pcert,
        )
    if status == "SAT":
        return EvaluationReceipt(ParseStatus.RESOLVED, QueryVerdict.CONSISTENT, False, cm)
    if allow_infinite_model and domain_mode == "constant":
        inf_w = _try_dense_linear_order_q_witness(init_signed)
        if inf_w is not None:
            return EvaluationReceipt(
                ParseStatus.RESOLVED,
                QueryVerdict.CONSISTENT,
                False,
                None,
                notes=("有界搜索未找到有限模型，但已在有理稠密无端线性序 (Q, <) 上通过精确超齐性无穷模型验证。",),
                infinite_model=inf_w,
            )
    return EvaluationReceipt(ParseStatus.RESOLVED, QueryVerdict.UNDETERMINED, False, None)


def check_entailment(
    premises: Sequence[Formula],
    conclusion: Formula,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    allow_infinite_model: bool = False,
) -> EvaluationReceipt:
    """Checks Γ |= conclusion with strict three-valued pre-check for premise consistency (fixes L0-06)."""
    _require_bool("allow_infinite_model", allow_infinite_model)
    ok_in, err_in = _validate_closed_well_sorted_formulas([*premises, conclusion])
    if not ok_in:
        return EvaluationReceipt(
            ParseStatus.INVALID_INPUT,
            QueryVerdict.UNDETERMINED,
            False,
            None,
            notes=(err_in,),
        )
    cons = check_consistency(
        premises,
        domain_mode=domain_mode,
        epistemic_system=epistemic_system,
        allow_infinite_model=allow_infinite_model,
    )
    if cons.verdict == QueryVerdict.INCONSISTENT:
        return EvaluationReceipt(
            ParseStatus.RESOLVED,
            QueryVerdict.INCONSISTENT,
            True,
            None,
            notes=("前提集合自身已自相矛盾（避免爆炸原理伪造蕴含），已单独标记为 INCONSISTENT。",),
            proof_certificate=cons.proof_certificate,
        )
    if cons.verdict == QueryVerdict.UNDETERMINED:
        return EvaluationReceipt(
            ParseStatus.RESOLVED,
            QueryVerdict.UNDETERMINED,
            False,
            None,
            notes=("前提集合可满足性超出有界搜索上限，拒绝在未确认前提自洽时输出 ENTAILED 或 REFUTED。",),
        )

    # Test Γ ∪ {¬conclusion}
    neg_query_signed = [(True, p) for p in premises] + [(False, conclusion)]
    ent_status, counter_ent = _solve_signed_tableau(
        neg_query_signed,
        domain_mode=domain_mode,
        epistemic_system=epistemic_system,
    )
    can_certify_finite = (not premises) or (cons.countermodel is not None)
    if ent_status == "UNSAT":
        pcert = (
            _build_narrow_fol_closure_proof(
                "ENTAILMENT_NEG_CONCLUSION_UNSAT",
                neg_query_signed,
                domain_mode=domain_mode,
                epistemic_system=epistemic_system,
            )
            if can_certify_finite
            else None
        )
        return EvaluationReceipt(
            ParseStatus.RESOLVED,
            QueryVerdict.ENTAILED,
            True,
            None,
            proof_certificate=pcert,
            premise_sat_witness=cons.countermodel,
        )

    # Check if Γ entails ¬conclusion (i.e. target is REFUTED!)
    pos_query_signed = [(True, p) for p in premises] + [(True, conclusion)]
    ref_status, _ = _solve_signed_tableau(
        pos_query_signed,
        domain_mode=domain_mode,
        epistemic_system=epistemic_system,
    )
    if ref_status == "UNSAT":
        pcert = (
            _build_narrow_fol_closure_proof(
                "REFUTATION_POS_CONCLUSION_UNSAT",
                pos_query_signed,
                domain_mode=domain_mode,
                epistemic_system=epistemic_system,
            )
            if can_certify_finite
            else None
        )
        return EvaluationReceipt(
            ParseStatus.RESOLVED,
            QueryVerdict.REFUTED,
            True,
            counter_ent,
            notes=("前提严格推出结论之否定（结论被直接反驳）。",),
            proof_certificate=pcert,
            premise_sat_witness=cons.countermodel,
        )

    pos_has_model = ref_status == "SAT" or (
        allow_infinite_model and domain_mode == "constant" and _try_dense_linear_order_q_witness(pos_query_signed) is not None
    )
    if ent_status == "SAT" and pos_has_model:
        return EvaluationReceipt(ParseStatus.RESOLVED, QueryVerdict.NOT_ENTAILED, False, counter_ent)
    if allow_infinite_model and domain_mode == "constant" and pos_has_model:
        inf_ce = _try_dense_linear_order_q_witness(neg_query_signed)
        if inf_ce is not None:
            return EvaluationReceipt(
                ParseStatus.RESOLVED,
                QueryVerdict.NOT_ENTAILED,
                False,
                None,
                notes=("已在有理稠密无端线性序 (Q, <) 上找到满足前提且令结论为假的无穷反模型。",),
                infinite_model=inf_ce,
            )
    return EvaluationReceipt(ParseStatus.RESOLVED, QueryVerdict.UNDETERMINED, False, None)


@dataclass(frozen=True)
class UnsatCoreReport:
    indices: Tuple[int, ...]
    minimality_status: str  # "CERTIFIED_SUBSET_MINIMAL" | "REDUCED_UNPROVEN_MINIMAL"
    unsat_proof: Optional[TableauClosureProof]
    deletion_models: Dict[int, Countermodel]


def extract_unsat_core_report(
    premises: Sequence[Formula],
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
) -> Optional[UnsatCoreReport]:
    """Extracts an unsatisfiable index core while explicitly separating proven minimality from unknown deletions."""
    if not premises:
        return None
    base_rec = check_consistency(premises, domain_mode=domain_mode, epistemic_system=epistemic_system)
    if base_rec.verdict != QueryVerdict.INCONSISTENT:
        return None

    active_indices = list(range(len(premises)))
    active_proof = base_rec.proof_certificate
    for candidate_idx in list(active_indices):
        trial = [i for i in active_indices if i != candidate_idx]
        if not trial:
            continue
        t_rec = check_consistency(
            [premises[i] for i in trial],
            domain_mode=domain_mode,
            epistemic_system=epistemic_system,
        )
        if t_rec.verdict == QueryVerdict.INCONSISTENT:
            active_indices = trial
            active_proof = t_rec.proof_certificate

    del_models: Dict[int, Countermodel] = {}
    all_deletions_sat = True
    for kept_idx in active_indices:
        sub = [premises[i] for i in active_indices if i != kept_idx]
        if sub:
            sub_rec = check_consistency(sub, domain_mode=domain_mode, epistemic_system=epistemic_system)
            if sub_rec.verdict == QueryVerdict.CONSISTENT and sub_rec.countermodel is not None:
                del_models[kept_idx] = sub_rec.countermodel
            else:
                all_deletions_sat = False

    return UnsatCoreReport(
        indices=tuple(active_indices),
        minimality_status="CERTIFIED_SUBSET_MINIMAL" if all_deletions_sat else "REDUCED_UNPROVEN_MINIMAL",
        unsat_proof=active_proof,
        deletion_models=del_models,
    )


def extract_minimal_unsat_core(
    premises: Sequence[Formula],
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    strict_semantic_minimal: bool = True,
) -> Optional[Tuple[int, ...]]:
    """Extracts a deletion-verified subset-minimal unsatisfiable index core (`strict_semantic_minimal=True` by default)."""
    _require_bool("strict_semantic_minimal", strict_semantic_minimal)
    rep = extract_unsat_core_report(premises, domain_mode=domain_mode, epistemic_system=epistemic_system)
    if rep is None:
        return None
    if strict_semantic_minimal and rep.minimality_status != "CERTIFIED_SUBSET_MINIMAL":
        return None
    return rep.indices


def check_entailment_ambiguous(
    ambiguous_premises: Sequence[AmbiguousClaim],
    conclusion_readings: Sequence[Formula],
) -> EvaluationReceipt:
    """Evaluates entailment/consistency across all preserved joint readings.

    Only reports INCONSISTENT or ENTAILED when ALL viable readings agree; otherwise
    preserves the disagreement as AMBIGUOUS_CONTINGENT.
    """
    reading_lists = [ac.readings for ac in ambiguous_premises]
    if any(len(r) == 0 for r in reading_lists) or len(conclusion_readings) == 0:
        return EvaluationReceipt(ParseStatus.INVALID_INPUT, QueryVerdict.UNDETERMINED, False)

    is_ambig = any(len(r) > 1 for r in reading_lists) or len(conclusion_readings) > 1
    p_status = ParseStatus.AMBIGUOUS if is_ambig else ParseStatus.RESOLVED

    consistent_combos: List[Tuple[Tuple[Formula, ...], Formula, QueryVerdict, Optional[Countermodel]]] = []
    for prem_combo in itertools.product(*reading_lists):
        for conc in conclusion_readings:
            rec = check_entailment(prem_combo, conc)
            if rec.parse_status == ParseStatus.INVALID_INPUT:
                return rec
            if rec.verdict != QueryVerdict.INCONSISTENT:
                consistent_combos.append((prem_combo, conc, rec.verdict, rec.countermodel))

    if not consistent_combos:
        return EvaluationReceipt(
            p_status,
            QueryVerdict.INCONSISTENT,
            True,
            notes=("全部候选读法组合均导致矛盾（确定性冲突）。",),
        )

    verdicts = {v for _, _, v, _ in consistent_combos}
    if QueryVerdict.UNDETERMINED in verdicts:
        return EvaluationReceipt(
            p_status,
            QueryVerdict.UNDETERMINED,
            False,
            notes=("至少一个候选读法触及有界推理上限（UNDETERMINED），拒绝伪造确定性一致或歧义结论。",),
        )
    if len(verdicts) == 1:
        sole_v = next(iter(verdicts))
        sample_cm = next((cm for _, _, _, cm in consistent_combos if cm is not None), None)
        return EvaluationReceipt(p_status, sole_v, sole_v in (QueryVerdict.ENTAILED, QueryVerdict.REFUTED), sample_cm)

    sample_cm = next((cm for _, _, _, cm in consistent_combos if cm is not None), None)
    return EvaluationReceipt(
        ParseStatus.AMBIGUOUS,
        QueryVerdict.AMBIGUOUS_CONTINGENT,
        False,
        sample_cm,
        notes=(f"不同合法读法给出不同推理结论：{sorted(v.value for v in verdicts)}，禁止强行单一消歧。",),
    )


def _fold_balanced(items: Sequence[Formula], ctor: Callable[[Formula, Formula], Formula] = Or) -> Formula:
    n = len(items)
    return items[0] if n == 1 else ctor(_fold_balanced(items[: n // 2], ctor), _fold_balanced(items[n // 2 :], ctor))


def _expand_countermodel_to_vocab(
    cm: Countermodel,
    formulas: Sequence[Formula],
    *,
    epistemic_system: str = "T",
) -> Countermodel:
    """Conservatively expands a branch countermodel to cover the full vocabulary of `formulas`."""
    req_spks, req_ags, req_consts, req_sorts, _ = _collect_formula_vocab(formulas)
    new_domains: Dict[str, List[Const]] = {s: list(cs) for s, cs in cm.domains.items()}
    used_names: Set[str] = {c.name for cs in new_domains.values() for c in cs} | {c.name for c in req_consts}
    added: Dict[str, List[Const]] = {}
    fresh_seq = [0]

    for c in sorted(req_consts, key=lambda x: (x.sort, x.name, x.concept_scope)):
        dom_lst = new_domains.setdefault(c.sort, [])
        if c not in dom_lst:
            dom_lst.append(c)
            added.setdefault(c.sort, []).append(c)
    for sname in sorted(req_sorts):
        dom_lst = new_domains.setdefault(sname, [])
        if not dom_lst:
            w_c = _alloc_witness_const("__eig", sname, used_names, fresh_seq)
            dom_lst.append(w_c)
            added.setdefault(sname, []).append(w_c)

    new_wdom = (
        {
            w: {
                s: tuple([*smap[s], *(ec for ec in added.get(s, ()) if ec not in smap[s])])
                if s in smap
                else tuple(full_cs)
                for s, full_cs in new_domains.items()
            }
            for w, smap in cm.world_domains.items()
        }
        if cm.world_domains is not None
        else None
    )
    self_loops = frozenset((w, w) for w in cm.worlds)
    new_ag = dict(cm.agent_epistemic_edges)
    for ag in req_ags - set(new_ag):
        ec = set(self_loops)
        _close_epistemic_edges(ec, list(cm.worlds), epistemic_system)
        new_ag[ag] = frozenset(ec)
    return replace(
        cm,
        domains={s: tuple(cs) for s, cs in new_domains.items()},
        speaker_edges={**{sk: self_loops for sk in req_spks}, **cm.speaker_edges},
        world_ranks=dict(cm.world_ranks) if cm.world_ranks is not None else None,
        agent_epistemic_edges=new_ag,
        world_domains=new_wdom,
    )


def evaluate_purification_conservativity(
    source_readings: Sequence[Formula],
    purified_readings: Sequence[Formula],
) -> Tuple[str, Optional[Countermodel], str]:
    """Three-valued conservative purification check returning `ENTAILED|OVERCOMMITTED|INCONSISTENT_SOURCE|UNDETERMINED|INVALID`."""
    return _purification_details(source_readings, purified_readings)[:3]


def _purification_details(
    source_readings: Sequence[Formula],
    purified_readings: Sequence[Formula],
) -> Tuple[str, Optional[Countermodel], str, Optional[int], Tuple[int, ...]]:
    """Include the offending position and every source position verified by replay."""
    if not source_readings or not purified_readings:
        return "INVALID", None, "源表示或提纯表示为空。", None, ()

    all_fms = [*source_readings, *purified_readings]
    ok_in, err_in = _validate_closed_well_sorted_formulas(all_fms)
    if not ok_in:
        return "INVALID", None, f"提纯输入公式不合法：{err_in}", None, ()

    disj_purified = _fold_balanced(purified_readings, Or)
    entailed_count = inconsistent_count = 0
    saw_undetermined = saw_budget_witness = False
    first_over_idx: Optional[int] = None

    def _over(chosen_idx: int, witness: Optional[Countermodel], true_indices: Tuple[int, ...] = (), suffix: str = ""):
        bad_s = source_readings[chosen_idx]
        msg = f"提纯过度承诺（Models(S) ⊈ Models(A)）：源读法 #{chosen_idx} `{bad_s}` 不能推出提纯结果 `{disj_purified}`{suffix}。"
        return "OVERCOMMITTED", witness, msg, chosen_idx, true_indices

    def _replay(cand_cm: Optional[Countermodel], preferred_idx: int):
        nonlocal saw_budget_witness
        if cand_cm is None:
            return None
        cm_ext = _expand_countermodel_to_vocab(cand_cm, all_fms)
        if not verify_countermodel_well_formed(cm_ext, formulas=all_fms)[0]:
            return None
        try:
            src_vals = [eval_in_model(cm_ext, cm_ext.root_world, sf, strict_vocabulary=True) for sf in source_readings]
            pur_vals = [eval_in_model(cm_ext, cm_ext.root_world, pf, strict_vocabulary=True) for pf in purified_readings]
        except EvalBudgetExceededError:
            saw_budget_witness = True
            return None
        true_indices = tuple(i for i, val in enumerate(src_vals) if val)
        if not true_indices or any(pur_vals):
            return None
        chosen_idx = preferred_idx if preferred_idx in true_indices else true_indices[0]
        return _over(chosen_idx, cm_ext, true_indices)

    for idx, s in enumerate(source_readings):
        rec = check_entailment([s], disj_purified)
        if rec.verdict in (QueryVerdict.NOT_ENTAILED, QueryVerdict.REFUTED):
            if first_over_idx is None:
                first_over_idx = idx
            replayed = _replay(rec.countermodel, idx)
            if replayed is not None:
                return replayed
        elif rec.verdict == QueryVerdict.ENTAILED:
            entailed_count += 1
        elif rec.verdict == QueryVerdict.INCONSISTENT:
            inconsistent_count += 1
        else:
            saw_undetermined = True

    if first_over_idx is not None:
        rec_union = check_entailment([_fold_balanced(source_readings, Or)], disj_purified)
        replayed_union = _replay(rec_union.countermodel, first_over_idx)
        if replayed_union is not None:
            return replayed_union
        suffix = (
            "（完整输入反模型回放超出求值步数上限，已省略未完整回放的见证）"
            if saw_budget_witness or rec_union.verdict == QueryVerdict.UNDETERMINED
            else "（未能构造覆盖完整输入签名的有限反模型，已省略欠完整见证）"
        )
        return _over(first_over_idx, None, suffix=suffix)

    if saw_undetermined:
        return "UNDETERMINED", None, f"提纯保守性核验触及搜索界限（UNDETERMINED）：拒绝无证明放行 `{disj_purified}`。", None, ()
    if entailed_count == 0 and inconsistent_count == len(source_readings):
        return "INCONSISTENT_SOURCE", None, f"源读法集合全体不可满足（INCONSISTENT）：拒绝在无自洽源前提下放行 `{disj_purified}`。", None, ()
    return "ENTAILED", None, "保守性核验通过：提纯未引入原文不支持的断言。", None, ()


def check_conservative_purification(
    source_readings: Sequence[Formula],
    purified_readings: Sequence[Formula],
) -> Tuple[bool, Optional[Countermodel], str]:
    """Verifies Models(Source) ⊆ Models(Purified): purified form must NOT add unsupported commitments!"""
    status, cm, msg = evaluate_purification_conservativity(source_readings, purified_readings)
    return status == "ENTAILED", cm, msg


# ============================================================================
# 7. Brewka (1989) Stratified Preferred Subtheories (Defeasible / Supervaluation)
# ============================================================================

@dataclass(frozen=True)
class DefeasibleConstraint:
    """Ranked constraint (`stratum=0` for inviolable hard core; `stratum>=1` for defeasible defaults)."""
    rule_id: str
    formula: Formula
    stratum: int = 1


@dataclass(frozen=True)
class DefeasibleTheoryReport:
    parse_status: ParseStatus
    hard_core_status: str
    preferred_extensions: Tuple[Tuple[str, ...], ...]
    skeptical_verdict: QueryVerdict
    credulously_entailed: Optional[bool]
    extension_verdicts: Tuple[QueryVerdict, ...] = ()
    notes: Tuple[str, ...] = ()


def evaluate_defeasible_theory(
    rules: Sequence[DefeasibleConstraint],
    query: Optional[Formula] = None,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
    max_stratum_width: int = 12,
    max_extensions: int = 64,
) -> DefeasibleTheoryReport:
    """Computes Brewka (1989) lexicographic subset-maximal consistent subtheories.

    Strictly three-valued: any `UNDETERMINED` consistency or entailment check immediately
    propagates `UNDETERMINED` rather than silently dropping a candidate subtheory.
    """
    if isinstance(max_extensions, bool) or not isinstance(max_extensions, int) or max_extensions < 1:
        raise ValueError(f"`max_extensions` must be an integer >= 1, got {max_extensions!r}")
    def invalid(reason: str) -> DefeasibleTheoryReport:
        return DefeasibleTheoryReport(ParseStatus.INVALID_INPUT, "INVALID_INPUT", (),
                                      QueryVerdict.UNDETERMINED, None, notes=(reason,))

    formulas = [r.formula for r in rules]
    if query is not None:
        formulas.append(query)
    ok, reason = _validate_closed_well_sorted_formulas(formulas)
    if not ok:
        return invalid(reason)
    seen_ids: Set[str] = set()
    by_stratum: Dict[int, List[DefeasibleConstraint]] = {}
    for r in rules:
        if not isinstance(r.rule_id, str) or not r.rule_id.strip() or r.rule_id in seen_ids:
            return invalid("`DefeasibleConstraint.rule_id` must be unique and non-empty.")
        if isinstance(r.stratum, bool) or not isinstance(r.stratum, int) or r.stratum < 0:
            return invalid("`DefeasibleConstraint.stratum` must be a non-negative integer.")
        seen_ids.add(r.rule_id)
        by_stratum.setdefault(r.stratum, []).append(r)

    hard_rules = by_stratum.get(0, [])
    if hard_rules:
        hard_rec = check_consistency(
            [r.formula for r in hard_rules], domain_mode=domain_mode, epistemic_system=epistemic_system
        )
        if hard_rec.verdict == QueryVerdict.INCONSISTENT:
            return DefeasibleTheoryReport(
                ParseStatus.RESOLVED,
                "INCONSISTENT",
                (),
                QueryVerdict.INCONSISTENT,
                False,
                notes=("Hard core (`stratum=0`) is internally inconsistent.",),
            )
        if hard_rec.verdict == QueryVerdict.UNDETERMINED:
            return DefeasibleTheoryReport(
                ParseStatus.RESOLVED,
                "UNDETERMINED",
                (),
                QueryVerdict.UNDETERMINED,
                None,
                notes=("Hard core (`stratum=0`) exceeded bounded search horizon.",),
            )

    current_exts: List[List[DefeasibleConstraint]] = [list(hard_rules)]
    for st_idx in sorted(k for k in by_stratum.keys() if k > 0):
        layer = by_stratum[st_idx]
        if len(layer) > max_stratum_width:
            return DefeasibleTheoryReport(
                ParseStatus.RESOLVED,
                "CONSISTENT",
                (),
                QueryVerdict.UNDETERMINED,
                None,
                notes=(f"Stratum {st_idx} width {len(layer)} exceeds max_stratum_width={max_stratum_width}.",),
            )
        next_exts: List[List[DefeasibleConstraint]] = []
        for base in current_exts:
            accepted_id_sets: List[FrozenSet[str]] = []
            for k_sz in range(len(layer), -1, -1):
                for comb in itertools.combinations(layer, k_sz):
                    cid_set = frozenset(x.rule_id for x in comb)
                    if any(cid_set.issubset(acc) for acc in accepted_id_sets):
                        continue
                    cand_fms = [x.formula for x in base] + [x.formula for x in comb]
                    c_rec = check_consistency(cand_fms, domain_mode=domain_mode, epistemic_system=epistemic_system)
                    if c_rec.verdict == QueryVerdict.UNDETERMINED:
                        return DefeasibleTheoryReport(
                            ParseStatus.RESOLVED,
                            "CONSISTENT",
                            (),
                            QueryVerdict.UNDETERMINED,
                            None,
                            notes=(f"Candidate subtheory at stratum {st_idx} hit UNDETERMINED horizon.",),
                        )
                    if c_rec.verdict == QueryVerdict.CONSISTENT:
                        accepted_id_sets.append(cid_set)
                        next_exts.append(base + list(comb))
                        if len(next_exts) > max_extensions:
                            return DefeasibleTheoryReport(
                                ParseStatus.RESOLVED,
                                "CONSISTENT",
                                (),
                                QueryVerdict.UNDETERMINED,
                                None,
                                notes=(f"Preferred extension count exceeded max_extensions={max_extensions}.",),
                            )
        current_exts = next_exts

    ext_id_tuples = tuple(tuple(r.rule_id for r in ext) for ext in current_exts)
    if query is None:
        return DefeasibleTheoryReport(
            ParseStatus.RESOLVED,
            "CONSISTENT",
            ext_id_tuples,
            QueryVerdict.CONSISTENT,
            None,
        )

    ext_verdicts: List[QueryVerdict] = []
    for ext in current_exts:
        e_rec = check_entailment(
            [r.formula for r in ext], query, domain_mode=domain_mode, epistemic_system=epistemic_system
        )
        if e_rec.verdict == QueryVerdict.UNDETERMINED:
            return DefeasibleTheoryReport(
                ParseStatus.RESOLVED,
                "CONSISTENT",
                ext_id_tuples,
                QueryVerdict.UNDETERMINED,
                None,
                notes=("Entailment check on a preferred extension hit UNDETERMINED horizon.",),
            )
        ext_verdicts.append(e_rec.verdict)

    v_set = set(ext_verdicts)
    credulous = QueryVerdict.ENTAILED in v_set
    if len(v_set) == 1:
        skep = next(iter(v_set))
    else:
        skep = QueryVerdict.AMBIGUOUS_CONTINGENT

    return DefeasibleTheoryReport(
        ParseStatus.AMBIGUOUS if skep == QueryVerdict.AMBIGUOUS_CONTINGENT else ParseStatus.RESOLVED,
        "CONSISTENT",
        ext_id_tuples,
        skep,
        credulous,
        extension_verdicts=tuple(ext_verdicts),
    )
