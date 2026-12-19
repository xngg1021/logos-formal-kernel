# -*- coding: utf-8 -*-
"""Total, Type-Checked JSON <-> L0 Formula AST Codec (Logos v0.3.1).

Provides a strict, LLM-safe JSON serialization boundary for untrusted structured
proposers so natural-language frontends can propose candidate `L0` formulas without
executing arbitrary Python or sneaking in free variables, arity mismatches, duplicate
JSON keys, non-finite numbers, skewed-depth bombs, or reserved internal witness names.
"""
from __future__ import annotations

from decimal import Decimal
import hashlib
import json
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from .invariants import MAX_EXACT_DECIMAL_LIT_CHARS, to_exact_decimal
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
    ModalKind,
    ModalOp,
    Not,
    Or,
    Says,
    SpeakerKey,
    Term,
    Var,
    _fold_balanced,
    _validate_closed_well_sorted_formulas,
)

MAX_AST_DEPTH = 32
MAX_TOTAL_AST_NODES = 512
MAX_AST_IDENT_CHARS = 256
_RESERVED_EIG_PREFIXES = ("__eig_", "__fm_")

_TERM_ALLOWED_KEYS = {
    "const": frozenset({"kind", "name", "sort", "concept_scope"}),
    "var": frozenset({"kind", "name", "sort"}),
}

_OP_ALLOWED_KEYS = {
    "atom": frozenset({"op", "predicate", "args", "event_id"}),
    "not": frozenset({"op", "sub"}),
    "and": frozenset({"op", "left", "right", "items"}),
    "or": frozenset({"op", "left", "right", "items"}),
    "implies": frozenset({"op", "antecedent", "consequent"}),
    "forall": frozenset({"op", "var", "sort", "body"}),
    "exists": frozenset({"op", "var", "sort", "body"}),
    "modal": frozenset({"op", "kind", "body"}),
    "says": frozenset({"op", "speaker", "body", "event_id"}),
    "cond_obl": frozenset({"op", "consequent", "condition"}),
    "knows": frozenset({"op", "agent", "body"}),
}

_MODAL_LOOKUP: Dict[str, ModalKind] = {
    "EPISTEMIC_NECESSARY": ModalKind.EPISTEMIC_NECESSARY,
    "EPISTEMIC_POSSIBLE": ModalKind.EPISTEMIC_POSSIBLE,
    "DEONTIC_OBLIGATORY": ModalKind.DEONTIC_OBLIGATORY,
    "DEONTIC_PERMITTED": ModalKind.DEONTIC_PERMITTED,
    "□": ModalKind.EPISTEMIC_NECESSARY,
    "◇": ModalKind.EPISTEMIC_POSSIBLE,
    "O": ModalKind.DEONTIC_OBLIGATORY,
    "P": ModalKind.DEONTIC_PERMITTED,
}


class ASTValidationError(ValueError):
    """Raised when an untrusted JSON AST violates syntax, scope, budget, or signature invariants."""


def _no_duplicate_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ASTValidationError(f"Duplicate JSON key `{k}` is forbidden")
        out[k] = v
    return out


def _forbid_nonfinite_constant(token: str) -> Any:
    raise ASTValidationError(f"Non-finite JSON constant `{token}` is forbidden")


def _parse_bounded_json_float(token: str) -> Decimal:
    d = to_exact_decimal(token)
    if d is None:
        raise ASTValidationError(f"JSON numeric literal `{token[:48]}` exceeds exact Decimal bounds")
    return d


def _parse_bounded_json_int(token: str) -> int:
    if len(token) > MAX_EXACT_DECIMAL_LIT_CHARS:
        raise ASTValidationError("JSON integer literal exceeds bounded digit length")
    val = int(token)
    if to_exact_decimal(val) is None:
        raise ASTValidationError("JSON integer literal exceeds exact Decimal bounds")
    return val


def strict_json_loads(raw: str) -> Any:
    """Parses JSON while strictly rejecting duplicate keys, NaN/Infinity, and unbounded numeric bombs."""
    try:
        return json.loads(
            raw,
            object_pairs_hook=_no_duplicate_object_pairs,
            parse_constant=_forbid_nonfinite_constant,
            parse_float=_parse_bounded_json_float,
            parse_int=_parse_bounded_json_int,
        )
    except ASTValidationError:
        raise
    except (ValueError, RecursionError) as exc:
        raise ASTValidationError(f"Malformed or excessively nested JSON syntax: {exc}") from exc


def _req_nonempty_str(val: Any, field_name: str, *, max_chars: int = MAX_AST_IDENT_CHARS) -> str:
    if not isinstance(val, str) or not val.strip() or len(val) > max_chars:
        raise ASTValidationError(f"Field `{field_name}` must be a non-empty bounded string (<= {max_chars} chars)")
    return val


def term_to_dict(t: Term) -> Dict[str, Any]:
    if isinstance(t, Const):
        out: Dict[str, Any] = {"kind": "const", "name": t.name, "sort": t.sort}
        if t.concept_scope != "default":
            out["concept_scope"] = t.concept_scope
        return out
    if isinstance(t, Var):
        return {"kind": "var", "name": t.name, "sort": t.sort}
    raise ASTValidationError(f"Unsupported Term instance: {t!r}")


def term_from_dict(
    obj: Any,
    bound_vars: Mapping[str, str],
    node_budget: Optional[List[int]] = None,
    *,
    allow_solver_witness: bool = False,
) -> Term:
    if not isinstance(obj, Mapping):
        raise ASTValidationError(f"Term must be a JSON object, got {type(obj).__name__}")
    if node_budget is not None:
        node_budget[0] += 1
        if node_budget[0] > MAX_TOTAL_AST_NODES:
            raise ASTValidationError(f"AST exceeds MAX_TOTAL_AST_NODES={MAX_TOTAL_AST_NODES}")

    kind = _req_nonempty_str(obj.get("kind"), "term.kind").lower()
    if kind not in _TERM_ALLOWED_KEYS:
        raise ASTValidationError(f"Unknown term kind `{kind}` (expected `const` or `var`)")
    unknown = set(obj.keys()) - _TERM_ALLOWED_KEYS[kind]
    if unknown:
        raise ASTValidationError(f"Unknown key(s) in `{kind}` term: {sorted(unknown)}")

    raw_name = obj.get("name")
    is_witness_name = allow_solver_witness and isinstance(raw_name, str) and raw_name.startswith(_RESERVED_EIG_PREFIXES)
    name_cap = MAX_AST_IDENT_CHARS + 32 if is_witness_name else MAX_AST_IDENT_CHARS
    name = _req_nonempty_str(raw_name, "term.name", max_chars=name_cap)
    if not allow_solver_witness and name.startswith(_RESERVED_EIG_PREFIXES):
        raise ASTValidationError(f"Identifier `{name}` uses reserved solver witness prefix")
    sort = _req_nonempty_str(obj.get("sort", "Entity"), "term.sort")
    if kind == "const":
        scope = _req_nonempty_str(obj.get("concept_scope", "default"), "term.concept_scope")
        return Const(name=name, sort=sort, concept_scope=scope)
    if name not in bound_vars:
        raise ASTValidationError(f"Unbound free variable `?{name}` is forbidden in closed L0 proposals")
    expected_sort = bound_vars[name]
    if sort != expected_sort:
        raise ASTValidationError(
            f"Bound variable `?{name}` sort mismatch: quantifier declared `{expected_sort}`, term used `{sort}`"
        )
    return Var(name=name, sort=sort)


def formula_to_dict(f: Formula) -> Dict[str, Any]:
    if isinstance(f, Atom):
        out: Dict[str, Any] = {
            "op": "atom",
            "predicate": f.predicate,
            "args": [term_to_dict(a) for a in f.args],
        }
        if f.event_id is not None:
            out["event_id"] = f.event_id
        return out
    if isinstance(f, Not):
        return {"op": "not", "sub": formula_to_dict(f.sub)}
    if isinstance(f, And):
        return {"op": "and", "left": formula_to_dict(f.left), "right": formula_to_dict(f.right)}
    if isinstance(f, Or):
        return {"op": "or", "left": formula_to_dict(f.left), "right": formula_to_dict(f.right)}
    if isinstance(f, Implies):
        return {
            "op": "implies",
            "antecedent": formula_to_dict(f.antecedent),
            "consequent": formula_to_dict(f.consequent),
        }
    if isinstance(f, ForAll):
        return {"op": "forall", "var": f.var, "sort": f.sort, "body": formula_to_dict(f.body)}
    if isinstance(f, Exists):
        return {"op": "exists", "var": f.var, "sort": f.sort, "body": formula_to_dict(f.body)}
    if isinstance(f, ModalOp):
        return {"op": "modal", "kind": f.kind.name, "body": formula_to_dict(f.body)}
    if isinstance(f, Says):
        out = {"op": "says", "speaker": f.speaker, "body": formula_to_dict(f.body)}
        if f.event_id is not None:
            out["event_id"] = f.event_id
        return out
    if isinstance(f, CondObl):
        return {
            "op": "cond_obl",
            "consequent": formula_to_dict(f.consequent),
            "condition": formula_to_dict(f.condition),
        }
    if isinstance(f, Knows):
        return {"op": "knows", "agent": f.agent, "body": formula_to_dict(f.body)}
    raise ASTValidationError(f"Unsupported Formula instance: {f!r}")


def formula_from_dict(
    obj: Any,
    bound_vars: Optional[Mapping[str, str]] = None,
    depth: int = 0,
    node_budget: Optional[List[int]] = None,
    *,
    allow_solver_witness: bool = False,
) -> Formula:
    if depth > MAX_AST_DEPTH:
        raise ASTValidationError(f"Formula nesting exceeds MAX_AST_DEPTH={MAX_AST_DEPTH}")
    if not isinstance(obj, Mapping):
        raise ASTValidationError(f"Formula must be a JSON object, got {type(obj).__name__}")

    budget = node_budget if node_budget is not None else [0]
    budget[0] += 1
    if budget[0] > MAX_TOTAL_AST_NODES:
        raise ASTValidationError(f"AST exceeds MAX_TOTAL_AST_NODES={MAX_TOTAL_AST_NODES}")

    env: Dict[str, str] = dict(bound_vars or {})
    op = _req_nonempty_str(obj.get("op"), "formula.op").lower()
    if op not in _OP_ALLOWED_KEYS:
        raise ASTValidationError(f"Unknown formula operator `{op}`")
    unknown = set(obj.keys()) - _OP_ALLOWED_KEYS[op]
    if unknown:
        raise ASTValidationError(f"Unknown key(s) in `{op}` formula: {sorted(unknown)}")

    if op == "atom":
        pred = _req_nonempty_str(obj.get("predicate"), "atom.predicate")
        raw_args = obj.get("args", [])
        if not isinstance(raw_args, list):
            raise ASTValidationError("`atom.args` must be a list")
        args = tuple(
            term_from_dict(a, env, budget, allow_solver_witness=allow_solver_witness) for a in raw_args
        )
        ev_raw = obj.get("event_id")
        ev = _req_nonempty_str(ev_raw, "atom.event_id") if ev_raw is not None else None
        return Atom(predicate=pred, args=args, event_id=ev)

    if op == "not":
        return Not(formula_from_dict(obj.get("sub"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness))

    if op in ("and", "or"):
        ctor = And if op == "and" else Or
        if "items" in obj:
            if "left" in obj or "right" in obj:
                raise ASTValidationError(f"`{op}` cannot specify both `items` and `left`/`right`")
            items = obj["items"]
            if not isinstance(items, list) or len(items) < 2:
                raise ASTValidationError(f"`{op}.items` must be a list of >=2 formulas")
            extra_nodes = len(items) - 2
            if extra_nodes > 0:
                budget[0] += extra_nodes
                if budget[0] > MAX_TOTAL_AST_NODES:
                    raise ASTValidationError(f"AST exceeds MAX_TOTAL_AST_NODES={MAX_TOTAL_AST_NODES}")

            def _parse_balanced_items(seq: Sequence[Any], cur_depth: int) -> Formula:
                if len(seq) == 1:
                    return formula_from_dict(seq[0], env, cur_depth, budget, allow_solver_witness=allow_solver_witness)
                if cur_depth > MAX_AST_DEPTH:
                    raise ASTValidationError(f"Formula nesting exceeds MAX_AST_DEPTH={MAX_AST_DEPTH}")
                mid = len(seq) // 2
                return ctor(
                    _parse_balanced_items(seq[:mid], cur_depth + 1),
                    _parse_balanced_items(seq[mid:], cur_depth + 1),
                )

            return _parse_balanced_items(items, depth)
        left = formula_from_dict(obj.get("left"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        right = formula_from_dict(obj.get("right"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        return ctor(left, right)

    if op == "implies":
        ant = formula_from_dict(obj.get("antecedent"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        con = formula_from_dict(obj.get("consequent"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        return Implies(ant, con)

    if op in ("forall", "exists"):
        vname = _req_nonempty_str(obj.get("var"), f"{op}.var")
        if vname.startswith(_RESERVED_EIG_PREFIXES):
            raise ASTValidationError(f"Variable `{vname}` uses reserved solver witness prefix")
        vsort = _req_nonempty_str(obj.get("sort", "Entity"), f"{op}.sort")
        next_env = dict(env)
        next_env[vname] = vsort
        body = formula_from_dict(obj.get("body"), next_env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        return ForAll(vname, vsort, body) if op == "forall" else Exists(vname, vsort, body)

    if op == "modal":
        raw_kind = _req_nonempty_str(obj.get("kind"), "modal.kind")
        mk = _MODAL_LOOKUP.get(raw_kind) or _MODAL_LOOKUP.get(raw_kind.upper())
        if mk is None:
            raise ASTValidationError(f"Unknown modal kind `{raw_kind}`")
        body = formula_from_dict(obj.get("body"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        return ModalOp(mk, body)

    if op == "cond_obl":
        con = formula_from_dict(obj.get("consequent"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        cond = formula_from_dict(obj.get("condition"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        return CondObl(consequent=con, condition=cond)

    if op == "knows":
        ag = _req_nonempty_str(obj.get("agent"), "knows.agent")
        body = formula_from_dict(obj.get("body"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
        return Knows(agent=ag, body=body)

    spk = _req_nonempty_str(obj.get("speaker"), "says.speaker")
    ev_raw = obj.get("event_id")
    ev = _req_nonempty_str(ev_raw, "says.event_id") if ev_raw is not None else None
    body = formula_from_dict(obj.get("body"), env, depth + 1, budget, allow_solver_witness=allow_solver_witness)
    return Says(speaker=spk, body=body, event_id=ev)


def validate_signature_consistency(formulas: Iterable[Formula]) -> None:
    """Ensures predicate (arity, arg_sorts) and constant sorts never collide across a proposal."""
    pred_sigs: Dict[str, Tuple[str, ...]] = {}
    const_sorts: Dict[str, str] = {}

    def walk(f: Formula) -> None:
        if isinstance(f, Atom):
            arg_sorts = tuple(a.sort for a in f.args)
            if f.predicate in pred_sigs and pred_sigs[f.predicate] != arg_sorts:
                raise ASTValidationError(
                    f"Predicate `{f.predicate}` signature collision: {pred_sigs[f.predicate]} vs {arg_sorts}"
                )
            pred_sigs[f.predicate] = arg_sorts
            for a in f.args:
                if isinstance(a, Const):
                    if a.name in const_sorts and const_sorts[a.name] != a.sort:
                        raise ASTValidationError(
                            f"Constant `{a.name}` sort collision: `{const_sorts[a.name]}` vs `{a.sort}`"
                        )
                    const_sorts[a.name] = a.sort
        elif isinstance(f, Not):
            walk(f.sub)
        elif isinstance(f, (And, Or)):
            walk(f.left)
            walk(f.right)
        elif isinstance(f, Implies):
            walk(f.antecedent)
            walk(f.consequent)
        elif isinstance(f, (ForAll, Exists)):
            walk(f.body)
        elif isinstance(f, (ModalOp, Says, Knows)):
            walk(f.body)
        elif isinstance(f, CondObl):
            walk(f.consequent)
            walk(f.condition)

    for fm in formulas:
        walk(fm)


def conjoin_formulas(formulas: Sequence[Formula]) -> Formula:
    if not formulas:
        raise ASTValidationError("Cannot conjoin an empty formula sequence")
    return _fold_balanced(formulas, And)


def parse_formula_list(
    raw_list: Any,
    field_name: str,
    node_budget: Optional[List[int]] = None,
) -> List[Formula]:
    if raw_list is None:
        return []
    if not isinstance(raw_list, list):
        raise ASTValidationError(f"`{field_name}` must be a JSON list of formula objects")
    budget = node_budget if node_budget is not None else [0]
    return [formula_from_dict(item, node_budget=budget) for item in raw_list]


def validate_folded_formula_lists(
    *groups: Sequence[Formula],
    op: Callable[[Formula, Formula], Formula] = And,
    node_budget: Optional[List[int]] = None,
    check_depth: bool = False,
) -> None:
    """Enforces normalized implicit-connective node and optional balanced-depth bounds across formula lists."""
    if node_budget is not None:
        node_budget[0] += sum(max(0, len(g) - 1) for g in groups)
        if node_budget[0] > MAX_TOTAL_AST_NODES:
            raise ASTValidationError(f"AST exceeds MAX_TOTAL_AST_NODES={MAX_TOTAL_AST_NODES}")
    if check_depth:
        folded = [_fold_balanced(g, op) for g in groups if g]
        if folded:
            ok, err = _validate_closed_well_sorted_formulas(
                folded,
                check_cross_signature=False,
                max_depth=MAX_AST_DEPTH,
                max_nodes=MAX_TOTAL_AST_NODES,
                max_ident_chars=MAX_AST_IDENT_CHARS,
            )
            if not ok:
                raise ASTValidationError(err)


def canonical_formula_sha256(f: Formula) -> str:
    """Returns canonical SHA-256 hex digest of an L0 Formula AST."""
    payload = json.dumps(formula_to_dict(f), sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def canonical_formula_seq_sha256(formulas: Sequence[Formula]) -> str:
    """Returns canonical SHA-256 hex digest of an ordered sequence of L0 Formulas."""
    payload = json.dumps(
        [formula_to_dict(f) for f in formulas], sort_keys=True, separators=(",", ":"), ensure_ascii=False
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def countermodel_to_dict(cm: Countermodel) -> Dict[str, Any]:
    """Serializes a finite multi-sorted Kripke Countermodel without stringifying `SpeakerKey` into dict keys."""
    spk_list: List[Dict[str, Any]] = []
    for sk, edges in sorted(cm.speaker_edges.items(), key=lambda kv: (isinstance(kv[0], tuple), str(kv[0]))):
        if isinstance(sk, tuple):
            spk_name, ev_id = sk
        else:
            spk_name, ev_id = sk, None
        spk_list.append({
            "speaker": spk_name,
            "event_id": ev_id,
            "edges": [list(e) for e in sorted(edges)],
        })

    # Preserve Pilot 1 display order, breaking display ties by the wire AST.
    atoms = ((w, str(at), formula_to_dict(at)) for w, at in cm.true_atoms)
    atoms_list = [{"world": w, "atom": obj} for w, _, obj in sorted(
        atoms, key=lambda row: (row[0], row[1], json.dumps(row[2], sort_keys=True)))]
    out_cm: Dict[str, Any] = {
        "worlds": list(cm.worlds),
        "root_world": cm.root_world,
        "domains": {
            s: [term_to_dict(c) for c in consts]
            for s, consts in sorted(cm.domains.items())
        },
        "epistemic_edges": [list(e) for e in sorted(cm.epistemic_edges)],
        "deontic_edges": [list(e) for e in sorted(cm.deontic_edges)],
        "speaker_edges": spk_list,
        "true_atoms": atoms_list,
    }
    if cm.world_ranks is not None:
        checked_ranks: Dict[str, int] = {}
        for w, r in sorted(cm.world_ranks.items()):
            if isinstance(r, bool) or not isinstance(r, int):
                raise ASTValidationError(f"Countermodel `world_ranks[{w!r}]` must be strict int, got {r!r}")
            checked_ranks[str(w)] = r
        out_cm["world_ranks"] = checked_ranks
    if cm.agent_epistemic_edges:
        out_cm["agent_epistemic_edges"] = {
            str(ag): [list(e) for e in sorted(es)]
            for ag, es in sorted(cm.agent_epistemic_edges.items())
        }
    if cm.world_domains is not None:
        out_cm["world_domains"] = {
            str(w): {
                str(s): [term_to_dict(c) for c in consts]
                for s, consts in sorted(smap.items())
            }
            for w, smap in sorted(cm.world_domains.items())
        }
    return out_cm


def countermodel_from_dict(obj: Mapping[str, Any]) -> Countermodel:
    """Reconstructs a typed `Countermodel` from `countermodel_to_dict` output for independent replay."""
    if not isinstance(obj, Mapping):
        raise ASTValidationError("Serialized Countermodel must be a JSON object")

    def _parse_domain_map(raw_map: Any, ctx: str) -> Dict[str, Tuple[Const, ...]]:
        if not isinstance(raw_map, Mapping):
            raise ASTValidationError(f"Countermodel `{ctx}` must be an object")
        out_map: Dict[str, Tuple[Const, ...]] = {}
        for s, raw_consts in raw_map.items():
            sname = _req_nonempty_str(s, f"{ctx}.sort")
            if not isinstance(raw_consts, list):
                raise ASTValidationError(f"Countermodel `{ctx}` entry must be a list")
            parsed_c: List[Const] = []
            for rc in raw_consts:
                t = term_from_dict(rc, {}, allow_solver_witness=True)
                if not isinstance(t, Const) or t.sort != sname:
                    raise ASTValidationError(f"Countermodel `{ctx}` element must be a Const of sort `{sname}`")
                parsed_c.append(t)
            out_map[sname] = tuple(parsed_c)
        return out_map

    worlds = tuple(str(w) for w in obj["worlds"])
    root_world = str(obj["root_world"])
    domains = _parse_domain_map(obj.get("domains"), "domains")

    ep_edges = frozenset((str(e[0]), str(e[1])) for e in obj["epistemic_edges"])
    de_edges = frozenset((str(e[0]), str(e[1])) for e in obj["deontic_edges"])
    spk_edges: Dict[SpeakerKey, frozenset[Tuple[str, str]]] = {}
    raw_spk = obj.get("speaker_edges")
    if not isinstance(raw_spk, list):
        raise ASTValidationError("Countermodel `speaker_edges` must be a list")
    for item in raw_spk:
        if not isinstance(item, Mapping):
            raise ASTValidationError("Countermodel `speaker_edges` item must be an object")
        spk = _req_nonempty_str(item.get("speaker"), "speaker_edges.speaker")
        ev_raw = item.get("event_id")
        ev = _req_nonempty_str(ev_raw, "speaker_edges.event_id") if ev_raw is not None else None
        key: SpeakerKey = (spk, ev) if ev is not None else spk
        spk_edges[key] = frozenset((str(e[0]), str(e[1])) for e in item["edges"])

    t_atoms = set()
    for item in obj["true_atoms"]:
        fm = formula_from_dict(item["atom"], allow_solver_witness=True)
        if not isinstance(fm, Atom):
            raise ASTValidationError("Countermodel true_atoms entry must parse to an Atom")
        t_atoms.add((str(item["world"]), fm))

    raw_ranks = obj.get("world_ranks")
    world_ranks: Optional[Dict[str, int]] = None
    if raw_ranks is not None:
        if not isinstance(raw_ranks, Mapping):
            raise ASTValidationError("Countermodel `world_ranks` must be an object")
        world_ranks = {}
        for w, rk in raw_ranks.items():
            if isinstance(rk, bool) or not isinstance(rk, int):
                raise ASTValidationError("Countermodel `world_ranks` values must be integers")
            world_ranks[str(w)] = rk

    raw_ag = obj.get("agent_epistemic_edges")
    ag_edges: Dict[str, FrozenSet[Tuple[str, str]]] = {}
    if raw_ag is not None:
        if not isinstance(raw_ag, Mapping):
            raise ASTValidationError("Countermodel `agent_epistemic_edges` must be an object")
        for ag, raw_el in raw_ag.items():
            ag_name = _req_nonempty_str(ag, "agent_epistemic_edges.agent")
            ag_edges[ag_name] = frozenset((str(e[0]), str(e[1])) for e in raw_el)

    raw_wd = obj.get("world_domains")
    world_domains: Optional[Dict[str, Dict[str, Tuple[Const, ...]]]] = None
    if raw_wd is not None:
        if not isinstance(raw_wd, Mapping):
            raise ASTValidationError("Countermodel `world_domains` must be an object")
        world_domains = {str(w): _parse_domain_map(raw_smap, "world_domains") for w, raw_smap in raw_wd.items()}

    return Countermodel(
        worlds=worlds,
        root_world=root_world,
        domains=domains,
        epistemic_edges=ep_edges,
        deontic_edges=de_edges,
        speaker_edges=spk_edges,
        true_atoms=frozenset(t_atoms),
        world_ranks=world_ranks,
        agent_epistemic_edges=ag_edges,
        world_domains=world_domains,
    )
