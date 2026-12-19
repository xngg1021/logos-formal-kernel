# -*- coding: utf-8 -*-
"""Row 14 OMG DMN 1.6 / 1.5 S-FEEL Decision Table Atomic Partition Verifier (`upstream_dmn.py`).

MIT Axiomatic Design Lower-Triangular Matrix (Row 14):
- Pure Python standard library (`dependencies = []`), exact 1-D endpoint/lattice partitioning.
- Unidirectional imports ONLY from `invariants` (Row 0) and `upstream_core` (Row 12).
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
import itertools
import json
import re
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple, Union

from .invariants import exact_decimal_context, to_exact_decimal
from .upstream_core import (
    UpstreamDiagnostic,
    UpstreamStandardError,
    _ExactInterval,
    _XmlNode,
    _add_exact,
    _safe_parse_xml,
)

DMN_ALLOWED_MODEL_NS: Dict[str, str] = {
    "https://www.omg.org/spec/DMN/20240513/MODEL/": "DMN-1.6",
    "https://www.omg.org/spec/DMN/20230324/MODEL/": "DMN-1.5",
}
DMN_SUPPORTED_HIT_POLICIES = frozenset({"UNIQUE", "ANY", "FIRST", "PRIORITY", "COLLECT"})
DMN_SUPPORTED_AGGREGATIONS = frozenset({"SUM", "MIN", "MAX", "COUNT"})
MAX_DMN_PARTITION_CELLS = 65536
_SIMPLE_DMN_VAR_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")
_STRICT_DEC_RE = re.compile(r"^[+-]?\d+(?:\.\d+)?$")
_SFEEL_INTERVAL_RE = re.compile(r"^([\[\(\]])\s*(.+?)\s*\.\.\s*(.+?)\s*([\]\)\[])$")
_XML_RESERVED_ATTR_NS = frozenset({"", "http://www.w3.org/XML/1998/namespace"})
_SFEEL_ESCAPES = {"n": "\n", "r": "\r", "t": "\t", '"': '"', "'": "'", "\\": "\\"}


@dataclass(frozen=True)
class DmnTableReport:
    dialect: str
    decision_id: str
    table_id: str
    hit_policy: str
    aggregation: Optional[str]
    status: str
    is_valid: bool
    rule_count: int
    atomic_cell_count: int
    has_default_output: bool
    diagnostics: Tuple[UpstreamDiagnostic, ...]


def _fmt_dec_compact(d: Decimal) -> str:
    s = format(d, "f")
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


def _split_sfeel_unquoted_commas(expr: str) -> List[str]:
    parts: List[str] = []
    buf: List[str] = []
    in_quotes = escape = False
    for ch in expr:
        if escape:
            buf.append(ch)
            escape = False
        elif in_quotes:
            buf.append(ch)
            if ch == "\\":
                escape = True
            elif ch == '"':
                in_quotes = False
        elif ch == '"':
            in_quotes = True
            buf.append(ch)
        elif ch == ",":
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    if in_quotes:
        raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Unclosed string literal in `{expr}`")
    parts.append("".join(buf).strip())
    if any(not p for p in parts):
        raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Empty list item in S-FEEL test `{expr}`")
    return parts


def _parse_sfeel_number(tok: str) -> Decimal:
    s = tok.strip()
    if not _STRICT_DEC_RE.match(s):
        raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Unsupported non-constant S-FEEL numeric token `{tok}`")
    d = to_exact_decimal(s)
    if d is None:
        raise UpstreamStandardError("DMN_NUMERIC_OUT_OF_BOUNDS", f"S-FEEL numeric literal `{tok}` exceeds bounds")
    return d


def _parse_sfeel_string(tok: str) -> str:
    s = tok.strip()
    if len(s) < 2 or not (s.startswith('"') and s.endswith('"')):
        raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Expected quoted S-FEEL string literal, got `{tok}`")
    inner = s[1:-1]
    out: List[str] = []
    i = 0
    while i < len(inner):
        if inner[i] == "\\":
            if i + 1 >= len(inner):
                raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Trailing escape in `{tok}`")
            nxt = inner[i + 1]
            if nxt == "u" and re.fullmatch(r"[0-9a-fA-F]{4}", inner[i + 2:i + 6]):
                out.append(chr(int(inner[i + 2:i + 6], 16)))
                i += 6
            elif nxt in _SFEEL_ESCAPES:
                out.append(_SFEEL_ESCAPES[nxt])
                i += 2
            else:
                raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Invalid escape in {tok!r}")
        elif inner[i] in '"\n\v\f\r':
            raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Unescaped quote or line break in {tok!r}")
        else:
            out.append(inner[i])
            i += 1
    value = "".join(out)
    if re.search(r"[\ud800-\udfff]", value):
        try:
            return value.encode("utf-16-le", "surrogatepass").decode("utf-16-le")
        except UnicodeDecodeError as exc:
            raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Unpaired surrogate in {tok!r}") from exc
    return value


def _parse_sfeel_output_const(raw: str, type_ref: str) -> Union[str, Decimal, bool]:
    s = raw.strip()
    if not s:
        raise UpstreamStandardError("DMN_UNSUPPORTED_OUTPUT_EXPR", "Empty outputEntry is not a constant S-FEEL value")
    if type_ref == "boolean":
        if s in ("true", "false"):
            return s == "true"
        raise UpstreamStandardError("DMN_UNSUPPORTED_OUTPUT_EXPR", f"Invalid boolean output literal `{s}`")
    if type_ref == "string":
        return _parse_sfeel_string(s)
    if type_ref in ("number", "integer"):
        d = _parse_sfeel_number(s)
        if type_ref == "integer" and d != d.to_integral_value():
            raise UpstreamStandardError("DMN_UNSUPPORTED_OUTPUT_EXPR", f"Non-integer output `{s}` for integer column")
        return d
    raise UpstreamStandardError("DMN_UNSUPPORTED_TYPE", f"Unsupported output typeRef `{type_ref}`")


def _to_int_closed_interval(iv: _ExactInterval) -> _ExactInterval:
    if iv.is_empty():
        return _ExactInterval(Decimal(1), Decimal(0), True, True)
    lo_i = hi_i = None
    if iv.lo is not None:
        c_v = iv.lo.to_integral_value(rounding=ROUND_CEILING)
        lo_i = _add_exact(c_v, Decimal(1)) if (c_v == iv.lo and not iv.lo_closed) else c_v
    if iv.hi is not None:
        f_v = iv.hi.to_integral_value(rounding=ROUND_FLOOR)
        hi_i = _add_exact(f_v, Decimal(-1)) if (f_v == iv.hi and not iv.hi_closed) else f_v
    return _ExactInterval(lo_i, hi_i, True, True)


def _complement_intervals(pos: Sequence[_ExactInterval], is_int: bool) -> List[_ExactInterval]:
    non_empty = [iv for iv in pos if not iv.is_empty()]
    if not non_empty:
        return [_ExactInterval(None, None, True, True)]
    ordered = sorted(non_empty, key=lambda iv: (0, Decimal(0), 0) if iv.lo is None else (1, iv.lo, 0 if iv.lo_closed else 1))
    merged: List[_ExactInterval] = [ordered[0]]
    for nxt in ordered[1:]:
        cur = merged[-1]
        if cur.hi is None:
            break
        touches = (
            nxt.lo is None or (nxt.lo < cur.hi)
            or (nxt.lo == cur.hi and (cur.hi_closed or nxt.lo_closed))
            or (is_int and nxt.lo == _add_exact(cur.hi, Decimal(1)) and cur.hi_closed and nxt.lo_closed)
        )
        if touches:
            if nxt.hi is None:
                merged[-1] = _ExactInterval(cur.lo, None, cur.lo_closed, True)
            elif nxt.hi > cur.hi:
                merged[-1] = _ExactInterval(cur.lo, nxt.hi, cur.lo_closed, nxt.hi_closed)
            elif nxt.hi == cur.hi:
                merged[-1] = _ExactInterval(cur.lo, cur.hi, cur.lo_closed, cur.hi_closed or nxt.hi_closed)
        else:
            merged.append(nxt)

    comp: List[_ExactInterval] = []
    if merged[0].lo is not None:
        comp.append(_ExactInterval(None, _add_exact(merged[0].lo, Decimal(-1)), True, True) if is_int else _ExactInterval(None, merged[0].lo, False, not merged[0].lo_closed))
    for left, right in zip(merged, merged[1:]):
        assert left.hi is not None and right.lo is not None
        cand = _ExactInterval(_add_exact(left.hi, Decimal(1)), _add_exact(right.lo, Decimal(-1)), True, True) if is_int else _ExactInterval(left.hi, right.lo, not left.hi_closed, not right.lo_closed)
        if not cand.is_empty():
            comp.append(cand)
    if merged[-1].hi is not None:
        comp.append(_ExactInterval(_add_exact(merged[-1].hi, Decimal(1)), None, True, True) if is_int else _ExactInterval(merged[-1].hi, None, not merged[-1].hi_closed, False))
    return comp


def _parse_single_pos_numeric_atom(atom_str: str, is_int: bool) -> _ExactInterval:
    s = atom_str.strip()
    if s.startswith(("=", "!=")):
        raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"`{s}` uses full-FEEL explicit `=`/`!=` prefix")
    for op in ("<=", ">=", "<", ">"):
        if s.startswith(op):
            val = _parse_sfeel_number(s[len(op):])
            iv = (
                _ExactInterval(None, val, False, False) if op == "<"
                else _ExactInterval(None, val, False, True) if op == "<="
                else _ExactInterval(val, None, False, False) if op == ">"
                else _ExactInterval(val, None, True, False)
            )
            return _to_int_closed_interval(iv) if is_int else iv
    m_iv = _SFEEL_INTERVAL_RE.match(s)
    if m_iv:
        lb, a_tok, b_tok, rb = m_iv.groups()
        iv = _ExactInterval(_parse_sfeel_number(a_tok), _parse_sfeel_number(b_tok), lo_closed=(lb == "["), hi_closed=(rb == "]"))
        return _to_int_closed_interval(iv) if is_int else iv
    val = _parse_sfeel_number(s)
    iv = _ExactInterval(val, val, True, True)
    return _to_int_closed_interval(iv) if is_int else iv


@dataclass(frozen=True)
class _ParsedColumnPredicate:
    is_wildcard: bool
    intervals: Tuple[_ExactInterval, ...] = ()
    discrete_allowed: Optional[FrozenSet[Any]] = None
    discrete_excluded: FrozenSet[Any] = frozenset()


def _parse_sfeel_unary_test(raw_expr: str, type_ref: str) -> _ParsedColumnPredicate:
    s = raw_expr.strip()
    if not s or s == "-":
        return _ParsedColumnPredicate(is_wildcard=True)
    negated = False
    inner = s
    if s.startswith("not("):
        if not s.endswith(")"):
            raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Malformed `not(...)` test `{raw_expr}`")
        negated = True
        inner = s[4:-1].strip()
        if not inner or inner == "-":
            raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"`not(-)` is invalid in `{raw_expr}`")

    atoms = _split_sfeel_unquoted_commas(inner)
    if any(a == "-" or a.startswith("not(") for a in atoms):
        raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Invalid nested `-` or `not(...)` in `{raw_expr}`")

    if type_ref in ("number", "integer"):
        is_int = type_ref == "integer"
        pos_ivs = [_parse_single_pos_numeric_atom(a, is_int) for a in atoms]
        return _ParsedColumnPredicate(is_wildcard=False, intervals=tuple(_complement_intervals(pos_ivs, is_int) if negated else pos_ivs))
    if type_ref == "boolean":
        for a in atoms:
            if a not in ("true", "false"):
                raise UpstreamStandardError("DMN_UNSUPPORTED_SFEEL_TEST", f"Invalid boolean unary test `{a}`")
        bset = frozenset(a == "true" for a in atoms)
        return _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=(frozenset({False, True}) - bset) if negated else bset)
    if type_ref == "string":
        sset = frozenset(_parse_sfeel_string(a) for a in atoms)
        return _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=None, discrete_excluded=sset) if negated else _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=sset)
    raise UpstreamStandardError("DMN_UNSUPPORTED_TYPE", f"Unsupported DMN column typeRef `{type_ref}`")


def _normalize_dmn_typeref(raw_tr: Optional[str]) -> str:
    if not raw_tr or not raw_tr.strip():
        return "string"
    t = raw_tr.strip()
    if ":" in t and t.split(":", 1)[0] in ("feel", "xsd", "xs"):
        t = t.split(":", 1)[1]
    if t in ("number", "decimal", "double", "float"):
        return "number"
    if t in ("integer", "int", "long", "short"):
        return "integer"
    if t in ("boolean", "string"):
        return t
    raise UpstreamStandardError("DMN_UNSUPPORTED_TYPE", f"Unsupported DMN `typeRef`: `{raw_tr}`")


def _build_column_atoms(
    col_name: str,
    type_ref: str,
    domain_pred: _ParsedColumnPredicate,
    rule_preds: Sequence[_ParsedColumnPredicate],
) -> List[Tuple[str, Tuple[bool, ...]]]:
    if type_ref in ("number", "integer"):
        is_int = type_ref == "integer"
        dom_ivs = [_ExactInterval(None, None, True, True)] if domain_pred.is_wildcard else [iv for iv in domain_pred.intervals if not iv.is_empty()]
        if not dom_ivs:
            return []
        if is_int:
            cuts = sorted({
                pt for pred in (domain_pred, *rule_preds) for iv in pred.intervals if not iv.is_empty()
                for pt in ((iv.lo,) if iv.lo is not None else ()) + ((_add_exact(iv.hi, Decimal(1)),) if iv.hi is not None else ())
            })
            base_blocks = [_ExactInterval(None, None, True, True)] if not cuts else [
                _ExactInterval(None, _add_exact(cuts[0], Decimal(-1)), True, True),
                *(_ExactInterval(c_lo, _add_exact(c_hi, Decimal(-1)), True, True) for c_lo, c_hi in zip(cuts, cuts[1:])),
                _ExactInterval(cuts[-1], None, True, True),
            ]
        else:
            pts = sorted({
                pt for pred in (domain_pred, *rule_preds) for iv in pred.intervals
                for pt in ((iv.lo,) if iv.lo is not None else ()) + ((iv.hi,) if iv.hi is not None else ())
            })
            base_blocks = [_ExactInterval(None, None, False, False)] if not pts else [
                _ExactInterval(None, pts[0], False, False),
                *(
                    blk for idx_p, pt in enumerate(pts)
                    for blk in ([_ExactInterval(pt, pt, True, True)] + ([_ExactInterval(pt, pts[idx_p + 1], False, False)] if idx_p + 1 < len(pts) else []))
                ),
                _ExactInterval(pts[-1], None, False, False),
            ]

        atoms_out: List[Tuple[str, Tuple[bool, ...]]] = []
        for blk in base_blocks:
            sub_doms = [_to_int_closed_interval(blk.intersect(d_iv)) if is_int else blk.intersect(d_iv) for d_iv in dom_ivs]
            valid_subs = [sd for sd in sub_doms if not sd.is_empty()]
            if not valid_subs:
                continue
            a_iv = valid_subs[0]
            if is_int:
                w_dec = a_iv.lo if a_iv.lo is not None else (a_iv.hi if a_iv.hi is not None else Decimal(0))
            elif a_iv.lo is not None and a_iv.hi is not None:
                with exact_decimal_context([a_iv.lo, a_iv.hi]):
                    w_dec = (a_iv.lo + a_iv.hi) / Decimal(2)
            else:
                if a_iv.lo is not None:
                    w_dec = _add_exact(a_iv.lo, Decimal(1))
                elif a_iv.hi is not None:
                    w_dec = _add_exact(a_iv.hi, Decimal(-1))
                else:
                    w_dec = Decimal(0)
            vec = tuple(True if rp.is_wildcard else any(not a_iv.intersect(riv).is_empty() for riv in rp.intervals) for rp in rule_preds)
            atoms_out.append((f"{col_name}={_fmt_dec_compact(w_dec)}", vec))
        return atoms_out

    if type_ref == "boolean":
        dom_vals = [False, True] if domain_pred.is_wildcard else [b for b in (False, True) if domain_pred.discrete_allowed is not None and b in domain_pred.discrete_allowed]
        return [
            (f"{col_name}={'true' if bv else 'false'}", tuple(True if rp.is_wildcard else (rp.discrete_allowed is not None and bv in rp.discrete_allowed) for rp in rule_preds))
            for bv in dom_vals
        ]

    mentioned = {s for pred in (domain_pred, *rule_preds)
                 for s in (pred.discrete_allowed or pred.discrete_excluded)}
    other = "__other__"
    while other in mentioned:
        other += "_"

    def _str_in(val: str, pred: _ParsedColumnPredicate) -> bool:
        return val in pred.discrete_allowed if pred.discrete_allowed is not None else val not in pred.discrete_excluded

    return [
        (f"{col_name}={json.dumps(sv, ensure_ascii=False)}", tuple(_str_in(sv, rp) for rp in rule_preds))
        for sv in (*sorted(mentioned), other) if _str_in(sv, domain_pred)
    ]


def _assert_clean_dmn_subtree(node: _XmlNode, dmn_ns: str) -> None:
    stack = [node]
    while stack:
        cur = stack.pop()
        if cur.ns != dmn_ns:
            raise UpstreamStandardError("DMN_UNSUPPORTED_EXTENSION", f"Vendor XML element `{{{cur.ns}}}{cur.local}` inside decision logic is unsupported")
        for a_ns, a_loc, _ in cur.attrs:
            if a_ns not in _XML_RESERVED_ATTR_NS and a_ns != dmn_ns:
                raise UpstreamStandardError("DMN_UNSUPPORTED_EXTENSION", f"Vendor extension attribute `{{{a_ns}}}{a_loc}` on `<{cur.local}>` is unsupported")
        stack.extend(reversed(cur.children))


def _child_text_of(parent: _XmlNode, child_local: str, dmn_ns: str) -> Optional[str]:
    for ch in parent.children:
        if ch.ns == dmn_ns and ch.local == child_local:
            t_sub = next((sub.full_text() for sub in ch.children if sub.ns == dmn_ns and sub.local == "text"), None)
            return t_sub if t_sub is not None else ch.full_text()
    return None


def _intersect_domain_preds(dom: _ParsedColumnPredicate, ext: _ParsedColumnPredicate, type_ref: str) -> _ParsedColumnPredicate:
    if dom.is_wildcard:
        return ext
    if ext.is_wildcard:
        return dom
    if type_ref in ("number", "integer"):
        ivs = [(_to_int_closed_interval(a.intersect(b)) if type_ref == "integer" else a.intersect(b)) for a in dom.intervals for b in ext.intervals]
        return _ParsedColumnPredicate(is_wildcard=False, intervals=tuple(iv for iv in ivs if not iv.is_empty()))
    if dom.discrete_allowed is not None and ext.discrete_allowed is not None:
        return _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=dom.discrete_allowed & ext.discrete_allowed)
    if dom.discrete_allowed is not None:
        return _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=dom.discrete_allowed - ext.discrete_excluded)
    if ext.discrete_allowed is not None:
        return _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=ext.discrete_allowed - dom.discrete_excluded)
    return _ParsedColumnPredicate(is_wildcard=False, discrete_allowed=None, discrete_excluded=dom.discrete_excluded | ext.discrete_excluded)


def analyze_dmn_decision_table(
    raw_xml: str,
    *,
    decision_id: Optional[str] = None,
    external_domains: Optional[Mapping[str, str]] = None,
    require_total_coverage: bool = True,
) -> DmnTableReport:
    """Statically verifies an OMG DMN 1.6 / 1.5 decision table via exact atomic domain partitioning."""
    root = _safe_parse_xml(raw_xml, "dmn_xml")
    if root.local != "definitions" or root.ns not in DMN_ALLOWED_MODEL_NS:
        raise UpstreamStandardError("DMN_UNSUPPORTED_NAMESPACE", f"Root must be `<definitions>` in OMG DMN 1.6/1.5 namespace, got `{{{root.ns}}}{root.local}`")
    dmn_ns, dialect = root.ns, DMN_ALLOWED_MODEL_NS[root.ns]

    cand_decisions: List[Tuple[_XmlNode, _XmlNode]] = []
    for ch in root.children:
        if ch.ns.endswith("/DMNDI/"):
            continue
        if ch.ns != dmn_ns:
            raise UpstreamStandardError("DMN_UNSUPPORTED_EXTENSION", f"Top-level foreign element `{{{ch.ns}}}{ch.local}` is unsupported")
        if ch.local == "decision" and (decision_id is None or ch.attr("id") == decision_id):
            dt_nodes = [sub for sub in ch.children if sub.ns == dmn_ns and sub.local == "decisionTable"]
            if dt_nodes:
                cand_decisions.append((ch, dt_nodes[0]))

    if not cand_decisions:
        raise UpstreamStandardError("DMN_NO_DECISION_TABLE", "No matching `<decision>` with `<decisionTable>` found")
    if len(cand_decisions) > 1:
        raise UpstreamStandardError("DMN_AMBIGUOUS_DECISION", "Multiple `<decisionTable>` elements present; specify `decision_id`")

    dec_node, dt_node = cand_decisions[0]
    _assert_clean_dmn_subtree(dec_node, dmn_ns)

    dec_id = (dec_node.attr("id") or dec_node.attr("name") or "decision").strip()
    dt_id = (dt_node.attr("id") or f"{dec_id}_table").strip()
    hit_policy = (dt_node.attr("hitPolicy") or "UNIQUE").strip()
    if hit_policy not in DMN_SUPPORTED_HIT_POLICIES:
        raise UpstreamStandardError("DMN_UNSUPPORTED_HIT_POLICY", f"Hit policy `{hit_policy}` is outside narrow slice")
    aggregation = dt_node.attr("aggregation")
    if aggregation is not None:
        aggregation = aggregation.strip()
        if hit_policy != "COLLECT" or aggregation not in DMN_SUPPORTED_AGGREGATIONS:
            raise UpstreamStandardError("DMN_INVALID_AGGREGATION", f"Invalid `aggregation={aggregation!r}` for `{hit_policy}`")

    inputs_xml = [c for c in dt_node.children if c.local == "input"]
    outputs_xml = [c for c in dt_node.children if c.local == "output"]
    rules_xml = [c for c in dt_node.children if c.local == "rule"]
    if not outputs_xml:
        raise UpstreamStandardError("DMN_MALFORMED_TABLE", "`<decisionTable>` must declare at least one `<output>`")
    if aggregation is not None and len(outputs_xml) != 1:
        raise UpstreamStandardError("DMN_INVALID_AGGREGATION", "`COLLECT` with aggregation requires a single `<output>`")

    col_specs: List[Tuple[str, str, _ParsedColumnPredicate]] = []
    seen_vars: Set[str] = set()
    for idx_in, in_node in enumerate(inputs_xml):
        ie_nodes = [c for c in in_node.children if c.local == "inputExpression"]
        if len(ie_nodes) != 1:
            raise UpstreamStandardError("DMN_MALFORMED_TABLE", f"`input[{idx_in}]` requires one `<inputExpression>`")
        ie = ie_nodes[0]
        type_ref = _normalize_dmn_typeref(ie.attr("typeRef"))
        expr_txt = next((sub.full_text().strip() for sub in ie.children if sub.local == "text"), "")
        if not expr_txt or not _SIMPLE_DMN_VAR_RE.match(expr_txt):
            raise UpstreamStandardError("DMN_UNSUPPORTED_INPUT_EXPRESSION", f"`inputExpression` `{expr_txt}` must be an independent variable")
        if expr_txt in seen_vars:
            raise UpstreamStandardError("DMN_NON_INDEPENDENT_COLUMNS", f"Duplicate `inputExpression` `{expr_txt}` breaks independence")
        seen_vars.add(expr_txt)
        in_vals_txt = _child_text_of(in_node, "inputValues", dmn_ns)
        dom_pred = _parse_sfeel_unary_test(in_vals_txt, type_ref) if in_vals_txt else _ParsedColumnPredicate(is_wildcard=True)
        if external_domains and expr_txt in external_domains:
            dom_pred = _intersect_domain_preds(dom_pred, _parse_sfeel_unary_test(external_domains[expr_txt], type_ref), type_ref)
        col_specs.append((expr_txt, type_ref, dom_pred))

    out_types: List[str] = []
    priority_orders: List[Tuple[Any, ...]] = []
    has_defs: List[bool] = []
    for out_node in outputs_xml:
        ot = _normalize_dmn_typeref(out_node.attr("typeRef"))
        out_types.append(ot)
        def_txt = _child_text_of(out_node, "defaultOutputEntry", dmn_ns)
        if def_txt is not None and def_txt.strip():
            _parse_sfeel_output_const(def_txt, ot)
            has_defs.append(True)
        else:
            has_defs.append(False)
        ov_txt = _child_text_of(out_node, "outputValues", dmn_ns)
        if hit_policy == "PRIORITY":
            if not ov_txt or not ov_txt.strip():
                raise UpstreamStandardError("DMN_INVALID_PRIORITY_ORDER", "`PRIORITY` requires `<outputValues>` on every output")
            priority_orders.append(tuple(_parse_sfeel_output_const(a, ot) for a in _split_sfeel_unquoted_commas(ov_txt)))
        else:
            priority_orders.append(())
    has_complete_default = all(has_defs)

    rule_ids: List[str] = []
    col_rule_preds: List[List[_ParsedColumnPredicate]] = [[] for _ in col_specs]
    rule_outputs: List[Tuple[Any, ...]] = []
    rule_prio_ranks: List[Tuple[int, ...]] = []

    for r_idx, r_node in enumerate(rules_xml):
        rid = (r_node.attr("id") or f"rule_{r_idx + 1}").strip()
        rule_ids.append(rid)
        in_entries = [c for c in r_node.children if c.local == "inputEntry"]
        out_entries = [c for c in r_node.children if c.local == "outputEntry"]
        if len(in_entries) != len(col_specs) or len(out_entries) != len(out_types):
            raise UpstreamStandardError("DMN_MALFORMED_TABLE", f"Rule `{rid}` entry count mismatches table header")
        for c_idx, ie_cell in enumerate(in_entries):
            cell_txt = next((sub.full_text() for sub in ie_cell.children if sub.local == "text"), "")
            col_rule_preds[c_idx].append(_parse_sfeel_unary_test(cell_txt, col_specs[c_idx][1]))
        out_tup: List[Any] = []
        ranks: List[int] = []
        for o_idx, oe_cell in enumerate(out_entries):
            oe_txt = next((sub.full_text() for sub in oe_cell.children if sub.local == "text"), "")
            v_const = _parse_sfeel_output_const(oe_txt, out_types[o_idx])
            out_tup.append(v_const)
            if hit_policy == "PRIORITY":
                if v_const not in priority_orders[o_idx]:
                    raise UpstreamStandardError("DMN_INVALID_PRIORITY_ORDER", f"Output `{oe_txt}` missing from `<outputValues>`")
                ranks.append(priority_orders[o_idx].index(v_const))
        rule_outputs.append(tuple(out_tup))
        rule_prio_ranks.append(tuple(ranks))

    diags: List[UpstreamDiagnostic] = []
    per_col_atoms: List[List[Tuple[str, Tuple[bool, ...]]]] = []
    total_cells = 1
    for c_idx, (c_name, c_type, c_dom) in enumerate(col_specs):
        c_atoms = _build_column_atoms(c_name, c_type, c_dom, col_rule_preds[c_idx])
        if not c_atoms:
            diags.append(UpstreamDiagnostic("DMN_UNSATISFIABLE_DOMAIN", "ERROR", c_name, f"Column `{c_name}` domain `D` is empty.", (c_name,)))
            return DmnTableReport(dialect, dec_id, dt_id, hit_policy, aggregation, "RESOLVED", False, len(rule_ids), 0, has_complete_default, tuple(diags))
        total_cells *= len(c_atoms)
        if total_cells > MAX_DMN_PARTITION_CELLS:
            diags.append(UpstreamDiagnostic("DMN_PARTITION_BUDGET_EXCEEDED", "WARNING", dt_id, f"Partition exceeds {MAX_DMN_PARTITION_CELLS} cells.", (dt_id,)))
            return DmnTableReport(dialect, dec_id, dt_id, hit_policy, aggregation, "UNDETERMINED", False, len(rule_ids), total_cells, has_complete_default, tuple(diags))
        per_col_atoms.append(c_atoms)

    num_rules = len(rule_ids)
    match_cnt = [0] * num_rules
    sel_cnt = [0] * num_rules
    first_preds: List[Set[str]] = [set() for _ in range(num_rules)]
    prio_sups: List[Set[str]] = [set() for _ in range(num_rules)]
    gap_witness: Optional[Tuple[str, ...]] = None
    seen_overlaps: Set[Tuple[int, int]] = set()
    seen_conflicts: Set[Tuple[int, int]] = set()

    evaluated = 0
    for combo in ([()] if not per_col_atoms else itertools.product(*per_col_atoms)):
        evaluated += 1
        witness = tuple(item[0] for item in combo)
        hits = list(range(num_rules)) if not combo else [r_i for r_i in range(num_rules) if all(ci[1][r_i] for ci in combo)]
        if not hits:
            if gap_witness is None:
                gap_witness = witness
            continue
        for r_i in hits:
            match_cnt[r_i] += 1
        if hit_policy == "UNIQUE" and len(hits) >= 2:
            for i_h in range(len(hits)):
                for j_h in range(i_h + 1, len(hits)):
                    pair = (hits[i_h], hits[j_h])
                    if pair not in seen_overlaps:
                        seen_overlaps.add(pair)
                        diags.append(UpstreamDiagnostic("DMN_UNIQUE_OVERLAP", "ERROR", dt_id, f"`UNIQUE` overlap between `{rule_ids[pair[0]]}` and `{rule_ids[pair[1]]}` at {witness}.", (rule_ids[pair[0]], rule_ids[pair[1]], *witness)))
        elif hit_policy == "ANY" and len(hits) >= 2:
            for i_h in range(len(hits)):
                for j_h in range(i_h + 1, len(hits)):
                    if rule_outputs[hits[j_h]] != rule_outputs[hits[i_h]]:
                        pair = (hits[i_h], hits[j_h])
                        if pair not in seen_conflicts:
                            seen_conflicts.add(pair)
                            diags.append(UpstreamDiagnostic("DMN_ANY_CONFLICT", "ERROR", dt_id, f"`ANY` conflict between `{rule_ids[pair[0]]}` and `{rule_ids[pair[1]]}` at {witness}.", (rule_ids[pair[0]], rule_ids[pair[1]], *witness)))
        elif hit_policy == "FIRST":
            sel_cnt[hits[0]] += 1
            for loser in hits[1:]:
                first_preds[loser].add(rule_ids[hits[0]])
        elif hit_policy == "PRIORITY":
            best = min(rule_prio_ranks[r_i] for r_i in hits)
            winners = [r_i for r_i in hits if rule_prio_ranks[r_i] == best]
            for w_i in winners:
                sel_cnt[w_i] += 1
            for r_i in hits:
                if rule_prio_ranks[r_i] > best:
                    prio_sups[r_i].update(rule_ids[w_i] for w_i in winners)

    for r_i, rid in enumerate(rule_ids):
        if match_cnt[r_i] == 0:
            diags.append(UpstreamDiagnostic("DMN_UNREACHABLE_RULE", "WARNING", rid, f"Rule `{rid}` matches zero inputs.", (rid,)))
        elif hit_policy == "FIRST" and sel_cnt[r_i] == 0:
            preds = tuple(sorted(first_preds[r_i]))
            diags.append(UpstreamDiagnostic("DMN_FIRST_SHADOWED_RULE", "WARNING", rid, f"Rule `{rid}` shadowed by preceding union {preds}.", (rid, *preds)))
        elif hit_policy == "PRIORITY" and sel_cnt[r_i] == 0:
            sups = tuple(sorted(prio_sups[r_i]))
            diags.append(UpstreamDiagnostic("DMN_PRIORITY_SHADOWED_RULE", "WARNING", rid, f"Rule `{rid}` shadowed under `PRIORITY` by {sups}.", (rid, *sups)))

    if gap_witness is not None:
        if has_complete_default:
            diags.append(UpstreamDiagnostic("DMN_GAP_COVERED_BY_DEFAULT", "NOTICE", dt_id, f"Unmatched input {gap_witness} handled by `<defaultOutputEntry>`.", gap_witness))
        else:
            diags.append(UpstreamDiagnostic("DMN_COVERAGE_GAP", "ERROR" if require_total_coverage else "WARNING", dt_id, f"No rule matches {gap_witness}.", gap_witness))

    return DmnTableReport(
        dialect=dialect,
        decision_id=dec_id,
        table_id=dt_id,
        hit_policy=hit_policy,
        aggregation=aggregation,
        status="RESOLVED",
        is_valid=not any(d.severity == "ERROR" for d in diags),
        rule_count=num_rules,
        atomic_cell_count=evaluated,
        has_default_output=has_complete_default,
        diagnostics=tuple(diags),
    )
