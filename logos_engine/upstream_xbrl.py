# -*- coding: utf-8 -*-
"""Row 13 xBRL-JSON 1.0 + Calculations 1.1 Exact Interval & Duplicate-Fact Auditor (`upstream_xbrl.py`).

MIT Axiomatic Design Lower-Triangular Matrix (Row 13):
- Pure Python standard library (`dependencies = []`), zero network/DTS loading.
- Unidirectional imports ONLY from `invariants` (Row 0), `json_ast` (Row 2), and `upstream_core` (Row 12).
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
from typing import Any, Dict, List, Mapping, Optional, Set, Tuple, Union

from .invariants import exact_decimal_context, to_exact_decimal
from .json_ast import MAX_AST_IDENT_CHARS
from .upstream_core import (
    UpstreamDiagnostic,
    UpstreamStandardError,
    _ExactInterval,
    _add_exact,
    _load_json_or_mapping,
    _multiply_exact,
)

XBRL_JSON_DOCUMENT_TYPE = "https://xbrl.org/2021/xbrl-json"
MAX_XBRL_FACTS = 32768
MAX_XBRL_RULES = 2048
MAX_XBRL_DECIMALS = 128


@dataclass(frozen=True)
class XbrlBindingResult:
    rule_id: str
    total_concept: str
    context_dimensions: Tuple[Tuple[str, str], ...]
    is_consistent: bool
    total_fact_ids: Tuple[str, ...]
    component_fact_ids: Tuple[str, ...]
    reported_total: str
    computed_point_sum: str
    point_discrepancy: str
    total_interval: str
    sum_interval: str
    intersection_interval: Optional[str]


@dataclass(frozen=True)
class XbrlAuditReport:
    manifest_id: str
    manifest_version: str
    rounding_mode: str
    fact_count: int
    checked_binding_count: int
    is_consistent: bool
    bindings: Tuple[XbrlBindingResult, ...]
    diagnostics: Tuple[UpstreamDiagnostic, ...]
    binding_status: str = "VERIFIED_BINDINGS"


def _parse_ns_map(raw_ns: Any, label: str) -> Dict[str, str]:
    if not isinstance(raw_ns, Mapping):
        raise UpstreamStandardError("XBRL_INVALID_NAMESPACES", f"`{label}` must be a prefix->URI mapping")
    out: Dict[str, str] = {}
    for k, v in raw_ns.items():
        if not isinstance(k, str) or not k or len(k) > MAX_AST_IDENT_CHARS or ":" in k:
            raise UpstreamStandardError("XBRL_INVALID_NAMESPACES", f"Invalid namespace prefix {k!r} in `{label}`")
        if not isinstance(v, str) or not v.strip() or len(v) > 2048:
            raise UpstreamStandardError("XBRL_INVALID_NAMESPACES", f"Invalid namespace URI for prefix {k!r}")
        out[k] = v.strip()
    return out


def _expand_qname(raw: str, ns_map: Mapping[str, str], ctx: str) -> str:
    if not isinstance(raw, str) or not raw.strip():
        raise UpstreamStandardError("XBRL_INVALID_QNAME", f"`{ctx}` must be a non-empty QName or expanded name")
    s = raw.strip()
    if s.startswith("{") and "}" in s:
        uri, local = s[1:].split("}", 1)
        if not uri or not local:
            raise UpstreamStandardError("XBRL_INVALID_QNAME", f"Malformed expanded name `{s}` in `{ctx}`")
        return f"{{{uri}}}{local}"
    if ":" not in s:
        raise UpstreamStandardError("XBRL_INVALID_QNAME", f"Unprefixed QName `{s}` in `{ctx}`")
    prefix, local = s.split(":", 1)
    if not prefix or not local or ":" in local:
        raise UpstreamStandardError("XBRL_INVALID_QNAME", f"Malformed QName `{s}` in `{ctx}`")
    uri = ns_map.get(prefix)
    if uri is None:
        raise UpstreamStandardError("XBRL_UNKNOWN_PREFIX", f"Unknown QName prefix `{prefix}` in `{ctx}`")
    return f"{{{uri}}}{local}"


def _expand_dim_value(dim_key: str, dim_val: Any, ns_map: Mapping[str, str], ctx: str) -> str:
    if not isinstance(dim_val, str) or not dim_val:
        raise UpstreamStandardError("XBRL_INVALID_DIMENSION", f"`{ctx}.{dim_key}` must be a non-empty string")
    if dim_key != "period" and ":" in dim_val and dim_val.split(":", 1)[0] in ns_map:
        return _expand_qname(dim_val, ns_map, f"{ctx}.{dim_key}")
    return dim_val.strip()


def _xbrl_fact_interval(val: Decimal, decimals: Optional[int], rounding_mode: str) -> Tuple[Optional[_ExactInterval], bool]:
    if decimals is None:
        return _ExactInterval(val, val, True, True), False
    q = Decimal((0, (1,), -decimals))
    with exact_decimal_context([val, q]):
        if (val / q) != (val / q).to_integral_value():
            return None, True
        if rounding_mode == "round_to_nearest":
            half = q / Decimal(2)
            return _ExactInterval(val - half, val + half, True, True), False
        if val > 0:
            return _ExactInterval(val, val + q, True, False), False
        if val < 0:
            return _ExactInterval(val - q, val, False, True), False
        return _ExactInterval(-q, q, False, False), False


def audit_xbrl_json_calculations(
    report_doc: Union[str, Mapping[str, Any]],
    rule_manifest: Union[str, Mapping[str, Any]],
) -> XbrlAuditReport:
    """Audits an `xBRL-JSON 1.0` report against a version-pinned `Calculations 1.1` rule manifest."""
    doc = _load_json_or_mapping(report_doc, "report_doc")
    man = _load_json_or_mapping(rule_manifest, "rule_manifest")

    doc_info = doc.get("documentInfo")
    if not isinstance(doc_info, Mapping) or doc_info.get("documentType") != XBRL_JSON_DOCUMENT_TYPE:
        raise UpstreamStandardError("XBRL_INVALID_DOCUMENT_TYPE", f"`documentInfo.documentType` must equal {XBRL_JSON_DOCUMENT_TYPE!r}")
    doc_ns = _parse_ns_map(doc_info.get("namespaces", {}), "documentInfo.namespaces")

    manifest_id, manifest_ver = man.get("manifest_id"), man.get("version")
    if not isinstance(manifest_id, str) or not manifest_id.strip() or not isinstance(manifest_ver, str) or not manifest_ver.strip():
        raise UpstreamStandardError("XBRL_INVALID_MANIFEST", "`rule_manifest` requires non-empty `manifest_id` and `version`")
    rounding_mode = man.get("rounding_mode", "round_to_nearest")
    if rounding_mode not in ("round_to_nearest", "truncate"):
        raise UpstreamStandardError("XBRL_INVALID_ROUNDING_MODE", "`rounding_mode` must be 'round_to_nearest' or 'truncate'")
    man_ns = {**doc_ns, **_parse_ns_map(man.get("namespaces", {}), "rule_manifest.namespaces")}

    raw_facts, raw_rules = doc.get("facts"), man.get("rules")
    if not isinstance(raw_facts, Mapping) or len(raw_facts) > MAX_XBRL_FACTS:
        raise UpstreamStandardError("XBRL_INVALID_FACTS", f"`facts` must be an object with <= {MAX_XBRL_FACTS} entries")
    if not isinstance(raw_rules, list) or len(raw_rules) > MAX_XBRL_RULES:
        raise UpstreamStandardError("XBRL_INVALID_MANIFEST", f"`rules` must be a list with <= {MAX_XBRL_RULES} entries")

    diags: List[UpstreamDiagnostic] = []
    grouped_raw: Dict[Tuple[str, Tuple[Tuple[str, str], ...]], List[Tuple[str, Optional[Decimal], Optional[int], Optional[_ExactInterval]]]] = {}
    numeric_concepts_present: Set[str] = set()
    unitless_fids_by_concept: Dict[str, List[str]] = {}
    facts = []

    for fid, fobj in raw_facts.items():
        if not isinstance(fid, str) or not fid or not isinstance(fobj, Mapping):
            raise UpstreamStandardError("XBRL_INVALID_FACT_ENTRY", f"Invalid fact entry `{fid!r}`")
        dims = fobj.get("dimensions")
        if not isinstance(dims, Mapping) or "concept" not in dims:
            raise UpstreamStandardError("XBRL_MISSING_CONCEPT", f"Fact `{fid}` is missing `dimensions.concept`")
        exp_concept = _expand_qname(dims["concept"], doc_ns, f"facts.{fid}.dimensions.concept")
        ctx_pairs: List[Tuple[str, str]] = []
        for dk in dims:
            if dk == "concept":
                continue
            if not isinstance(dk, str) or not dk:
                raise UpstreamStandardError("XBRL_INVALID_DIMENSION", f"Invalid dimension key in fact `{fid}`")
            exp_dk = _expand_qname(dk, doc_ns, f"facts.{fid}.dimensions") if ":" in dk else dk
            ctx_pairs.append((exp_dk, _expand_dim_value(dk, dims[dk], doc_ns, f"facts.{fid}.dimensions")))
        ctx_key = tuple(sorted(ctx_pairs))

        has_unit = "unit" in dims
        raw_dec = fobj.get("decimals")
        if has_unit or raw_dec is not None:
            numeric_concepts_present.add(exp_concept)
        facts.append((fid, exp_concept, ctx_key, has_unit, raw_dec, fobj.get("value")))

    # A pure numeric fact omits its unit. Type evidence from a peer also
    # applies to exact and nil facts of the same expanded concept.
    for fid, exp_concept, ctx_key, has_unit, raw_dec, raw_val in facts:
        if raw_val is None and raw_dec is not None:
            raise UpstreamStandardError("XBRL_NIL_WITH_DECIMALS", f"Nil fact `{fid}` must not specify `decimals`")
        if exp_concept not in numeric_concepts_present:
            if raw_val is not None and not isinstance(raw_val, (str, bool)):
                raise UpstreamStandardError("XBRL_NON_NUMERIC_INVALID_VALUE", f"Unit-less non-numeric fact `{fid}` value must be string or boolean")
            unitless_fids_by_concept.setdefault(exp_concept, []).append(fid)
            continue
        if raw_val is None:
            grouped_raw.setdefault((exp_concept, ctx_key), []).append((fid, None, None, None))
            continue

        exact_type = isinstance(raw_val, (str, int, Decimal)) and not isinstance(raw_val, bool)
        dec_val = to_exact_decimal(raw_val) if exact_type else None
        if dec_val is None:
            if not has_unit and raw_dec is not None:
                raise UpstreamStandardError("XBRL_NON_NUMERIC_WITH_DECIMALS", f"Fact `{fid}` with decimals requires a bounded numeric value")
            if not exact_type:
                raise UpstreamStandardError("XBRL_NON_EXACT_VALUE", f"Numeric fact `{fid}` value must be decimal string or int")
            raise UpstreamStandardError("XBRL_INVALID_NUMERIC_VALUE", f"Fact `{fid}` value is not a valid bounded Decimal")

        if raw_dec in ("INF", None):
            d_int: Optional[int] = None
        elif not isinstance(raw_dec, bool) and isinstance(raw_dec, int) and abs(raw_dec) <= MAX_XBRL_DECIMALS:
            d_int = raw_dec
        else:
            raise UpstreamStandardError("XBRL_INVALID_DECIMALS", f"Fact `{fid}` has invalid `decimals`: {raw_dec!r}")

        iv, over_prec = _xbrl_fact_interval(dec_val, d_int, rounding_mode)
        if over_prec:
            diags.append(UpstreamDiagnostic("XBRL_FACT_EXCEEDS_DECLARED_DECIMALS", "ERROR", fid, f"Fact `{fid}` (`{dec_val}`) exceeds `decimals={d_int}`.", (fid, exp_concept)))
        grouped_raw.setdefault((exp_concept, ctx_key), []).append((fid, dec_val, d_int, iv))

    resolved: Dict[Tuple[str, Tuple[Tuple[str, str], ...]], Tuple[Tuple[str, ...], Optional[Decimal], Optional[_ExactInterval], bool]] = {}
    all_contexts: Set[Tuple[Tuple[str, str], ...]] = set()

    for (concept, ctx_key), entries in grouped_raw.items():
        all_contexts.add(ctx_key)
        fids = tuple(e[0] for e in entries)
        if any(e[1] is not None and e[3] is None for e in entries):
            resolved[(concept, ctx_key)] = (fids, None, None, True)
            continue
        nils = [e for e in entries if e[1] is None]
        nums = [e for e in entries if e[1] is not None]
        if nils and nums:
            diags.append(UpstreamDiagnostic("XBRL_INCONSISTENT_DUPLICATE_FACT", "ERROR", fids[0], f"Duplicate facts {fids} mix nil and non-nil.", fids))
            resolved[(concept, ctx_key)] = (fids, None, None, True)
        elif not nums:
            if len(nils) > 1:
                diags.append(UpstreamDiagnostic("XBRL_DUPLICATE_FACT_MERGED", "NOTICE", fids[0], f"Merged {len(nils)} nil duplicates {fids}.", fids))
            resolved[(concept, ctx_key)] = (fids, None, None, False)
        elif len(nums) == 1:
            resolved[(concept, ctx_key)] = (fids, nums[0][1], nums[0][3], False)
        else:
            seen_by_dec: Dict[Optional[int], Decimal] = {}
            same_dec_bad = False
            merged_iv = nums[0][3]
            assert merged_iv is not None
            for _, v_n, d_n, iv_n in nums:
                assert v_n is not None and iv_n is not None
                if d_n in seen_by_dec and seen_by_dec[d_n] != v_n:
                    same_dec_bad = True
                seen_by_dec[d_n] = v_n
                merged_iv = merged_iv.intersect(iv_n)
            if same_dec_bad or merged_iv.is_empty():
                diags.append(UpstreamDiagnostic("XBRL_INCONSISTENT_DUPLICATE_FACT", "ERROR", fids[0], f"Duplicate facts {fids} have incompatible values.", fids))
                resolved[(concept, ctx_key)] = (fids, None, None, True)
            else:
                diags.append(UpstreamDiagnostic("XBRL_DUPLICATE_FACT_MERGED", "NOTICE", fids[0], f"Merged duplicates {fids} into `{merged_iv.format_math()}`.", fids))
                # Equal precision implies equal value. Break display ties by scale, then the sign of zero.
                rep_val = max(nums, key=lambda item: (
                    item[2] is None, item[2] if item[2] is not None else 0,
                    -int(item[1].as_tuple().exponent), not item[1].is_signed(),
                ))[1]
                resolved[(concept, ctx_key)] = (fids, rep_val, merged_iv, False)

    bindings_out: List[XbrlBindingResult] = []
    seen_rules: Set[str] = set()
    for r_idx, raw_r in enumerate(raw_rules):
        if not isinstance(raw_r, Mapping):
            raise UpstreamStandardError("XBRL_INVALID_RULE", f"`rules[{r_idx}]` must be an object")
        rule_id = raw_r.get("rule_id")
        if not isinstance(rule_id, str) or not rule_id.strip() or rule_id in seen_rules:
            raise UpstreamStandardError("XBRL_INVALID_RULE", f"`rules[{r_idx}].rule_id` must be a unique non-empty string")
        seen_rules.add(rule_id)
        tot_concept = _expand_qname(raw_r.get("total_concept", ""), man_ns, f"rules[{rule_id}].total_concept")
        req_all = bool(raw_r.get("require_all_items", False))
        raw_items = raw_r.get("items")
        if not isinstance(raw_items, list) or not raw_items:
            raise UpstreamStandardError("XBRL_INVALID_RULE", f"Rule `{rule_id}` requires non-empty `items`")

        parsed_items: List[Tuple[str, Decimal]] = []
        seen_ic: Set[str] = set()
        for i_idx, it in enumerate(raw_items):
            if not isinstance(it, Mapping):
                raise UpstreamStandardError("XBRL_INVALID_RULE", f"`rules[{rule_id}].items[{i_idx}]` must be an object")
            ic = _expand_qname(it.get("concept", ""), man_ns, f"rules[{rule_id}].items[{i_idx}].concept")
            if ic in seen_ic or ic == tot_concept:
                raise UpstreamStandardError("XBRL_INVALID_RULE", f"Duplicate or self-referential item `{ic}` in `{rule_id}`")
            seen_ic.add(ic)
            raw_w = it.get("weight", "1")
            if isinstance(raw_w, (bool, float)) or not isinstance(raw_w, (str, int, Decimal)):
                raise UpstreamStandardError("XBRL_INVALID_WEIGHT", f"Weight in `{rule_id}` must be exact Decimal string or int")
            w_dec = to_exact_decimal(raw_w)
            if w_dec is None or w_dec == 0:
                raise UpstreamStandardError("XBRL_INVALID_WEIGHT", f"Weight in `{rule_id}` must be finite non-zero Decimal")
            parsed_items.append((ic, w_dec))

        dim_filter_raw = raw_r.get("dimension_filter", {})
        if not isinstance(dim_filter_raw, Mapping):
            raise UpstreamStandardError("XBRL_INVALID_RULE", f"`dimension_filter` in `{rule_id}` must be an object")
        exp_filter = {
            (_expand_qname(fk, man_ns, f"rules[{rule_id}].dimension_filter") if ":" in fk else fk): _expand_dim_value(fk, fv, man_ns, f"rules[{rule_id}].dimension_filter")
            for fk, fv in dim_filter_raw.items()
        }

        for ref_c in (tot_concept, *(ic for ic, _ in parsed_items)):
            if ref_c in unitless_fids_by_concept:
                u_fids = tuple(unitless_fids_by_concept[ref_c])
                diags.append(UpstreamDiagnostic("XBRL_MISSING_UNIT_DIMENSION", "ERROR", rule_id, f"Unit-less calculation concept `{ref_c}` has no fact establishing its numeric type.", u_fids))

        for ctx_key in sorted(all_contexts):
            ctx_dict = dict(ctx_key)
            if any(ctx_dict.get(fk) != fv for fk, fv in exp_filter.items()):
                continue
            tot_entry = resolved.get((tot_concept, ctx_key))
            if tot_entry is None or tot_entry[3]:
                continue
            tot_fids, tot_pt, tot_iv, _ = tot_entry
            if tot_pt is None or tot_iv is None:
                if req_all:
                    diags.append(UpstreamDiagnostic("XBRL_NIL_TOTAL_UNDER_STRICT_POLICY", "ERROR", rule_id, f"Total `{tot_concept}` is nil.", tot_fids))
                continue
            comp_fids: List[str] = []
            missing: List[str] = []
            comp_err = False
            sum_iv = _ExactInterval(Decimal(0), Decimal(0), True, True)
            sum_pt = Decimal(0)
            present = 0
            for ic, w_dec in parsed_items:
                c_entry = resolved.get((ic, ctx_key))
                if c_entry is None:
                    missing.append(ic)
                elif c_entry[3]:
                    comp_err = True
                    break
                elif c_entry[1] is None or c_entry[2] is None:
                    missing.append(ic)
                else:
                    present += 1
                    comp_fids.extend(c_entry[0])
                    sum_iv = sum_iv.add(c_entry[2].scale(w_dec))
                    sum_pt = _add_exact(sum_pt, _multiply_exact(c_entry[1], w_dec))

            if comp_err:
                continue
            if req_all and missing:
                diags.append(UpstreamDiagnostic("XBRL_MISSING_REQUIRED_COMPONENT", "ERROR", rule_id, f"Missing required component(s): {missing}.", (*tot_fids, *missing)))
                continue
            if present == 0:
                continue

            inter = tot_iv.intersect(sum_iv)
            ok = not inter.is_empty()
            disc = _add_exact(tot_pt, sum_pt.copy_negate())
            bindings_out.append(
                XbrlBindingResult(
                    rule_id=rule_id,
                    total_concept=tot_concept,
                    context_dimensions=ctx_key,
                    is_consistent=ok,
                    total_fact_ids=tot_fids,
                    component_fact_ids=tuple(comp_fids),
                    reported_total=format(tot_pt, "f"),
                    computed_point_sum=format(sum_pt, "f"),
                    point_discrepancy=format(disc, "f"),
                    total_interval=tot_iv.format_math(),
                    sum_interval=sum_iv.format_math(),
                    intersection_interval=inter.format_math() if ok else None,
                )
            )
            if not ok:
                diags.append(
                    UpstreamDiagnostic(
                        "XBRL_CALCULATION_INCONSISTENT",
                        "ERROR",
                        rule_id,
                        f"Rule `{rule_id}` interval mismatch: total {tot_iv.format_math()} vs sum {sum_iv.format_math()}.",
                        (*tot_fids, *comp_fids),
                    )
                )

    has_error = any(d.severity == "ERROR" for d in diags)
    is_consistent = (not has_error) and all(b.is_consistent for b in bindings_out)
    if not bindings_out and not has_error and raw_rules:
        diags.append(UpstreamDiagnostic("XBRL_NO_APPLICABLE_BINDINGS", "NOTICE", manifest_id.strip(),
                                        "No calculation rule matched a complete numeric fact binding in the report.", ()))
    return XbrlAuditReport(
        manifest_id=manifest_id.strip(),
        manifest_version=manifest_ver.strip(),
        rounding_mode=rounding_mode,
        fact_count=len(raw_facts),
        checked_binding_count=len(bindings_out),
        is_consistent=is_consistent,
        binding_status="INCONSISTENT" if not is_consistent else (
            "VERIFIED_BINDINGS" if bindings_out else "NO_APPLICABLE_BINDINGS"
        ),
        bindings=tuple(bindings_out),
        diagnostics=tuple(diags),
    )
