# -*- coding: utf-8 -*-
"""Hardened, Harness-Neutral JSON-RPC 2.0 stdio MCP Server for Logos Formal Kernel (`v1.0.0`, Occam edition).

Portability & Security Invariants:
- Pure Python standard library (`dependencies = []`), zero host filesystem read/write access in RPC tools
- Supports MCP protocol revisions `2024-11-05`, `2025-03-26` (including JSON-RPC 2.0 batches), `2025-06-18`, `2025-11-25`, plus `server/discover`
- Dual framing: newline-delimited JSONL AND full header-block LSP `Content-Length` framing (`10 MiB` request/response cap, `64 MiB` drain cap)
- Zero host-specific environment variable coupling — runs identically across Claude Code, Codex CLI, Cursor, Gemini CLI, Windsurf, and Hermes Agent.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from decimal import Decimal
import json
import sys
from typing import Any, BinaryIO, Dict, List, Mapping, Optional, Sequence, Tuple, Union

from .compare import compare_formalizations
from .invariants import TemporalConstraint, to_exact_decimal
from .json_ast import (
    ASTValidationError,
    MAX_AST_IDENT_CHARS,
    conjoin_formulas,
    countermodel_to_dict,
    formula_from_dict,
    parse_formula_list,
    strict_json_loads,
    validate_folded_formula_lists,
    validate_signature_consistency,
)
from .l0_calculus import (
    And,
    Or,
    QueryVerdict,
    _purification_details,
    check_consistency,
    check_entailment,
)
from .proofcheck import verify_evaluation_receipt_proof
from .reglint import ClauseEntry, ScheduleTable, _extract_inline_refs, lint_clause_document
from .solver_bridge import (
    UnsupportedBridgeFragmentError,
    check_entailment_hybrid,
    cross_check_entailment_with_smt,
    probe_external_solvers,
    to_dimacs_cnf,
    to_lean4_challenge,
    to_smtlib2,
    to_tptp_tff,
)
from .universal_pipeline import verify_proposal_record
from .upstream_core import lint_akoma_ntoso_xml, project_aif_json, solve_iccma_af
from .upstream_dmn import analyze_dmn_decision_table
from .upstream_xbrl import audit_xbrl_json_calculations

SERVER_NAME = "logos-formal-kernel"
SERVER_VERSION = "1.0.0"
MAX_MCP_FRAME_BYTES = 10 * 1024 * 1024
MAX_MCP_DRAIN_BYTES = 64 * 1024 * 1024
MAX_BLANK_PREAMBLE_BYTES = 64
MAX_HEADER_LINES = 32  # Includes the terminating blank line (at most 31 header fields).
MAX_HEADER_LINE_BYTES = 4096
MAX_RPC_ID_CHARS = 128
MAX_MCP_BATCH_ITEMS = 64
MAX_MCP_ARRAY_ITEMS = 4096
MAX_MCP_STRING_CHARS = 262144
MAX_MCP_LINT_CLAUSES = 256
MAX_MCP_CLAUSE_ID_CHARS = 64
MAX_MCP_TOTAL_LINT_REFS = 512
_RFC7230_TCHAR_BYTES = frozenset(b"!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")
_ASCII_JSON_ENCODER = json.JSONEncoder(ensure_ascii=True, allow_nan=False, separators=(",", ":"))
SUPPORTED_PROTOCOLS = ("2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25")
BATCH_ALLOWED_PROTOCOLS = ("2025-03-26",)
DEFAULT_PROTOCOL_VERSION = "2024-11-05"


@dataclass
class MCPSessionState:
    """Tracks per-connection MCP lifecycle and negotiated protocol revision."""

    negotiated_protocol: Optional[str] = None
    initialized_notified: bool = False


def build_doctor_report(*, allow_subprocess: bool = False) -> Dict[str, Any]:
    """Deterministic environment capability diagnostic (`allow_subprocess=False` inside in-memory MCP)."""
    solvers = probe_external_solvers(allow_subprocess=allow_subprocess)
    return {
        "kernel": SERVER_NAME,
        "version": SERVER_VERSION,
        "status": "ok",
        "python": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
        "platform": sys.platform,
        "supported_mcp_protocols": list(SUPPORTED_PROTOCOLS),
        "external_solvers": solvers,
    }


_FMS_ARR: Dict[str, Any] = {"type": "array", "items": {"type": "object"}}
_FM_OBJ: Dict[str, Any] = {"type": "object"}
_DOM_PROP: Dict[str, Any] = {"type": "string", "enum": ["constant", "variable"], "default": "constant"}
_EPI_PROP: Dict[str, Any] = {"type": "string", "enum": ["T", "S4", "S5"], "default": "T"}
_INF_PROP: Dict[str, Any] = {"type": "boolean", "default": False}
_BACKEND_PROP: Dict[str, Any] = {"type": "string", "enum": ["auto", "z3-python"], "default": "auto"}
_TIMEOUT_PROP: Dict[str, Any] = {"type": "integer", "minimum": 1, "maximum": 60000, "default": 5000}


def _tool_entry(
    name: str,
    description: str,
    properties: Dict[str, Any],
    required: Sequence[str] = (),
) -> Dict[str, Any]:
    schema: Dict[str, Any] = {"type": "object", "properties": properties, "additionalProperties": False}
    if required:
        schema["required"] = list(required)
    return {"name": name, "description": description, "inputSchema": schema}


TOOLS_CATALOG: List[Dict[str, Any]] = [
    _tool_entry(
        "logos_doctor",
        "Report Logos Formal Kernel version, supported MCP protocols, and in-process solver status (zero host subprocess/filesystem access).",
        {},
    ),
    _tool_entry(
        "logos_check_entailment",
        "Verify bounded multi-sorted FOL / modal / attribution entailment with proof-certificate verification or countermodel synthesis.",
        {"premises": _FMS_ARR, "conclusion": _FM_OBJ, "domain_mode": _DOM_PROP, "epistemic_system": _EPI_PROP, "allow_infinite_model": _INF_PROP},
        ("premises", "conclusion"),
    ),
    _tool_entry(
        "logos_check_consistency",
        "Check joint consistency of Logos formulas and verify any emitted UNSAT closure proof certificate.",
        {"premises": _FMS_ARR, "domain_mode": _DOM_PROP, "epistemic_system": _EPI_PROP, "allow_infinite_model": _INF_PROP},
        ("premises",),
    ),
    _tool_entry(
        "logos_check_purification",
        "Check conservative purification `Models(source) ⊆ Models(purified)` (default `conjunction` over joint claims; optional `disjunction_readings` for ambiguous readings).",
        {
            "source_formulas": _FMS_ARR,
            "purified_formulas": _FMS_ARR,
            "list_semantics": {"type": "string", "enum": ["conjunction", "disjunction_readings"], "default": "conjunction"},
        },
        ("source_formulas", "purified_formulas"),
    ),
    _tool_entry(
        "logos_compare_formalizations",
        "Compare two candidate formalizations symmetrically and return concrete witness models where they diverge.",
        {
            "candidate_a": _FMS_ARR,
            "candidate_b": _FMS_ARR,
            "shared_background": _FMS_ARR,
            "domain_mode": _DOM_PROP,
            "epistemic_system": _EPI_PROP,
            "require_shared_vocabulary": {"type": "boolean", "default": False},
        },
        ("candidate_a", "candidate_b"),
    ),
    _tool_entry(
        "logos_lint_clauses",
        "Run deterministic structural reference, circular definition, and exact Decimal schedule-reconciliation linting.",
        {
            "clauses": _FMS_ARR,
            "required_terms": {"type": "array", "items": {"type": "string"}},
            "schedules": _FMS_ARR,
        },
        ("clauses",),
    ),
    _tool_entry(
        "logos_verify_proposal",
        "Verify an in-memory structured proposal record across L0–L3 and conservation/temporal gates (`legacy-v04` inline mode; zero host filesystem access).",
        {
            "proposal": _FM_OBJ,
            "mode": {"type": "string", "enum": ["full", "academic-l0"], "default": "full"},
            "audit_profile": {"type": "string", "enum": ["legacy-v04"], "default": "legacy-v04"},
            "strict_governance": {"type": "boolean", "default": False},
        },
        ("proposal",),
    ),
    _tool_entry(
        "logos_export_formal",
        "Export Logos formulas into standard `smtlib2`, quantifier-free `dimacs`, `tptp`, or `lean4` verification artifacts.",
        {
            "target_format": {"type": "string", "enum": ["smtlib2", "dimacs", "tptp", "lean4"]},
            "premises": _FMS_ARR,
            "conclusion": _FM_OBJ,
            "temporal_constraints": _FMS_ARR,
            "namespace": {"type": "string", "default": "LogosChallenge"},
            "theorem_name": {"type": "string", "default": "target_goal"},
        },
        ("target_format", "premises"),
    ),
    _tool_entry(
        "logos_solve_hybrid",
        "Run Logos L0 + temporal invariants first and escalate bounded `UNDETERMINED` queries to preloaded in-process `z3-python` (zero subprocesses or dynamic native loads).",
        {"premises": _FMS_ARR, "conclusion": _FM_OBJ, "temporal_constraints": _FMS_ARR, "backend": _BACKEND_PROP, "timeout_ms": _TIMEOUT_PROP},
        ("premises", "conclusion"),
    ),
    _tool_entry(
        "logos_cross_check_smt",
        "Run Logos L0 and preloaded in-process `z3-python` strictly independently to audit differential soundness (zero subprocesses or dynamic native loads).",
        {"premises": _FMS_ARR, "conclusion": _FM_OBJ, "backend": _BACKEND_PROP, "timeout_ms": _TIMEOUT_PROP},
        ("premises", "conclusion"),
    ),
    _tool_entry(
        "logos_audit_xbrl_json",
        "Audit an `xBRL-JSON 1.0` report against a version-pinned `Calculations 1.1` rounding/truncation rule manifest with duplicate-fact gates.",
        {
            "report_doc": {"type": ["object", "string"]},
            "rule_manifest": {"type": ["object", "string"]},
        },
        ("report_doc", "rule_manifest"),
    ),
    _tool_entry(
        "logos_analyze_dmn_table",
        "Statically analyze an OMG `DMN 1.6`/`1.5` S-FEEL decision table for overlaps, conflicts, gaps, unreachability, and union shadowing.",
        {
            "dmn_xml": {"type": "string"},
            "decision_id": {"type": "string"},
            "external_domains": _FM_OBJ,
            "require_total_coverage": {"type": "boolean", "default": True},
        },
        ("dmn_xml",),
    ),
    _tool_entry(
        "logos_lint_akoma_ntoso",
        "Extract FRBR metadata and structural/definitional reference graphs from OASIS `Akoma Ntoso` (`AKN 3.0`/`3.1`/`CSD03`) XML and run `reglint`.",
        {
            "akn_xml": {"type": "string"},
            "required_terms": {"type": "array", "items": {"type": "string"}},
            "explicit_definition_refs": _FM_OBJ,
        },
        ("akn_xml",),
    ),
    _tool_entry(
        "logos_audit_argumentation",
        "Solve `ICCMA 2025/2027` `p af <n>` Dung grounded extensions or run loss-aware `AIFdb`/`OVA3` JSON argumentation projection.",
        {
            "format": {"type": "string", "enum": ["iccma_af", "aif_json"]},
            "payload": {"type": ["string", "object"]},
        },
        ("format", "payload"),
    ),
]


_TOOL_SCHEMA_MAP: Dict[str, Dict[str, Any]] = {t["name"]: t["inputSchema"] for t in TOOLS_CATALOG}


def _validate_tool_args_envelope(
    name: str,
    arguments: Mapping[str, Any],
    *,
    allow_subprocess: bool = False,
) -> None:
    schema = _TOOL_SCHEMA_MAP.get(name)
    if schema is None:
        raise KeyError(f"Unknown MCP tool: {name!r}")
    if not isinstance(arguments, Mapping):
        raise ASTValidationError("Tool arguments must be a JSON object")
    props = schema.get("properties", {})
    if schema.get("additionalProperties") is False:
        unknown = [k for k in arguments.keys() if k not in props]
        if unknown:
            raise ASTValidationError(f"Unexpected argument(s) for `{name}`: {unknown}")
    for req_k in schema.get("required", ()):
        if req_k not in arguments:
            raise ASTValidationError(f"Missing required argument `{req_k}` for `{name}`")
    for k, val in arguments.items():
        prop_spec = props.get(k, {})
        expected_type = prop_spec.get("type")
        if isinstance(expected_type, list):
            if isinstance(val, str):
                if "string" not in expected_type:
                    raise ASTValidationError(f"`{k}` does not accept string")
                if len(val) > MAX_MCP_STRING_CHARS:
                    raise ASTValidationError(f"`{k}` exceeds maximum string length ({MAX_MCP_STRING_CHARS})")
            elif isinstance(val, Mapping):
                if "object" not in expected_type:
                    raise ASTValidationError(f"`{k}` does not accept JSON object")
            else:
                raise ASTValidationError(f"`{k}` must match {expected_type}, got {type(val).__name__}")
        if expected_type == "array":
            if not isinstance(val, list):
                raise ASTValidationError(f"`{k}` must be a JSON array, got {type(val).__name__}")
            if len(val) > MAX_MCP_ARRAY_ITEMS:
                raise ASTValidationError(f"`{k}` exceeds maximum length ({MAX_MCP_ARRAY_ITEMS})")
        if expected_type == "object" and not isinstance(val, Mapping):
            raise ASTValidationError(f"`{k}` must be a JSON object, got {type(val).__name__}")
        if expected_type == "string":
            if not isinstance(val, str):
                raise ASTValidationError(f"`{k}` must be a string, got {type(val).__name__}")
            if len(val) > MAX_MCP_STRING_CHARS:
                raise ASTValidationError(f"`{k}` exceeds maximum string length ({MAX_MCP_STRING_CHARS})")
        if expected_type == "boolean" and not isinstance(val, bool):
            raise ASTValidationError(f"`{k}` must be a boolean, got {type(val).__name__}")
        if expected_type == "integer":
            if isinstance(val, bool) or not isinstance(val, int):
                raise ASTValidationError(f"`{k}` must be an integer, got {type(val).__name__}")
            lo, hi = prop_spec.get("minimum"), prop_spec.get("maximum")
            if (lo is not None and val < lo) or (hi is not None and val > hi):
                raise ASTValidationError(f"`{k}` must be an integer in [{lo}, {hi}], got {val!r}")
        if "enum" in prop_spec:
            allowed_vals = (
                ("auto", "z3-python", "z3-cli", "cvc5-cli")
                if (allow_subprocess and k == "backend" and name in ("logos_solve_hybrid", "logos_cross_check_smt"))
                else tuple(prop_spec["enum"])
            )
            if val not in allowed_vals:
                raise ASTValidationError(f"`{k}` must be one of {list(allowed_vals)}, got {val!r}")


def _req_str(obj: Mapping[str, Any], key: str, ctx: str, *, max_len: int = MAX_AST_IDENT_CHARS) -> str:
    val = obj.get(key)
    if not isinstance(val, str) or not val or len(val) > max_len:
        raise ASTValidationError(f"`{ctx}.{key}` must be a non-empty bounded string (<= {max_len} chars)")
    return val


def _opt_str_list(obj: Mapping[str, Any], key: str, ctx: str, *, max_item_len: int = MAX_AST_IDENT_CHARS) -> Tuple[str, ...]:
    if key not in obj:
        return ()
    raw = obj[key]
    if not isinstance(raw, list) or len(raw) > MAX_MCP_ARRAY_ITEMS or any(not isinstance(x, str) or len(x) > max_item_len for x in raw):
        raise ASTValidationError(f"`{ctx}.{key}` must be a bounded array of strings")
    return tuple(raw)


def _req_num_value(val: Any, ctx: str) -> Union[str, int, Decimal]:
    if isinstance(val, bool) or not isinstance(val, (str, int, Decimal)) or to_exact_decimal(val) is None:
        raise ASTValidationError(f"`{ctx}` must be a finite bounded decimal string or integer")
    return val


def _check_obj_keys(obj: Any, allowed: Sequence[str], ctx: str) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise ASTValidationError(f"`{ctx}` must be an object")
    extra = [k for k in obj.keys() if k not in allowed]
    if extra:
        raise ASTValidationError(f"Unexpected key(s) in `{ctx}`: {extra}")
    return obj


def _parse_temporal_list(arguments: Mapping[str, Any]) -> List[TemporalConstraint]:
    if "temporal_constraints" not in arguments:
        return []
    out: List[TemporalConstraint] = []
    allowed_keys = ("left_event", "kind", "relation", "right_event", "source_claim_id")
    for idx, raw_item in enumerate(arguments["temporal_constraints"]):
        ctx = f"temporal_constraints[{idx}]"
        item = _check_obj_keys(raw_item, allowed_keys, ctx)
        if "kind" in item and "relation" in item and item["kind"] != item["relation"]:
            raise ASTValidationError(f"Conflicting `kind` and `relation` in `{ctx}`")
        rel_val = item["kind"] if "kind" in item else item.get("relation")
        if not isinstance(rel_val, str) or rel_val not in ("<", "=="):
            raise ASTValidationError(f"`{ctx}.kind` must be '<' or '=='")
        sc_id = _req_str(item, "source_claim_id", ctx) if "source_claim_id" in item else "mcp"
        out.append(
            TemporalConstraint(
                left_event=_req_str(item, "left_event", ctx),
                kind=rel_val,
                right_event=_req_str(item, "right_event", ctx),
                source_claim_id=sc_id,
            )
        )
    return out


def _serialize_l0_receipt(rec: Any, prems: Any, conc: Any, dm: str, es: str, model_key: str) -> Dict[str, Any]:
    cert_verified = (
        verify_evaluation_receipt_proof(premises=prems, conclusion=conc, receipt=rec, domain_mode=dm, epistemic_system=es)[0]
        if rec.proof_certificate is not None
        else None
    )
    return {
        "parse_status": rec.parse_status.value,
        "verdict": rec.verdict.value,
        "proof_certificate_present": rec.proof_certificate is not None,
        "proof_certificate_verified": cert_verified,
        model_key: countermodel_to_dict(rec.countermodel) if rec.countermodel else None,
        "notes": list(rec.notes),
    }


def dispatch_tool_call(
    name: str,
    arguments: Mapping[str, Any],
    *,
    allow_subprocess: bool = False,
) -> Dict[str, Any]:
    _validate_tool_args_envelope(name, arguments, allow_subprocess=allow_subprocess)
    if name == "logos_doctor":
        return build_doctor_report(allow_subprocess=allow_subprocess)

    if name in ("logos_check_entailment", "logos_check_consistency"):
        f_budget = [0]
        prems = parse_formula_list(arguments["premises"], "premises", f_budget)
        dm = arguments.get("domain_mode", "constant")
        es = arguments.get("epistemic_system", "T")
        inf = arguments.get("allow_infinite_model", False)
        if name == "logos_check_entailment":
            conc = formula_from_dict(arguments["conclusion"], node_budget=f_budget)
            rec = check_entailment(prems, conc, domain_mode=dm, epistemic_system=es, allow_infinite_model=inf)
            return _serialize_l0_receipt(rec, prems, conc, dm, es, "countermodel")
        rec = check_consistency(prems, domain_mode=dm, epistemic_system=es, allow_infinite_model=inf)
        return _serialize_l0_receipt(rec, prems, None, dm, es, "model_witness")

    if name == "logos_check_purification":
        f_budget = [0]
        src = parse_formula_list(arguments["source_formulas"], "source_formulas", f_budget)
        pur = parse_formula_list(arguments["purified_formulas"], "purified_formulas", f_budget)
        sem = arguments.get("list_semantics", "conjunction")
        validate_folded_formula_lists(
            src, pur, op=(And if sem == "conjunction" else Or), node_budget=f_budget, check_depth=True
        )
        validate_signature_consistency([*src, *pur])
        chosen_idx, true_indices = None, ()
        if sem == "disjunction_readings":
            status, cm, reason, chosen_idx, true_indices = _purification_details(src, pur)
            ok = status == "ENTAILED"
        elif not pur:
            ok, cm, reason = True, None, "Empty purified conjunction is vacuously entailed"
        else:
            rec_p = check_entailment(src, conjoin_formulas(pur))
            ok = rec_p.verdict == QueryVerdict.ENTAILED
            cm = rec_p.countermodel if not ok else None
            if ok:
                reason = "Purified conjunction is entailed by source_formulas"
            elif rec_p.verdict in (QueryVerdict.NOT_ENTAILED, QueryVerdict.REFUTED):
                reason = f"Purified conjunction is not entailed by source_formulas ({rec_p.verdict.value})"
            else:
                reason = f"Conservativity check unverified ({rec_p.verdict.value}); refusing unverified release"
        return {
            "conservative": ok,
            "list_semantics": sem,
            "source_reading_index": chosen_idx,
            "satisfied_source_reading_indices": list(true_indices),
            "reason": reason,
            "countermodel": countermodel_to_dict(cm) if cm else None,
        }

    if name == "logos_compare_formalizations":
        f_budget = [0]
        ca = parse_formula_list(arguments["candidate_a"], "candidate_a", f_budget)
        cb = parse_formula_list(arguments["candidate_b"], "candidate_b", f_budget)
        bg = parse_formula_list(arguments["shared_background"], "shared_background", f_budget) if "shared_background" in arguments else []
        validate_folded_formula_lists(ca, cb, node_budget=f_budget)
        return compare_formalizations(
            ca,
            cb,
            shared_background=bg,
            domain_mode=arguments.get("domain_mode", "constant"),
            epistemic_system=arguments.get("epistemic_system", "T"),
            require_shared_vocabulary=arguments.get("require_shared_vocabulary", False),
        ).to_dict()

    if name == "logos_lint_clauses":
        if len(arguments["clauses"]) > MAX_MCP_LINT_CLAUSES:
            raise ASTValidationError(f"`clauses` exceeds maximum clause count ({MAX_MCP_LINT_CLAUSES})")
        allowed_c_keys = ("clause_id", "text", "refs", "defined_terms", "definition_refs")
        req_terms = _opt_str_list(arguments, "required_terms", "arguments")
        clauses: List[ClauseEntry] = []
        total_ref_edges = len(arguments["clauses"]) * len(req_terms)
        if total_ref_edges > MAX_MCP_TOTAL_LINT_REFS:
            raise ASTValidationError(f"`logos_lint_clauses` exceeds bounded term-clause scan budget ({MAX_MCP_TOTAL_LINT_REFS})")
        for idx, raw_c in enumerate(arguments["clauses"]):
            c_ctx = f"clauses[{idx}]"
            c = _check_obj_keys(raw_c, allowed_c_keys, c_ctx)
            c_txt = c.get("text", "")
            if not isinstance(c_txt, str) or len(c_txt) > MAX_MCP_STRING_CHARS:
                raise ASTValidationError(f"`{c_ctx}.text` must be a bounded string")
            c_refs = _opt_str_list(c, "refs", c_ctx, max_item_len=MAX_MCP_CLAUSE_ID_CHARS)
            c_defs = _opt_str_list(c, "defined_terms", c_ctx)
            c_def_refs = _opt_str_list(c, "definition_refs", c_ctx, max_item_len=MAX_MCP_CLAUSE_ID_CHARS)
            inl_refs = _extract_inline_refs(c_txt)
            if any(len(r) > MAX_MCP_CLAUSE_ID_CHARS for r in inl_refs):
                raise ASTValidationError(f"Inline reference in `{c_ctx}.text` exceeds maximum clause ID length ({MAX_MCP_CLAUSE_ID_CHARS})")
            total_ref_edges += len(c_refs) + len(c_defs) + len(c_def_refs) + len(inl_refs)
            if total_ref_edges > MAX_MCP_TOTAL_LINT_REFS:
                raise ASTValidationError(f"`logos_lint_clauses` exceeds bounded total reference edges ({MAX_MCP_TOTAL_LINT_REFS})")
            clauses.append(
                ClauseEntry(
                    clause_id=_req_str(c, "clause_id", c_ctx, max_len=MAX_MCP_CLAUSE_ID_CHARS),
                    text=c_txt,
                    refs=c_refs,
                    defined_terms=c_defs,
                    definition_refs=c_def_refs,
                )
            )

        schedules: List[ScheduleTable] = []
        allowed_s_keys = ("table_id", "declared_total", "rows", "tolerance")
        for sidx, raw_s in enumerate(arguments.get("schedules", ())):
            s_ctx = f"schedules[{sidx}]"
            s = _check_obj_keys(raw_s, allowed_s_keys, s_ctx)
            if "declared_total" not in s:
                raise ASTValidationError(f"Missing `{s_ctx}.declared_total`")
            raw_rows = s.get("rows", [])
            if not isinstance(raw_rows, list) or len(raw_rows) > MAX_MCP_ARRAY_ITEMS:
                raise ASTValidationError(f"`{s_ctx}.rows` must be a bounded array")
            parsed_rows = []
            for ridx, r in enumerate(raw_rows):
                if not isinstance(r, list) or len(r) != 2 or not isinstance(r[0], str) or len(r[0]) > MAX_AST_IDENT_CHARS:
                    raise ASTValidationError(f"`{s_ctx}.rows[{ridx}]` must be `[label_str, amount]`")
                parsed_rows.append((r[0], _req_num_value(r[1], f"{s_ctx}.rows[{ridx}][1]")))
            schedules.append(
                ScheduleTable(
                    table_id=_req_str(s, "table_id", s_ctx),
                    declared_total=_req_num_value(s["declared_total"], f"{s_ctx}.declared_total"),
                    rows=tuple(parsed_rows),
                    tolerance=_req_num_value(s.get("tolerance", "0"), f"{s_ctx}.tolerance"),
                )
            )

        return asdict(lint_clause_document(clauses, required_terms=req_terms, schedules=schedules))

    if name == "logos_verify_proposal":
        prop = arguments["proposal"]
        mode = arguments.get("mode", "full")
        prof = arguments.get("audit_profile", "legacy-v04")
        res = verify_proposal_record(
            dict(prop),
            allow_l3=(mode == "full"),
            trusted_corpus=None,
            strict_governance=arguments.get("strict_governance", False),
            audit_profile=prof,
        )
        return asdict(res)

    if name == "logos_export_formal":
        f_budget = [0]
        fmt = arguments["target_format"]
        prems = parse_formula_list(arguments["premises"], "premises", f_budget)
        conc = formula_from_dict(arguments["conclusion"], node_budget=f_budget) if "conclusion" in arguments else None
        tcs = _parse_temporal_list(arguments)
        if tcs and fmt != "smtlib2":
            raise UnsupportedBridgeFragmentError(f"`temporal_constraints` export is only supported for `smtlib2`, not `{fmt}`")
        if fmt == "smtlib2":
            text = to_smtlib2(prems, conc, temporal_constraints=tcs)
            return {"format": "smtlib2", "artifact": text}
        if fmt == "dimacs":
            enc = to_dimacs_cnf(prems, conc)
            return {
                "format": "dimacs",
                "artifact": enc.dimacs_text,
                "num_vars": enc.num_vars,
                "num_clauses": enc.num_clauses,
                "var_to_atom": {str(k): v for k, v in enc.var_to_atom.items()},
                "sha256": enc.sha256,
            }
        if fmt == "tptp":
            return {"format": "tptp", "artifact": to_tptp_tff(prems, conc)}
        if fmt == "lean4":
            if conc is None:
                raise ASTValidationError("`conclusion` is required for `lean4` challenge export")
            return {
                "format": "lean4",
                "artifact": to_lean4_challenge(
                    prems,
                    conc,
                    namespace=arguments.get("namespace", "LogosChallenge"),
                    theorem_name=arguments.get("theorem_name", "target_goal"),
                ),
            }
        raise ASTValidationError(f"Unsupported `target_format`: {fmt!r}")

    if name == "logos_solve_hybrid":
        f_budget = [0]
        prems = parse_formula_list(arguments["premises"], "premises", f_budget)
        conc = formula_from_dict(arguments["conclusion"], node_budget=f_budget)
        tcs = _parse_temporal_list(arguments)
        rep_h = check_entailment_hybrid(
            prems,
            conc,
            temporal_constraints=tcs,
            backend=arguments.get("backend", "auto"),
            timeout_ms=arguments.get("timeout_ms", 5000),
            allow_subprocess=allow_subprocess,
        )
        if rep_h.resolved_by == "invalid_input":
            raise ASTValidationError("INVALID_INPUT: " + "; ".join(rep_h.notes))
        return {
            "verdict": rep_h.verdict.value,
            "resolved_by": rep_h.resolved_by,
            "logos_verdict": rep_h.logos_receipt.verdict.value,
            "logos_premise_witness_verdict": rep_h.logos_premise_witness.verdict.value if rep_h.logos_premise_witness else None,
            "external_premise_status": rep_h.external_premise_check.raw_status if rep_h.external_premise_check else None,
            "external_entailment_status": rep_h.external_entailment_check.raw_status if rep_h.external_entailment_check else None,
            "notes": list(rep_h.notes),
        }

    if name == "logos_cross_check_smt":
        f_budget = [0]
        prems = parse_formula_list(arguments["premises"], "premises", f_budget)
        conc = formula_from_dict(arguments["conclusion"], node_budget=f_budget)
        rep_cc = cross_check_entailment_with_smt(
            prems,
            conc,
            backend=arguments.get("backend", "auto"),
            timeout_ms=arguments.get("timeout_ms", 5000),
            allow_subprocess=allow_subprocess,
        )
        return {
            "status": rep_cc.status,
            "logos_verdict": rep_cc.logos_verdict.value,
            "external_verdict": rep_cc.external_verdict.value,
            "backend": rep_cc.backend,
            "logos_ms": rep_cc.logos_ms,
            "external_ms": rep_cc.external_ms,
            "input_sha256": rep_cc.input_sha256,
            "detail": rep_cc.detail,
        }

    if name == "logos_audit_xbrl_json":
        rep_xbrl = audit_xbrl_json_calculations(arguments["report_doc"], arguments["rule_manifest"])
        return asdict(rep_xbrl)

    if name == "logos_analyze_dmn_table":
        ext_doms_raw = arguments.get("external_domains")
        ext_doms: Optional[Dict[str, str]] = None
        if ext_doms_raw is not None:
            if len(ext_doms_raw) > MAX_MCP_ARRAY_ITEMS:
                raise ASTValidationError("`external_domains` exceeds entry budget")
            ext_doms = {}
            for dk, dv in ext_doms_raw.items():
                if not isinstance(dk, str) or not dk or len(dk) > MAX_AST_IDENT_CHARS or not isinstance(dv, str) or len(dv) > MAX_MCP_STRING_CHARS:
                    raise ASTValidationError("`external_domains` entries must map bounded variable names to S-FEEL strings")
                ext_doms[dk] = dv
        rep_dmn = analyze_dmn_decision_table(
            arguments["dmn_xml"],
            decision_id=arguments.get("decision_id"),
            external_domains=ext_doms,
            require_total_coverage=arguments.get("require_total_coverage", True),
        )
        return asdict(rep_dmn)

    if name == "logos_lint_akoma_ntoso":
        req_terms = _opt_str_list(arguments, "required_terms", "arguments")
        exp_defs_raw = arguments.get("explicit_definition_refs")
        exp_defs: Optional[Dict[str, Tuple[str, ...]]] = None
        if exp_defs_raw is not None:
            if len(exp_defs_raw) > MAX_MCP_LINT_CLAUSES:
                raise ASTValidationError("`explicit_definition_refs` exceeds clause budget")
            exp_defs = {}
            for ck, cv in exp_defs_raw.items():
                if not isinstance(ck, str) or not ck or len(ck) > MAX_MCP_CLAUSE_ID_CHARS:
                    raise ASTValidationError("Invalid clause key in `explicit_definition_refs`")
                if not isinstance(cv, list) or len(cv) > MAX_MCP_ARRAY_ITEMS or any(not isinstance(x, str) or len(x) > MAX_MCP_CLAUSE_ID_CHARS for x in cv):
                    raise ASTValidationError(f"`explicit_definition_refs.{ck}` must be a bounded string array")
                exp_defs[ck] = tuple(cv)
        rep_akn = lint_akoma_ntoso_xml(arguments["akn_xml"], required_terms=req_terms, explicit_definition_refs=exp_defs)
        return asdict(rep_akn)

    if name == "logos_audit_argumentation":
        fmt_arg = arguments["format"]
        pay = arguments["payload"]
        if fmt_arg == "iccma_af":
            if not isinstance(pay, str):
                raise ASTValidationError("`payload` must be a string when `format='iccma_af'`")
            return asdict(solve_iccma_af(pay))
        return asdict(project_aif_json(pay))

    raise KeyError(f"Unknown MCP tool: {name!r}")


def _safe_echo_id(val: Any) -> Optional[Union[str, int]]:
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, str) and len(val) <= MAX_RPC_ID_CHARS:
        return val
    if isinstance(val, int) and len(str(val)) <= 32:
        return val
    return None


def _rpc_error(req_id: Any, code: int, message: str) -> Dict[str, Any]:
    return {"jsonrpc": "2.0", "id": _safe_echo_id(req_id), "error": {"code": code, "message": message}}


def _handle_single_rpc(
    msg: Any,
    session: Optional[MCPSessionState] = None,
    *,
    in_batch: bool = False,
) -> Optional[Dict[str, Any]]:
    if not isinstance(msg, Mapping) or msg.get("jsonrpc") != "2.0":
        return _rpc_error(None, -32600, "Invalid JSON-RPC 2.0 request")

    has_id = "id" in msg
    if has_id and _safe_echo_id(msg["id"]) is None:
        return _rpc_error(None, -32600, "Invalid JSON-RPC 2.0 request ID (must be non-null bounded string or integer)")
    req_id = msg["id"] if has_id else None

    method = msg.get("method")
    if not isinstance(method, str) or not method:
        return _rpc_error(req_id, -32600, "Invalid or missing method")

    if "params" in msg and not isinstance(msg["params"], Mapping):
        return _rpc_error(req_id, -32602, "MCP params must be a JSON object") if has_id else None
    params: Mapping[str, Any] = msg.get("params", {})

    if not has_id:
        if method == "notifications/initialized" and session is not None and session.negotiated_protocol is not None:
            session.initialized_notified = True
        return None

    if method == "initialize":
        if in_batch:
            return _rpc_error(req_id, -32600, "`initialize` must not be sent inside a JSON-RPC batch")
        if session is not None and session.negotiated_protocol is not None:
            return _rpc_error(req_id, -32600, "MCP session is already initialized")
        req_proto = params.get("protocolVersion")
        caps = params.get("capabilities")
        client_info = params.get("clientInfo")
        if not isinstance(req_proto, str) or not req_proto:
            return _rpc_error(req_id, -32602, "`initialize` requires string `protocolVersion`")
        if not isinstance(caps, Mapping):
            return _rpc_error(req_id, -32602, "`initialize` requires object `capabilities`")
        if (
            not isinstance(client_info, Mapping)
            or not isinstance(client_info.get("name"), str)
            or not client_info["name"]
            or not isinstance(client_info.get("version"), str)
            or not client_info["version"]
        ):
            return _rpc_error(req_id, -32602, "`initialize` requires `clientInfo` with non-empty `name` and `version`")
        negotiated = req_proto if req_proto in SUPPORTED_PROTOCOLS else DEFAULT_PROTOCOL_VERSION
        if session is not None:
            session.negotiated_protocol = negotiated
            session.initialized_notified = False
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": negotiated,
                "capabilities": {
                    "tools": {"listChanged": False},
                    "resources": {"listChanged": False},
                    "prompts": {"listChanged": False},
                },
                "serverInfo": {"name": SERVER_NAME, "version": SERVER_VERSION},
            },
        }

    if method == "server/discover":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "supportedVersions": list(SUPPORTED_PROTOCOLS),
                "resultType": "complete",
                "capabilities": {"tools": {"listChanged": False}},
                "serverInfo": {"name": SERVER_NAME, "version": SERVER_VERSION},
                "tools": TOOLS_CATALOG,
            },
        }

    if method == "ping":
        return {"jsonrpc": "2.0", "id": req_id, "result": {}}

    if session is not None and (session.negotiated_protocol is None or not session.initialized_notified):
        return _rpc_error(
            req_id,
            -32002,
            "MCP session not ready; complete `initialize` followed by `notifications/initialized` first",
        )

    _list_results = {
        "tools/list": {"tools": TOOLS_CATALOG},
        "resources/list": {"resources": []},
        "resources/templates/list": {"resourceTemplates": []},
        "prompts/list": {"prompts": []},
    }
    if method in _list_results:
        return {"jsonrpc": "2.0", "id": req_id, "result": _list_results[method]}

    if method == "tools/call":
        t_name = params.get("name")
        if not isinstance(t_name, str) or t_name not in _TOOL_SCHEMA_MAP:
            return _rpc_error(req_id, -32602, f"Unknown or invalid tool name: {t_name!r}")
        if "arguments" in params and not isinstance(params["arguments"], Mapping):
            return _rpc_error(req_id, -32602, "`arguments` must be a JSON object")
        try:
            payload, is_err = dispatch_tool_call(t_name, params.get("arguments", {})), False
        except (ASTValidationError, UnsupportedBridgeFragmentError, ValueError, KeyError, TypeError) as exc:
            payload, is_err = {"error": type(exc).__name__, "message": str(exc)[:300]}, True
        text_out = json.dumps(payload, ensure_ascii=False, allow_nan=False)
        resp_obj = {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "content": [{"type": "text", "text": text_out}],
                "structuredContent": payload,
                "isError": is_err,
            },
        }
        if _bounded_encode_ascii_json(resp_obj) is None:
            return _rpc_error(req_id, -32603, "Tool response exceeds 10 MiB transport frame cap")
        return resp_obj

    return _rpc_error(req_id, -32601, f"Method not found: {method}")


def _bounded_encode_ascii_json(obj: Any, max_bytes: int = MAX_MCP_FRAME_BYTES) -> Optional[bytes]:
    parts: List[str] = []
    total = 0
    for piece in _ASCII_JSON_ENCODER.iterencode(obj):
        total += len(piece)
        if total > max_bytes:
            return None
        parts.append(piece)
    return "".join(parts).encode("ascii")


def handle_jsonrpc_message(
    msg: Any,
    session: Optional[MCPSessionState] = None,
) -> Optional[Union[Dict[str, Any], List[Dict[str, Any]]]]:
    """Handles single JSON-RPC 2.0 objects and `2025-03-26`-gated JSON-RPC 2.0 batches under enforced MCP session state."""
    eff_session = session if session is not None else MCPSessionState()
    if isinstance(msg, list):
        if not msg:
            return _rpc_error(None, -32600, "Empty JSON-RPC 2.0 batch")
        if len(msg) > MAX_MCP_BATCH_ITEMS:
            return _rpc_error(None, -32600, f"JSON-RPC 2.0 batch exceeds maximum item count ({MAX_MCP_BATCH_ITEMS})")
        if eff_session.negotiated_protocol is None or not eff_session.initialized_notified:
            return _rpc_error(None, -32002, "JSON-RPC batching requires an initialized `2025-03-26` MCP session")
        if eff_session.negotiated_protocol not in BATCH_ALLOWED_PROTOCOLS:
            return _rpc_error(
                None,
                -32600,
                f"JSON-RPC batching is not supported in negotiated MCP protocol {eff_session.negotiated_protocol}",
            )
        responses: List[Dict[str, Any]] = []
        batch_bytes = 2
        for item in msg:
            r = _handle_single_rpc(item, session=eff_session, in_batch=True)
            if r is not None:
                enc_r = _bounded_encode_ascii_json(r)
                if enc_r is None:
                    return _rpc_error(None, -32603, "Batch response exceeds 10 MiB transport frame cap")
                batch_bytes += len(enc_r) + (1 if responses else 0)
                if batch_bytes > MAX_MCP_FRAME_BYTES:
                    return _rpc_error(None, -32603, "Batch response exceeds 10 MiB transport frame cap")
                responses.append(r)
        return responses if responses else None
    return _handle_single_rpc(msg, session=eff_session, in_batch=False)


def _read_exact(stream: BinaryIO, n: int) -> bytes:
    chunks: List[bytes] = []
    rem = n
    while rem > 0:
        piece = stream.read(min(65536, rem))
        if not piece:
            break
        chunks.append(piece)
        rem -= len(piece)
    return b"".join(chunks)


def _drain_exact(stream: BinaryIO, n: int) -> bool:
    rem = n
    while rem > 0:
        piece = stream.read(min(65536, rem))
        if not piece:
            return False
        rem -= len(piece)
    return True


def _drain_remainder_of_line(stream: BinaryIO, already_read: int = 0) -> bool:
    drained = already_read
    while drained < MAX_MCP_DRAIN_BYTES:
        step = min(65536, MAX_MCP_DRAIN_BYTES - drained)
        chunk = stream.readline(step)
        if not chunk:
            return False
        drained += len(chunk)
        if chunk.endswith(b"\n"):
            return True
    return False


def _read_next_frame(
    stream: BinaryIO,
) -> Tuple[Optional[bytes], Optional[Tuple[int, str]], str, bool]:
    """Reads one bounded JSONL or LSP `Content-Length` frame synchronously (zero background threads)."""
    first_b = stream.read(1)
    if not first_b:
        return None, None, "jsonl", True

    blank_bytes = 0
    line_ws = bytearray()
    while first_b in (b"\r", b"\n", b" ", b"\t"):
        blank_bytes += 1
        if blank_bytes > MAX_BLANK_PREAMBLE_BYTES:
            return None, (-32700, "Excessive blank preamble bytes"), "jsonl", True
        if first_b == b"\n":
            line_ws.clear()
        else:
            line_ws.extend(first_b)
        first_b = stream.read(1)
        if not first_b:
            return None, None, "jsonl", True

    rest_first = stream.readline(MAX_HEADER_LINE_BYTES)
    prefix = first_b + rest_first
    s_pref = prefix.rstrip(b"\r\n")
    h_left = s_pref.split(b":", 1)[0] if b":" in s_pref else b""
    is_lsp_header_start = (
        not line_ws
        and bool(h_left)
        and all(b in _RFC7230_TCHAR_BYTES for b in h_left)
    )

    if not is_lsp_header_start:
        first_chunk = bytes(line_ws) + prefix
        buf_parts = [first_chunk]
        total = len(first_chunk)
        while not buf_parts[-1].endswith(b"\n"):
            rem_budget = MAX_MCP_FRAME_BYTES + 2 - total
            if rem_budget <= 0:
                drained_ok = _drain_remainder_of_line(stream, already_read=total)
                return None, (-32600, "JSONL frame exceeds 10 MiB limit"), "jsonl", not drained_ok
            step_n = min(65536, rem_budget)
            more = stream.readline(step_n)
            if not more:
                return None, (-32700, "Truncated JSONL frame without newline"), "jsonl", True
            buf_parts.append(more)
            total += len(more)
        raw_line = b"".join(buf_parts)
        raw_body = raw_line[:-2] if raw_line.endswith(b"\r\n") else raw_line[:-1]
        if len(raw_body) > MAX_MCP_FRAME_BYTES:
            return None, (-32600, "JSONL frame exceeds 10 MiB limit"), "jsonl", False
        return raw_body.strip(b" \t\r\n"), None, "jsonl", False

    if len(prefix) > MAX_HEADER_LINE_BYTES or not prefix.endswith(b"\n"):
        _drain_remainder_of_line(stream, already_read=len(prefix))
        return None, (-32700, "MCP header line exceeds 4096 bytes or lacks newline"), "lsp", True

    header_lines = [prefix]
    for _ in range(MAX_HEADER_LINES - 1):
        hline = stream.readline(MAX_HEADER_LINE_BYTES + 1)
        if not hline:
            return None, (-32700, "Unexpected EOF inside MCP header block"), "lsp", True
        if len(hline) > MAX_HEADER_LINE_BYTES:
            return None, (-32700, "MCP header line exceeds 4096 bytes"), "lsp", True
        if hline in (b"\r\n", b"\n"):
            break
        header_lines.append(hline)
    else:
        return None, (-32700, "Too many MCP header lines"), "lsp", True

    content_length: Optional[int] = None
    for raw_h in header_lines:
        s_h = raw_h.rstrip(b"\r\n")
        if b":" not in s_h:
            return None, (-32700, "Malformed MCP header line"), "lsp", True
        h_name_b, h_val_b = s_h.split(b":", 1)
        if not h_name_b or not all(b in _RFC7230_TCHAR_BYTES for b in h_name_b):
            return None, (-32700, "Invalid MCP header field name"), "lsp", True
        h_name = h_name_b.lower()
        h_val = h_val_b.strip(b" \t")
        if h_name == b"content-length":
            if content_length is not None:
                return None, (-32700, "Duplicate Content-Length header"), "lsp", True
            if not h_val.isdigit():
                return None, (-32700, "Invalid Content-Length header value"), "lsp", True
            content_length = int(h_val)

    if content_length is None:
        return None, (-32700, "Missing Content-Length header"), "lsp", True
    if content_length > MAX_MCP_FRAME_BYTES:
        if content_length <= MAX_MCP_DRAIN_BYTES:
            if not _drain_exact(stream, content_length):
                return None, (-32700, "Truncated oversized Content-Length body"), "lsp", True
            return None, (-32600, "Content-Length exceeds 10 MiB limit"), "lsp", False
        return None, (-32600, "Content-Length exceeds drain limit"), "lsp", True

    body = _read_exact(stream, content_length)
    if len(body) != content_length:
        return None, (-32700, "Truncated Content-Length body"), "lsp", True
    return body, None, "lsp", False


def _write_frame(stream: BinaryIO, payload: Union[Mapping[str, Any], Sequence[Mapping[str, Any]]], mode: str) -> None:
    try:
        encoded = _bounded_encode_ascii_json(payload)
        if encoded is None:
            req_id = _safe_echo_id(payload.get("id")) if isinstance(payload, Mapping) else None
            fallback = _rpc_error(req_id, -32603, "Response exceeds 10 MiB transport frame cap")
            encoded = _bounded_encode_ascii_json(fallback) or b'{"jsonrpc":"2.0","id":null,"error":{"code":-32603,"message":"Response exceeds 10 MiB transport frame cap"}}'
    except Exception:
        encoded = b'{"jsonrpc":"2.0","id":null,"error":{"code":-32603,"message":"Internal response serialization error"}}'

    if mode == "lsp":
        header = f"Content-Length: {len(encoded)}\r\n\r\n".encode("ascii")
        stream.write(header + encoded)
    else:
        stream.write(encoded + b"\n")
    stream.flush()


def serve_stdio(
    stdin: Optional[BinaryIO] = None,
    stdout: Optional[BinaryIO] = None,
) -> int:
    in_b = stdin if stdin is not None else sys.stdin.buffer
    out_b = stdout if stdout is not None else sys.stdout.buffer
    session = MCPSessionState()
    while True:
        raw_bytes, frame_err, mode, fatal = _read_next_frame(in_b)
        if frame_err is not None:
            code, msg = frame_err
            _write_frame(out_b, _rpc_error(None, code, msg), mode)
            if fatal:
                return 1
            continue
        if raw_bytes is None:
            return 0
        try:
            decoded = raw_bytes.decode("utf-8", errors="strict")
            parsed = strict_json_loads(decoded)
        except Exception:
            _write_frame(out_b, _rpc_error(None, -32700, "Invalid UTF-8 or JSON payload"), mode)
            continue

        try:
            resp = handle_jsonrpc_message(parsed, session=session)
        except Exception:
            req_id = _safe_echo_id(parsed.get("id")) if isinstance(parsed, Mapping) else None
            resp = _rpc_error(req_id, -32603, "Internal server error")

        if resp is not None:
            _write_frame(out_b, resp, mode)


def main() -> int:
    return serve_stdio()


if __name__ == "__main__":
    raise SystemExit(main())
