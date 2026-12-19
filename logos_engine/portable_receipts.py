# -*- coding: utf-8 -*-
"""Portable, cross-process zero-solver verification receipts (`logos-receipt/pilot-1`).

Separates three layers inside a single lower-triangular kernel module:
1. Pure evidence codecs & replay verifier (`proof_to_dict`, `proof_from_dict`,
   `verify_finite_receipt`): zero file/stream I/O and zero solver search.
2. Canonical 1 MiB UTF-8 wire envelope (`issue`, `verify`, `loads`, `dumps`,
   `receipt_to_dict`, `receipt_from_dict`): receiver supplies its own expected
   query and semantic options (`domain_mode`, `epistemic_system`, `allow_infinite_model`).
3. Claim-bound commitment-ledger priority adapter (`audit_commitments_strict`)
   and binary pipe CLI (`python -BS -m logos_engine.portable_receipts` / `logos receipt`).
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import fields, replace
import hashlib
import json
import sys
from typing import Any, Optional

from . import json_ast as ast
from . import l0_calculus as l0
from .json_ast import (
    ASTValidationError,
    MAX_AST_IDENT_CHARS,
    formula_from_dict,
    formula_to_dict,
    term_from_dict,
    term_to_dict,
)
from .l0_calculus import (
    Const,
    Countermodel,
    EvaluationReceipt,
    Formula,
    ParseStatus,
    QueryVerdict,
    TableauClosureProof,
    eval_in_model,
    verify_countermodel_well_formed,
)
from .l3_ledger import LedgerAuditReport, LedgerClaim, audit_commitments
from .proofcheck import _replay_receipt_proof

PROTOCOL = "logos-receipt/pilot-1"
PORTABLE_RECEIPT_PROTOCOL = PROTOCOL
MAX_RECEIPT_BYTES = 1 << 20

__all__ = [
    "PROTOCOL",
    "PORTABLE_RECEIPT_PROTOCOL",
    "MAX_RECEIPT_BYTES",
    "proof_to_dict",
    "proof_from_dict",
    "verify_finite_receipt",
    "receipt_to_dict",
    "receipt_from_dict",
    "loads",
    "dumps",
    "issue",
    "verify",
    "issue_portable_receipt",
    "verify_portable_receipt",
    "loads_portable_receipt",
    "dumps_portable_receipt",
    "audit_commitments_strict",
    "main",
]

_PROOF_TYPES = {
    "tree": l0.TableauClosureProof,
    "node": l0.ProofSignedFormula,
    "close": l0.ProofClose,
    "alpha": l0.ProofAlpha,
    "beta": l0.ProofBeta,
    "gamma": l0.ProofGamma,
    "delta": l0.ProofDelta,
}


class _Rejection(ValueError):
    def __init__(self, code: str, message: Optional[str] = None) -> None:
        self.code = code
        super().__init__(message or code)


def _check(condition: object, why: str) -> None:
    if not condition:
        raise ASTValidationError(why)


def _proof_codec(
    obj: Any,
    *,
    decode: bool,
    kind: str = "tree",
    depth: int = 0,
    budget: Optional[list[int]] = None,
) -> Any:
    """Symmetric, closed grammar for the five narrow-fragment tableau rules."""
    budget = [2048] if budget is None else budget
    budget[0] -= 1
    _check(depth <= 96 and budget[0] >= 0, "Proof exceeds structural budget")
    if decode:
        _check(type(obj) is dict, "Expected proof object")
        tag = obj.get("tag")
    else:
        tag = next((t for t, cls in _PROOF_TYPES.items() if type(obj) is cls), None)
    if not isinstance(tag, str) or tag not in _PROOF_TYPES:
        raise ASTValidationError("Unknown proof constructor")
    _check((tag if tag in ("tree", "node") else "step") == kind, "Wrong proof position")
    cls = _PROOF_TYPES[tag]
    names = [f.name for f in fields(cls)]
    if decode:
        _check(set(obj) == {"tag", *names}, "Unexpected or missing proof fields")

    def nested(value: Any, position: str) -> Any:
        return _proof_codec(value, decode=decode, kind=position, depth=depth + 1, budget=budget)

    def convert(name: str, x: Any) -> Any:
        if name == "formula":
            return formula_from_dict(x, allow_solver_witness=True) if decode else formula_to_dict(x)
        if name in ("term", "fresh_const"):
            term = term_from_dict(x, {}, allow_solver_witness=True) if decode else x
            _check(type(term) is Const, "Proof term must be constant")
            return term if decode else term_to_dict(term)
        if name in ("root_nodes", "derived_nodes"):
            _check(type(x) is (list if decode else tuple), "Expected proof node sequence")
            values = [nested(v, "node") for v in x]
            return tuple(values) if decode else values
        if name in ("derived_node", "left_node", "right_node"):
            return nested(x, "node")
        if name in ("child", "left_child", "right_child", "root_step"):
            return nested(x, "step")
        if name == "sign":
            _check(type(x) is bool, "Expected signed formula polarity")
        elif name in ("node_id", "principal_id", "positive_id", "negative_id"):
            _check(type(x) is int and 0 <= x < 2**31, "Invalid proof reference")
        else:
            _check(type(x) is str and 0 < len(x) <= MAX_AST_IDENT_CHARS, "Invalid proof label")
        return x

    data = {k: convert(k, obj[k] if decode else getattr(obj, k)) for k in names}
    return cls(**data) if decode else {"tag": tag, **data}


def proof_to_dict(proof: TableauClosureProof) -> dict[str, Any]:
    return _proof_codec(proof, decode=False)


def proof_from_dict(data: dict[str, Any]) -> TableauClosureProof:
    """Rebuild the typed tableau closure tree without marking it verified."""
    return _proof_codec(data, decode=True)


def verify_finite_receipt(
    premises: Sequence[Formula],
    conclusion: Formula,
    receipt: EvaluationReceipt,
    positive_model: Optional[Countermodel] = None,
    *,
    domain_mode: str = "constant",
    epistemic_system: str = "T",
) -> bool:
    """Verify a finite proof or dual-model receipt without calling any solver."""
    r = receipt
    if (
        not isinstance(r, EvaluationReceipt)
        or r.parse_status is not ParseStatus.RESOLVED
        or r.infinite_model is not None
    ):
        return False
    if domain_mode not in ("constant", "variable") or epistemic_system not in ("T", "S4", "S5"):
        return False
    pre = tuple(premises)
    if conclusion is None or not isinstance(r.verdict, QueryVerdict):
        return False

    def witnesses(model: Optional[Countermodel], truth: bool) -> bool:
        if model is None or not verify_countermodel_well_formed(
            model, epistemic_system, [*pre, conclusion], expected_domain_mode=domain_mode
        )[0]:
            return False
        budget = [l0.MAX_MODEL_EVAL_STEPS]

        def holds(f: Formula) -> bool:
            return eval_in_model(model, model.root_world, f, strict_vocabulary=True, _step_budget=budget)

        return all(holds(f) for f in pre) and holds(conclusion) is truth

    try:
        if r.verdict is QueryVerdict.NOT_ENTAILED:
            return (
                r.closed_all_branches is False
                and r.proof_certificate is None
                and r.premise_sat_witness is None
                and witnesses(r.countermodel, False)
                and witnesses(positive_model, True)
            )
        if positive_model is not None or r.closed_all_branches is not True:
            return False
        if r.verdict is QueryVerdict.INCONSISTENT:
            if r.premise_sat_witness is not None or r.countermodel is not None:
                return False
        elif r.verdict in (QueryVerdict.ENTAILED, QueryVerdict.REFUTED):
            pw = r.premise_sat_witness
            if pw is None or (
                not pre
                and not verify_countermodel_well_formed(
                    pw, epistemic_system, pre, expected_domain_mode=domain_mode
                )[0]
            ):
                return False
            if r.countermodel is not None and (
                r.verdict is not QueryVerdict.REFUTED or not witnesses(r.countermodel, False)
            ):
                return False
        else:
            return False
        return _replay_receipt_proof(
            premises=pre,
            conclusion=conclusion,
            receipt=r,
            domain_mode=domain_mode,
            epistemic_system=epistemic_system,
        )[0]
    except (ValueError, TypeError, RecursionError):
        return False


def dumps(value: Any) -> bytes:
    try:
        raw = json.dumps(
            value,
            ensure_ascii=False,
            sort_keys=True,
            allow_nan=False,
            separators=(",", ":"),
        ).encode("utf-8")
    except (TypeError, ValueError, RecursionError) as exc:
        raise ValueError("Invalid JSON value") from exc
    if len(raw) > MAX_RECEIPT_BYTES:
        raise ValueError("Document exceeds 1 MiB")
    return raw


def loads(raw: bytes) -> Any:
    if not isinstance(raw, bytes) or len(raw) > MAX_RECEIPT_BYTES:
        raise ValueError("Expected at most 1 MiB of UTF-8 data")
    return ast.strict_json_loads(raw.decode("utf-8-sig"))


def _question(query: Any) -> tuple[list[Formula], Formula, dict[str, Any], dict[str, Any]]:
    defaults: dict[str, Any] = dict(domain_mode="constant", epistemic_system="T", allow_infinite_model=False)
    if (
        type(query) is not dict
        or query.keys() - defaults.keys() != {"premises", "conclusion"}
        or type(query["premises"]) is not list
        or type(query["conclusion"]) is not dict
    ):
        raise ValueError("Expected a separate entailment query")
    opts = {k: query.get(k, v) for k, v in defaults.items()}
    if (
        opts["domain_mode"] not in ("constant", "variable")
        or opts["epistemic_system"] not in ("T", "S4", "S5")
        or type(opts["allow_infinite_model"]) is not bool
    ):
        raise ValueError("Invalid semantic settings")
    budget = [0]
    pre = ast.parse_formula_list(query["premises"], "premises", budget)
    goal = ast.formula_from_dict(query["conclusion"], node_budget=budget)
    ast.validate_signature_consistency([*pre, goal])
    return (
        pre,
        goal,
        opts,
        dict(premises=list(map(ast.formula_to_dict, pre)), conclusion=ast.formula_to_dict(goal), **opts),
    )


def _model_dict(model: Optional[Countermodel]) -> Optional[dict[str, Any]]:
    return None if model is None else ast.countermodel_to_dict(model)


def _model(obj: Any) -> Optional[Countermodel]:
    if obj is not None and (
        type(obj) is not dict or type(obj.get("worlds")) is not list or len(obj["worlds"]) > 32
    ):
        raise ValueError("Invalid or oversized model")
    return None if obj is None else ast.countermodel_from_dict(obj)


def receipt_to_dict(r: EvaluationReceipt) -> dict[str, Any]:
    if r.infinite_model is not None:
        raise _Rejection("portable-evidence-unavailable", "Invalid or unavailable portable evidence")
    return dict(
        parse_status=r.parse_status.value,
        verdict=r.verdict.value,
        notes=list(r.notes),
        closed_all_branches=r.closed_all_branches,
        countermodel=_model_dict(r.countermodel),
        proof_certificate=None if r.proof_certificate is None else proof_to_dict(r.proof_certificate),
        premise_sat_witness=_model_dict(r.premise_sat_witness),
    )


def receipt_from_dict(data: dict[str, Any]) -> EvaluationReceipt:
    """Canonical structural decoding; call verify() to authenticate an untrusted packet."""
    raw = dumps(data)
    try:
        if (
            type(data["closed_all_branches"]) is not bool
            or type(data["notes"]) is not list
            or not all(type(n) is str for n in data["notes"])
        ):
            raise ValueError("Invalid receipt fields")
        cert = data["proof_certificate"]
        r = l0.EvaluationReceipt(
            l0.ParseStatus(data["parse_status"]),
            l0.QueryVerdict(data["verdict"]),
            data["closed_all_branches"],
            _model(data["countermodel"]),
            tuple(data["notes"]),
            proof_certificate=None if cert is None else proof_from_dict(cert),
            premise_sat_witness=_model(data["premise_sat_witness"]),
        )
        if dumps(receipt_to_dict(r)) != raw:
            raise ValueError("Noncanonical evidence")
        return r
    except (TypeError, KeyError, IndexError, AttributeError, RecursionError) as exc:
        raise ValueError("Malformed evidence") from exc


def _seal(question: dict[str, Any], evidence: dict[str, Any], model: Optional[dict[str, Any]]) -> dict[str, Any]:
    body = dict(protocol=PROTOCOL, query=question, evidence=evidence, positive_model=model)
    return {**body, "sha256": hashlib.sha256(dumps(body)).hexdigest()}


def issue(query: dict[str, Any]) -> dict[str, Any]:
    pre, goal, options, question = _question(query)
    result = l0.check_entailment(pre, goal, **options)
    positive = None
    if result.verdict is l0.QueryVerdict.NOT_ENTAILED:
        positive = l0.check_consistency([*pre, goal], **options).countermodel
    packet = _seal(question, receipt_to_dict(result), _model_dict(positive))
    verify(question, packet)
    return packet


def verify(expected: dict[str, Any], packet: dict[str, Any]) -> dict[str, Any]:
    """Authenticate an untrusted receipt packet against the receiver's expected query without solver search."""
    pre, goal, options, question = _question(expected)
    raw = dumps(packet)
    try:
        body = _seal(question, packet["evidence"], packet["positive_model"])
        if dumps(body) != raw:
            if dumps(_seal(_question(packet["query"])[3], body["evidence"], body["positive_model"])) == raw:
                raise _Rejection("wrong-query", "Wrong question, protocol or checksum")
            raise ValueError("Invalid envelope or checksum")
        evidence = receipt_from_dict(body["evidence"])
        positive = _model(body["positive_model"])
        if dumps(_model_dict(positive)) != dumps(body["positive_model"]):
            raise ValueError("Noncanonical positive model")
    except (TypeError, KeyError, IndexError, AttributeError, RecursionError) as exc:
        raise ValueError("Malformed portable envelope") from exc
    if not verify_finite_receipt(
        pre,
        goal,
        evidence,
        positive,
        domain_mode=options["domain_mode"],
        epistemic_system=options["epistemic_system"],
    ):
        raise _Rejection("portable-evidence-unavailable", "Invalid or unavailable portable evidence")
    return dict(verified=True, verdict=evidence.verdict.value, sha256=body["sha256"])


def audit_commitments_strict(
    claims: Sequence[LedgerClaim],
    *,
    trusted_registry: Mapping[str, object] | None = None,
    defeat_policy: str = "symmetric_conflict",
) -> LedgerAuditReport:
    """Grant receipt priority only when the host-supplied registry explicitly binds status='verified' to claim_id."""
    registry = trusted_registry if isinstance(trusted_registry, Mapping) else {}
    accepted: dict[str, dict[str, str]] = {}
    sanitized: list[LedgerClaim] = []
    for claim in claims:
        rid = claim.verified_receipt_id
        entry = registry.get(rid) if type(rid) is str and rid.strip() else None
        if isinstance(entry, Mapping):
            status = entry.get("status")
            owner = entry.get("claim_id")
            if (
                type(status) is str
                and status == "verified"
                and type(owner) is str
                and owner.strip()
                and type(claim.claim_id) is str
                and owner == claim.claim_id
            ):
                accepted[rid] = {"status": "verified"}
                sanitized.append(claim)
                continue
        sanitized.append(replace(claim, verified_receipt_id=None))

    return audit_commitments(
        sanitized,
        defeat_policy=defeat_policy,
        trusted_receipt_registry=accepted,
    )


issue_portable_receipt = issue
verify_portable_receipt = verify
loads_portable_receipt = loads
dumps_portable_receipt = dumps


def _read(source: Any) -> Any:
    if source == "-":
        return loads(sys.stdin.buffer.read(MAX_RECEIPT_BYTES + 1))
    with open(source, "rb") as f:
        return loads(f.read(MAX_RECEIPT_BYTES + 1))


def main(args: Optional[Sequence[Any]] = None) -> int:
    argv = list(sys.argv[1:] if args is None else args)
    try:
        if len(argv) == 2 and argv[0] == "issue":
            answer = issue(_read(argv[1]))
        elif len(argv) == 3 and argv[0] == "verify" and [str(x) for x in argv[1:]] != ["-", "-"]:
            answer = verify(_read(argv[1]), _read(argv[2]))
        else:
            raise _Rejection(
                "input-format",
                "usage: logos receipt issue QUERY | verify QUERY PACKET (at most one path may be -)",
            )
        sys.stdout.buffer.write(dumps(answer))
        sys.stdout.buffer.flush()
        return 0
    except (ValueError, TypeError, OSError, RecursionError, l0.EvalBudgetExceededError) as exc:
        fallback = "replay-budget" if isinstance(exc, l0.EvalBudgetExceededError) else "input-format"
        print(exc.code if isinstance(exc, _Rejection) else fallback, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
