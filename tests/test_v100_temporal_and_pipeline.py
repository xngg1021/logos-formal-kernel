# -*- coding: utf-8 -*-
"""Consolidated v1.0.0 regression suite for strict-governance temporal windows, focus selectors, and audited corpus labels."""
from __future__ import annotations

from dataclasses import replace
from datetime import date, timedelta
import hashlib
from itertools import product
import json
from pathlib import Path
from typing import Any

import pytest

from logos_engine import universal_pipeline as pipeline
from logos_engine.json_ast import canonical_formula_sha256, formula_from_dict
from logos_engine.l0_calculus import Atom, ProofClose
from logos_engine.universal_pipeline import load_trusted_corpus_index, verify_proposal_jsonl, verify_proposal_record

ROOT = Path(__file__).resolve().parents[1]
JAN, FEB = "2026-01-01", "2026-02-01"
DAY, LATER = "2026-02-01", "2026-02-02"
A, B = DAYS = ("2024-04-11", "2024-04-12")
VIOLATION = "COMPLIANCE_VIOLATION"
UNSUPPORTED = "no concurrent evidence"


def _atom(name: str) -> dict[str, Any]:
    return {"op": "atom", "predicate": name, "args": []}


def _neg(claim: dict[str, Any]) -> dict[str, Any]:
    return {"op": "not", "sub": claim}


def _proposal_base(left: list[dict[str, Any]], right: list[dict[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {"sample_id": "repair"}
    for side, claims in (("v1", left), ("v2", right)):
        obj.update({f"text_{side}": side, f"{side}_spans": [side], f"{side}_source_claims": claims})
        obj[f"{side}_claim_metadata"] = [
            {"claim_id": f"{side}-{i}", "speaker": side, "utterance_date": JAN, "validity_window": {"start": JAN, "end": JAN}}
            for i in range(len(claims))
        ]
    return obj


def _verify_base(obj: dict[str, Any], host: dict[str, Any] | None = None):
    return pipeline.verify_proposal_record(obj, strict_governance=True, expected_comparison=host)


@pytest.mark.parametrize(("index", "answer"), [(0, "COMPLIANCE_VIOLATION"), (1, "CONSISTENT")])
@pytest.mark.parametrize("side", ["v1", "v2"])
@pytest.mark.parametrize("host_key", ["focus_ptr", "focus_claim_id"])
def test_frozen_compliance_focus_and_protocol_mismatch(side: str, index: int, answer: str, host_key: str) -> None:
    norms = [{"op": "modal", "kind": "DEONTIC_OBLIGATORY", "body": _atom(p)} for p in "pq"]
    facts = [_neg(_atom("p")), _atom("q")]
    obj = _proposal_base(norms, facts) if side == "v1" else _proposal_base(facts, norms)
    selectors = [{"focus_ptr": f"{side}_source_claims[{i}]", "focus_claim_id": f"{side}-{i}"} for i in range(2)]
    host = {"kind": "compliance", host_key: selectors[index][host_key]}
    assert _verify_base(obj, host).final_verdict == answer
    obj["comparison"] = {"kind": "compliance", **selectors[index]}
    assert _verify_base(obj, host).final_verdict == answer
    extra_key = next(k for k in selectors[index] if k != host_key)
    obj["comparison"][extra_key] = selectors[1 - index][extra_key]
    assert _verify_base(obj, host).gate_status == "REJECTED_QUERY_PROTOCOL_MISMATCH"
    assert _verify_base(obj).final_verdict == "ABSTAIN_INVALID_PROPOSAL"
    obj["comparison"] = {"kind": "compliance", host_key: selectors[1 - index][host_key]}
    assert _verify_base(obj, host).gate_status == "REJECTED_QUERY_PROTOCOL_MISMATCH"


def test_duplicate_claim_ids_identity_pairs_and_entailed_trigger_proofs(monkeypatch: pytest.MonkeyPatch) -> None:
    for dup_side in ("v1", "v2"):
        norm = {"op": "modal", "kind": "DEONTIC_OBLIGATORY", "body": _atom("p")}
        obj = _proposal_base([norm, _atom("q")], [_neg(_atom("p"))])
        obj[f"{dup_side}_claim_metadata"][-1]["claim_id"] = "v1-0"
        assert _verify_base(obj, {"kind": "compliance", "focus_claim_id": "v1-0"}).final_verdict == "ABSTAIN_INVALID_PROPOSAL"

    for change in ({"status": "proven"}, {"v1_entity": "Gamma"}, {"v2_entity": "Alpha"}):
        obj_id = _proposal_base([_atom("p")], [_neg(_atom("p"))])
        pair = {"pair_id": "i", "v1_entity": "Alpha", "v2_entity": "Beta", "status": "unresolved"}
        host = {"kind": "joint_consistency", "required_identity_pairs": [pair]}
        assert _verify_base(obj_id, host).final_verdict == "ABSTAIN_MISSING_COREFERENCE"
        obj_id["comparison"] = {**host, "required_identity_pairs": [{**pair, **change}]}
        assert _verify_base(obj_id, host).gate_status == "REJECTED_QUERY_PROTOCOL_MISMATCH"
        pair["status"] = "proven"
        obj_id["comparison"] = host
        assert _verify_base(obj_id, host).final_verdict == "CONFLICT_LITERAL"

    obj_dup_pair = _proposal_base([_atom("p")], [_neg(_atom("p"))])
    pair_p = {"pair_id": "i", "status": "proven", "v1_entity": "Alpha", "v2_entity": "Beta"}
    assert _verify_base(obj_dup_pair, {"kind": "joint_consistency", "required_identity_pairs": [pair_p, {**pair_p, "v2_entity": "Gamma"}]}).final_verdict == "ABSTAIN_INVALID_PROPOSAL"

    for c_day, u_day, overlap in [(JAN, JAN, False), (JAN, FEB, False), (FEB, JAN, True)]:
        obj_t = _proposal_base([_atom("p"), _atom("q")], [_neg(_atom("p"))])
        for meta, day in zip(obj_t["v1_claim_metadata"] + obj_t["v2_claim_metadata"], [c_day, u_day, FEB]):
            meta["validity_window"] = {"start": day, "end": day}
        res_t = _verify_base(obj_t)
        assert res_t.verdict_without_bridge == "INCONSISTENT"
        if overlap:
            assert (res_t.stratified_verdict, res_t.attribution_status) == ("CROSS_TEXT_LITERAL_CONFLICT", "RESOLVED")
        else:
            assert res_t.gate_status == "REJECTED_TEMPORAL_FLATTENING" and res_t.attribution_status != "RESOLVED"

    native_ent = pipeline.check_entailment
    for fault in (None, "missing", "bad_close", "other_query", "wrong_options", "no_premise_model"):
        norm_c = {"op": "cond_obl", "condition": _atom("p"), "consequent": _atom("q")}
        obj_c = _proposal_base([norm_c], [_atom("p")])

        def _gen(ctx, trigger, _f=fault, **options):
            rec = native_ent(ctx, trigger, **options)
            pf = rec.proof_certificate
            assert pf is not None
            if _f == "no_premise_model":
                return replace(rec, premise_sat_witness=None)
            if _f == "other_query":
                pf = native_ent([Atom("other")], Atom("other")).proof_certificate
            elif _f == "missing":
                pf = None
            elif _f == "bad_close":
                pf = replace(pf, root_step=ProofClose(0, 9999))
            elif _f == "wrong_options":
                pf = replace(pf, epistemic_system="S5")
            return replace(rec, proof_certificate=pf)

        monkeypatch.setattr(pipeline, "check_entailment", _gen)
        res_c = _verify_base(obj_c, {"kind": "compliance", "focus_ptr": "v1_source_claims[0]"})
        lane = res_c.solver_receipts["compliance_without_bridge_trigger"]
        if fault is None:
            assert lane["witness_kind"] == "INDEPENDENTLY_VERIFIED_TABLEAU_CLOSURE"
        else:
            assert lane["witness_kind"] not in {"INDEPENDENTLY_VERIFIED_TABLEAU_CLOSURE", "RECOMPUTABLE_UNSAT_INPUT"}
    monkeypatch.setattr(pipeline, "check_entailment", native_ent)


P_D, Q_D = _atom("P"), _atom("Q")
NO_D = _neg(P_D)
MUST_D = {"op": "modal", "kind": "O", "body": P_D}
DUTY_D = {"kind": "compliance", "focus_ptr": "v1_source_claims[0]"}


def _dated_record(left, right, kind=DUTY_D) -> dict[str, Any]:
    doc: dict[str, Any] = dict(sample_id="local", comparison=kind)
    for side, rows in [("v1", left), ("v2", right)]:
        doc["text_" + side] = "source"
        doc[side + "_spans"] = ["source"]
        doc[side + "_source_claims"] = [f for f, _ in rows]
        doc[side + "_claim_metadata"] = [
            dict(speaker="s", utterance_date=day, claim_id=side + str(i), validity_window=dict(start=day, end=day))
            for i, (_, day) in enumerate(rows)
        ]
    return doc


def test_temporal_routing_windows_horizon_and_bom(tmp_path: Path) -> None:
    rule = dict(op="implies", antecedent=Q_D, consequent=NO_D)
    for extra in ([], [NO_D], [Q_D, rule]):
        doc = _dated_record([(f, DAY) for f in [MUST_D, *extra]], [(NO_D, DAY)])
        r = verify_proposal_record(doc, strict_governance=True)
        assert r.final_verdict == "COMPLIANCE_VIOLATION" and r.solver_receipts["compliance_without_bridge"]["evaluated"]

    norm = dict(op="cond_obl", condition=Q_D, consequent=P_D)
    r_nt = verify_proposal_record(_dated_record([(norm, DAY)], [(NO_D, DAY)]), strict_governance=True)
    assert r_nt.solver_receipts["compliance_without_bridge"]["witness_kind"] == "NOT_EVALUATED" and r_nt.final_verdict == "UNDETERMINED"

    assert verify_proposal_record(_dated_record([(MUST_D, DAY), (NO_D, DAY)], [(Q_D, DAY)]), strict_governance=True).final_verdict == "UNDETERMINED"

    for kind in ("unilateral", "bridge", "trigger", "literal", "says"):
        first = {"says": dict(op="says", speaker="a", body=P_D), "trigger": dict(op="cond_obl", condition=Q_D, consequent=P_D)}.get(kind, MUST_D)
        doc_k = _dated_record([(first, DAY)], [(NO_D, LATER)])
        if kind == "trigger":
            doc_k = _dated_record([(first, DAY)], [(NO_D, DAY), (Q_D, LATER)])
        elif kind == "unilateral":
            doc_k = _dated_record([(P_D, DAY), (NO_D, LATER)], [], dict(kind="joint_consistency"))
        elif kind == "bridge":
            doc_k = _dated_record([(Q_D, DAY)], [(NO_D, LATER)], dict(kind="joint_consistency"))
            doc_k.update(candidate_bridges=[dict(op="implies", antecedent=Q_D, consequent=P_D)], bridge_provenance="sourced_rule")
        c_path = tmp_path / f"case_{kind}.jsonl"
        c_path.write_text(json.dumps(doc_k) + "\n", encoding="utf-8")
        data = verify_proposal_jsonl(c_path, strict_governance=True)
        assert data["results"][0]["gate_status"] == "REJECTED_TEMPORAL_FLATTENING" and data["proven_formal_conflicts"] == 0

    res_conc = verify_proposal_record(_dated_record([(MUST_D, DAY), (P_D, LATER)], [(NO_D, DAY)]), strict_governance=True)
    assert res_conc.final_verdict == "COMPLIANCE_VIOLATION" and DAY in res_conc.diagnostic_detail

    assert verify_proposal_record(_dated_record([(P_D, DAY), (Q_D, LATER)], [], dict(kind="joint_consistency")), strict_governance=True).final_verdict == "CONSISTENT"

    for active in (True, False):
        doc_b = _dated_record([(Q_D, DAY)], [(NO_D, DAY)], dict(kind="joint_consistency"))
        rule_b = dict(op="implies", antecedent=Q_D, consequent=P_D)
        spec_b = dict(bridge_ptr="candidate_bridges[0]", basis_kind="host_axiom", rule_ref="r", formula_sha256=canonical_formula_sha256(formula_from_dict(rule_b)))
        doc_b.update(bridge_specs=[spec_b], candidate_bridges=[rule_b])
        reg_b = {"r": dict(formula=rule_b, basis_kind="host_axiom", validity_window=dict(start=DAY if active else LATER))}
        r_b = verify_proposal_record(doc_b, strict_governance=True, trusted_rules=reg_b)
        assert (r_b.final_verdict == "CONFLICT_ONLY_WITH_BRIDGE") if active else (r_b.gate_status == "REJECTED_TEMPORAL_FLATTENING")

    assert verify_proposal_record(_dated_record([(MUST_D, "2026-02-31")], [(NO_D, "2026-02-31")]), strict_governance=True).final_verdict == "ABSTAIN_INVALID_PROPOSAL"
    assert verify_proposal_record(_dated_record([(MUST_D, DAY), (Q_D, LATER)], [(P_D, DAY)]), strict_governance=True).final_verdict == "CONSISTENT"

    r_unidx = verify_proposal_record(_dated_record([(MUST_D, DAY)], [(NO_D, LATER)]), strict_governance=True)
    assert r_unidx.solver_receipts["compliance_without_bridge"]["temporal_scope"] == "UNINDEXED_ONLY"

    r_mday = verify_proposal_record(_dated_record([(Q_D, LATER), (MUST_D, DAY)], [(NO_D, DAY), (P_D, LATER)], dict(kind="compliance", focus_claim_id="v11")), strict_governance=True)
    assert r_mday.solver_receipts["compliance_without_bridge"]["temporal_scope"] == {"as_of": DAY, "source_indices": {"v1": [1], "v2": [0]}}

    rows65 = [(Q_D, (date(2026, 1, 1) + timedelta(days=i)).isoformat()) for i in range(65)]
    r65 = verify_proposal_record(_dated_record([(MUST_D, DAY)], rows65), strict_governance=True)
    assert r65.final_verdict == "UNDETERMINED" and not r65.solver_receipts

    manifest = tmp_path / "index.json"
    batch = tmp_path / "claims.jsonl"
    doc_bom = _dated_record([(MUST_D, DAY)], [(NO_D, DAY)])
    for enc in ("utf-8", "utf-8-sig"):
        manifest.write_text(json.dumps({"documents": []}), encoding=enc)
        batch.write_text(json.dumps(doc_bom) + "\n", encoding=enc)
        assert load_trusted_corpus_index(manifest, tmp_path) == {}
        assert verify_proposal_jsonl(batch, strict_governance=True)["results"][0]["final_verdict"] == "COMPLIANCE_VIOLATION"


def _lit(name: str, positive: bool = True) -> dict[str, Any]:
    a = {"op": "atom", "predicate": name, "args": []}
    return a if positive else {"op": "not", "sub": a}


def _duty(positive: bool = True) -> dict[str, Any]:
    return {"op": "modal", "kind": "DEONTIC_OBLIGATORY", "body": _lit("p", positive)}


def _two_day_prop(left, right) -> dict[str, Any]:
    rec: dict[str, Any] = {"sample_id": "two-days"}
    for side, rows in (("v1", left), ("v2", right)):
        rec[f"text_{side}"] = side
        rec[f"{side}_spans"] = [side]
        rec[f"{side}_source_claims"] = [f for f, _ in rows]
        meta = []
        for i, (_, window) in enumerate(rows):
            lo, hi = (window, window) if isinstance(window, str) else window
            meta.append({"claim_id": f"{side}-{i}", "speaker": side, "utterance_date": A, "validity_window": {"start": lo, "end": hi}})
        rec[f"{side}_claim_metadata"] = meta
    return rec


def _focus(side: str = "v1", index: int = 0, key: str = "focus_ptr") -> dict[str, str]:
    ref = f"{side}_source_claims[{index}]" if key == "focus_ptr" else f"{side}-{index}"
    return {"kind": "compliance", key: ref}


def _check_oracle(record: dict[str, Any], query: dict[str, Any], expected: str) -> None:
    r = verify_proposal_record(record, expected_comparison=query, strict_governance=True)
    if expected == UNSUPPORTED:
        assert VIOLATION not in r.final_verdict and VIOLATION not in r.stratified_verdict
        assert r.final_verdict not in {"CONSISTENT", "CONFLICT_LITERAL", "SINGLE_SIDE_SELF_CONTRADICTION"}
    else:
        assert r.final_verdict == expected


def _oracle(norm_day: str, required: bool, facts: list[tuple[str, bool]]) -> str:
    models = [dict(zip(DAYS, values)) for values in product((False, True), repeat=2)]
    possible = {m[norm_day] for m in models if all(m[day] == val for day, val in facts)}
    if len(possible) == 2:
        return UNSUPPORTED
    return "CONSISTENT" if required in possible else VIOLATION


@pytest.mark.parametrize("side", ["v1", "v2"])
@pytest.mark.parametrize("key", ["focus_ptr", "focus_claim_id"])
@pytest.mark.parametrize(("required", "observed"), list(product((False, True), repeat=2)))
@pytest.mark.parametrize(("norm_day", "fact_day"), list(product(DAYS, repeat=2)))
@pytest.mark.parametrize("shape", ["single", "equal-norm", "equal-fact"])
def test_two_date_boolean_oracle(side: str, key: str, required: bool, observed: bool, norm_day: str, fact_day: str, shape: str) -> None:
    norms = [(_duty(required), norm_day)]
    facts = [(_lit("p", observed), fact_day)]
    if shape == "equal-norm":
        norms.insert(0, (_duty(required), B if norm_day == A else A))
    if shape == "equal-fact":
        facts.append((_lit("p", observed), fact_day))
    record = _two_day_prop(norms, facts) if side == "v1" else _two_day_prop(facts, norms)
    _check_oracle(record, _focus(side, len(norms) - 1, key), _oracle(norm_day, required, [(day, observed) for _, day in facts]))


def test_two_date_focus_switch_inclusive_windows_and_audited_corpus_labels() -> None:
    for split in (False, True):
        for key in ("focus_ptr", "focus_claim_id"):
            first, second = (_duty(), A), (_duty(), B)
            left, right = ([first], [second]) if split else ([first, second], [])
            (right if split else left).append((_lit("s"), A))
            (left if split else right).append((_lit("p", False), B))
            rec = _two_day_prop(left, right)
            tgt_b = ("v2", 0) if split else ("v1", 1)
            for s_side, idx, ans in [(*tgt_b, VIOLATION), ("v1", 0, UNSUPPORTED), (*tgt_b, VIOLATION)]:
                _check_oracle(rec, _focus(s_side, idx, key), ans)

    for nw, fw, exp in [((A, B), (B, B), VIOLATION), ((None, A), (A, None), VIOLATION), ((None, A), (B, None), UNSUPPORTED), ((B, None), (None, A), UNSUPPORTED)]:
        _check_oracle(_two_day_prop([(_duty(), nw)], [(_lit("p", False), fw), (_lit("s"), B)]), _focus(), exp)

    for trig_day in DAYS:
        norm_cd = {"op": "cond_obl", "condition": _lit("q"), "consequent": _lit("p")}
        _check_oracle(_two_day_prop([(norm_cd, A)], [(_lit("q"), trig_day), (_lit("p", False), A)]), _focus(), VIOLATION if trig_day == A else UNSUPPORTED)

    for split in (False, True):
        for overlap in (False, True):
            for rev in (False, True):
                copies = [(_lit("p"), A if overlap else B), (_lit("p"), B)]
                if rev:
                    copies.reverse()
                rule_c = {"op": "implies", "antecedent": _lit("q"), "consequent": _lit("p", False)}
                sup = [(_lit("q"), A), (rule_c, A)]
                rec_c = _two_day_prop(copies, sup) if split else _two_day_prop(copies + sup, [(_lit("s"), A)])
                lbl = "CONFLICT_LITERAL" if split else "SINGLE_SIDE_SELF_CONTRADICTION"
                _check_oracle(rec_c, {"kind": "joint_consistency"}, lbl if overlap else UNSUPPORTED)

    # Synthetic anchored audit fixture end-to-end integrity in clean-room public layout
    demo_dir = ROOT / "examples" / "anchored_audit"
    demo_rep = verify_proposal_jsonl(
        demo_dir / "proposals.jsonl",
        corpus_manifest=demo_dir / "corpus_manifest.json",
        trusted_rules=json.loads((demo_dir / "trusted_rules.json").read_text(encoding="utf-8")),
        audit_profile="anchored-v1",
    )
    assert [r["gate_status"] for r in demo_rep["results"]] == ["VERIFIED_CLEAN", "VERIFIED_CLEAN"]
    assert [r["final_verdict"] for r in demo_rep["results"]] == ["CONFLICT_LITERAL", "CONFLICT_ONLY_WITH_BRIDGE"]
