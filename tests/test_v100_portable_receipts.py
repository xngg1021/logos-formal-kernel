# -*- coding: utf-8 -*-
"""Consolidated v1.0.0 regression suite for portable cross-process zero-solver receipts (`portable_receipts.py`)."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from logos_engine import (
    And,
    Atom,
    Const,
    Exists,
    ForAll,
    Implies,
    Knows,
    LedgerClaim,
    ModalKind,
    ModalOp,
    Not,
    Says,
    Var,
    audit_commitments,
    audit_commitments_strict,
    check_consistency,
    check_entailment,
    json_ast as codec,
    l0_calculus as l0,
    portable_receipts as host,
    proofcheck,
    verify_evaluation_receipt_proof,
)
from logos_engine.mcp_server import TOOLS_CATALOG, dispatch_tool_call

ROOT = Path(__file__).resolve().parents[1]
P, Q = Atom("paid"), Atom("shipped")
PRE = [P, Implies(P, Q)]
PRIORITY = "verified_receipt_priority"


def _subproc_env(**extra: str) -> dict[str, str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env.update(extra)
    return env


def question(pre, goal) -> dict:
    return dict(premises=[codec.formula_to_dict(a) for a in pre], conclusion=codec.formula_to_dict(goal))


def reseal(doc: dict) -> dict:
    body = {k: v for k, v in doc.items() if k != "sha256"}
    raw = json.dumps(body, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    doc["sha256"] = hashlib.sha256(raw).hexdigest()
    return doc


def test_proof_codec_roundtrip_and_goal_binding() -> None:
    r = check_entailment(PRE, Q)
    assert r.proof_certificate is not None
    tree = host.proof_to_dict(r.proof_certificate)
    assert host.proof_from_dict(tree) == r.proof_certificate
    wire = host.receipt_to_dict(r)
    rebuilt = host.receipt_from_dict(codec.strict_json_loads(json.dumps(wire)))
    assert rebuilt == r
    assert host.receipt_to_dict(rebuilt) == wire
    for problem, goal, ok in [(PRE, Q, True), (PRE[:1], Q, False), (PRE, Not(Q), False)]:
        assert verify_evaluation_receipt_proof(premises=problem, conclusion=goal, receipt=rebuilt)[0] is ok


def test_verify_evidence_needs_both_models_and_coherence() -> None:
    r = check_entailment([P], Q)
    yes = check_consistency([P, Q]).countermodel
    check = host.verify_finite_receipt
    assert check([P], Q, r, yes)
    assert not check([P], Q, r, None)
    assert not check([P], Q, r, r.countermodel)
    assert not check([P], Not(Q), r, yes)
    assert not check([P, Not(Q)], Q, r, yes)

    proof = check_entailment(PRE, Q)
    assert check(PRE, Q, proof)
    assert not check(PRE, Q, replace(proof, closed_all_branches=False))
    assert not check(PRE, Q, replace(proof, proof_certificate=None))
    assert not check(PRE, Q, replace(proof, premise_sat_witness=None))
    assert not check(PRE, Q, replace(proof, countermodel=proof.premise_sat_witness))
    assert not check(PRE, Q, check_consistency(PRE))
    assert not check(PRE, Q, proof, proof.premise_sat_witness)
    assert not check(PRE, Q, proof, epistemic_system="S4")


@pytest.mark.parametrize(
    ("pre", "goal", "v"),
    [
        (PRE, Q, "ENTAILED"),
        ([P], Not(P), "REFUTED"),
        ([P], Q, "NOT_ENTAILED"),
        ([P, Not(P)], Q, "INCONSISTENT"),
        ([], Implies(P, P), "ENTAILED"),
    ],
)
def test_envelope_no_solver_and_option_binding(monkeypatch: pytest.MonkeyPatch, pre, goal, v: str) -> None:
    q = question(pre, goal)
    ordinary = dispatch_tool_call("logos_check_entailment", q)
    assert "receipt" not in ordinary
    doc = host.loads(host.dumps(host.issue(q)))
    assert doc["evidence"]["verdict"] == ordinary["verdict"]

    def forbidden(*a, **kw):
        raise AssertionError("receiver invoked solver search")

    for name in ("check_entailment", "check_consistency", "_solve_signed_tableau", "_build_narrow_fol_closure_proof"):
        monkeypatch.setattr(l0, name, forbidden)
    result = host.verify(q, doc)
    assert result["verified"] is True and result["verdict"] == v
    for changed in [
        dict(q, epistemic_system="S5"),
        dict(q, domain_mode="variable"),
        dict(q, allow_infinite_model=True),
        question(pre, Not(goal)),
    ]:
        with pytest.raises(ValueError):
            host.verify(changed, doc)


def test_non_certificate_epistemic_entailment_does_not_fabricate_portable_proof() -> None:
    q = question([Knows("a", P)], P)
    assert check_entailment([Knows("a", P)], P).verdict.value == "ENTAILED"
    with pytest.raises(ValueError, match="portable"):
        host.issue(q)


@pytest.mark.parametrize(
    "field",
    [
        "digest", "version", "unknown", "wrong_verdict", "open_flag", "claim_verified",
        "missing_witness", "false_witness", "wrong_proof_hash", "branch_removed", "bad_rule",
        "duplicate_root_id", "id_is_bool", "sign_is_number", "no_rhs", "false_status",
        "witness_world", "reversed_premises", "replaced_question", "notes_type",
    ],
)
def test_reject_bad_evidence_even_if_checksum_is_recomputed(field: str) -> None:
    query = question(PRE, Q)
    doc = host.issue(query)
    ev = doc["evidence"]
    proof = ev["proof_certificate"]
    root = proof["root_step"]
    witness = ev["premise_sat_witness"]
    if field == "version":
        doc["protocol"] = "other"
    if field == "unknown":
        doc["approved"] = True
    if field == "wrong_verdict":
        ev["verdict"] = "REFUTED"
    if field == "open_flag":
        ev["closed_all_branches"] = False
    if field == "claim_verified":
        ev["verified"] = True
    if field == "missing_witness":
        ev["premise_sat_witness"] = None
    if field == "false_witness":
        witness["true_atoms"] = []
    if field == "wrong_proof_hash":
        proof["input_sha256"] = "0" * 64
    if field == "branch_removed":
        del root["right_child"]
    if field == "bad_rule":
        root["rule_id"] = "NOT_F"
    if field == "duplicate_root_id":
        proof["root_nodes"][1]["node_id"] = 0
    if field == "id_is_bool":
        proof["root_nodes"][0]["node_id"] = False
    if field == "sign_is_number":
        proof["root_nodes"][0]["sign"] = 1
    if field == "no_rhs":
        root["right_child"] = None
    if field == "false_status":
        ev["parse_status"] = "UNSUPPORTED"
    if field == "witness_world":
        witness["root_world"] = "unlisted"
    if field == "reversed_premises":
        doc["query"]["premises"].reverse()
    if field == "replaced_question":
        doc["query"]["conclusion"] = codec.formula_to_dict(P)
    if field == "notes_type":
        ev["notes"] = "fake"
    if field == "digest":
        doc["sha256"] = "0" * 64
    else:
        reseal(doc)
    with pytest.raises(ValueError):
        host.verify(query, doc)


def test_dual_witness_substitution_quantifier_chain_and_tautology_witness() -> None:
    q = question([P], Q)
    doc = host.issue(q)
    for false_side in (None, doc["evidence"]["countermodel"]):
        with pytest.raises(ValueError):
            host.verify(q, reseal(dict(doc, positive_model=false_side)))
    with pytest.raises(ValueError):
        host.issue(dict(q, receipt=doc, include_receipt=True))
    with pytest.raises(ValueError):
        host.verify(q, {})
    with pytest.raises(ValueError):
        host.verify(q, reseal(dict(doc, unexpected="x" * host.MAX_RECEIPT_BYTES)))
    changed = deepcopy(doc)
    changed["evidence"]["verdict"] = "ENTAILED"
    with pytest.raises(ValueError):
        host.verify(q, reseal(changed))

    x = Atom("Person", (Var("x"),))
    q_fol = question([Exists("x", "Entity", x)], Not(ForAll("x", "Entity", Not(x))))
    doc_fol = host.issue(q_fol)
    steps = json.dumps(doc_fol["evidence"]["proof_certificate"])
    assert "gamma" in steps and "delta" in steps
    assert host.verify(q_fol, doc_fol)["verdict"] == "ENTAILED"

    und = l0.EvaluationReceipt(l0.ParseStatus.RESOLVED, l0.QueryVerdict.UNDETERMINED, False)
    assert host.receipt_from_dict(host.receipt_to_dict(und)) == und
    assert not host.verify_finite_receipt(PRE, Q, und)

    taut_q = question([], Implies(P, P))
    taut_doc = host.issue(taut_q)
    taut_doc["evidence"]["premise_sat_witness"]["root_world"] = "missing"
    with pytest.raises(ValueError):
        host.verify(taut_q, reseal(taut_doc))


@pytest.mark.parametrize("positive", [False, True])
def test_second_premise_required_by_each_witness_and_both_beta_children(positive: bool) -> None:
    q = question([Atom("First"), Atom("Second")], Atom("Third"))
    packet = host.issue(q)
    assert host.verify(q, packet)["verdict"] == "NOT_ENTAILED"
    model = packet["positive_model"] if positive else packet["evidence"]["countermodel"]
    atoms = model["true_atoms"]
    (row,) = [entry for entry in atoms if entry["atom"]["predicate"] == "Second"]
    atoms.remove(row)
    reseal(packet)
    with pytest.raises(ValueError):
        host.verify(q, host.loads(host.dumps(packet)))

    p_in, g_out = Atom("In"), Atom("Out")
    q_beta = question([Implies(p_in, g_out), p_in], g_out)
    pkt_beta = host.issue(q_beta)
    split = pkt_beta["evidence"]["proof_certificate"]["root_step"]
    assert split["tag"] == "beta" and split["left_child"] != split["right_child"]
    split["right_child"] = split["left_child"]
    reseal(pkt_beta)
    with pytest.raises(ValueError):
        host.verify(q_beta, host.loads(host.dumps(pkt_beta)))


def test_existential_fresh_constant_and_vacuous_parameter_signatures() -> None:
    a = Const("a")
    premise = Exists("x", "Entity", Atom("Good", (Var("x"),)))
    goal = Atom("Good", (a,))
    assert l0.check_entailment([premise], goal).verdict.value == "NOT_ENTAILED"
    kind = "ENTAILMENT_NEG_CONCLUSION_UNSAT"
    signed = [(True, premise), (False, goal)]
    roots = tuple(l0.ProofSignedFormula(i, "w0", sign, formula) for i, (sign, formula) in enumerate(signed))
    derived = l0.ProofSignedFormula(2, "w0", True, goal)
    step = l0.ProofDelta("EXISTS_T", 0, a, derived, l0.ProofClose(2, 1))
    proof = l0.TableauClosureProof(
        "logos-proof/v1", kind, l0.compute_signed_query_sha256(kind, signed),
        "first-order-constant-domain", "constant", "T", roots, step,
    )
    ok, reason = proofcheck.verify_tableau_closure_proof(signed, proof, expected_query_kind=kind)
    assert not ok and "fresh" in reason.lower()

    for quant, field in ((l0.ForAll, "term"), (l0.Exists, "fresh_const")):
        pre_q = [quant("x", "S", Atom("P")), l0.Atom("A", (l0.Const("a"),))]
        rec = l0.check_entailment(pre_q, Atom("P"))
        pf = rec.proof_certificate
        assert pf is not None and isinstance(pf.root_step, (l0.ProofGamma, l0.ProofDelta))

        def _chk(term: Const) -> bool:
            cert = replace(pf, root_step=replace(pf.root_step, **{field: term}))
            return proofcheck.verify_evaluation_receipt_proof(
                premises=pre_q, conclusion=Atom("P"), receipt=replace(rec, proof_certificate=cert)
            )[0]

        assert _chk(l0.Const("other", "S"))
        for bad_name, bad_scope in [("a", "default"), ("", "default"), (True, "default"), ("other", " ")]:
            assert not _chk(l0.Const(bad_name, "S", bad_scope))  # type: ignore[arg-type]


@pytest.mark.parametrize("length", [249, 250, 256])
def test_legal_sort_round_trips_proof_and_keeps_wire_limit(length: int) -> None:
    sort = "S" * length
    atom = l0.Atom("P", (l0.Var("x", sort),))
    q = question([], l0.Implies(l0.ForAll("x", sort, atom), l0.Exists("x", sort, atom)))
    assert host.verify(q, host.issue(q))["verdict"] == "ENTAILED"
    if length == 256:
        for allow_w in (False, True):
            with pytest.raises(codec.ASTValidationError, match="term.name"):
                codec.term_from_dict(dict(kind="const", name=f"_eig_{sort}_1", sort=sort), {}, allow_solver_witness=allow_w)


def test_replay_with_io_and_search_blocked_and_no_extra_modules() -> None:
    program = """
import sys
from pathlib import Path
from logos_engine import l0_calculus as l0, portable_receipts as host
rows = [(host.loads(q.read_bytes()), host.loads((Path('receipts') / q.name).read_bytes()))
        for q in sorted(Path('examples').glob('*.json'))]
assert len(rows) == 5
seen = []
def deny(event, args):
    if event in ('open', 'os.listdir', 'os.scandir', 'os.system', 'subprocess.Popen') or event.startswith('socket.'):
        seen.append(event)
        raise AssertionError(event)
def forbidden(*a, **kw):
    raise AssertionError('solver called by receiver')
for name in ('check_entailment', 'check_consistency', '_solve_signed_tableau', '_build_narrow_fol_closure_proof'):
    setattr(l0, name, forbidden)
sys.addaudithook(deny)
try:
    open('forbidden-probe', 'rb')
except AssertionError:
    pass
assert seen == ['open']
seen.clear()
for q, packet in rows:
    assert host.verify(q, packet)['verified'] is True
assert not seen
assert {'logos_engine.cli', 'logos_engine.mcp_server', 'logos_engine.solver_bridge', 'sqlite3'}.isdisjoint(sys.modules)
"""
    subprocess.run([sys.executable, "-BS", "-c", program], cwd=ROOT, env=_subproc_env(), check=True, timeout=15)


def test_display_collisions_and_cli_pipes_across_hash_seeds(tmp_path: Path) -> None:
    p_col = Atom("P", (Const("a@b"),))
    q_col = Atom("P", (Const("a", concept_scope="b"),))
    assert p_col != q_col and str(p_col) == str(q_col)
    q_path = tmp_path / "query.json"
    p_path = tmp_path / "receipt.json"
    q_path.write_text(json.dumps(question([p_col, q_col], p_col)), encoding="utf-8")

    def cli(seed: int, *args: object, data: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(
            [sys.executable, "-BS", "-m", "logos_engine.portable_receipts", *(str(a) for a in args)],
            cwd=ROOT,
            input=data,
            capture_output=True,
            env=_subproc_env(PYTHONHASHSEED=str(seed)),
            timeout=20,
        )

    issued_1 = cli(1, "issue", q_path)
    assert issued_1.returncode == 0
    p_path.write_bytes(issued_1.stdout)
    verified_3 = cli(3, "verify", q_path, p_path)
    assert verified_3.returncode == 0 and json.loads(verified_3.stdout)["verified"] is True
    assert cli(3, "issue", q_path).stdout == p_path.read_bytes()

    #Also verify `logos receipt` via `logos_engine.cli`
    via_logos = subprocess.run(
        [sys.executable, "-BS", "-m", "logos_engine.cli", "receipt", "verify", str(q_path), "-"],
        cwd=ROOT,
        input=issued_1.stdout,
        capture_output=True,
        env=_subproc_env(),
        timeout=20,
        check=True,
    )
    assert json.loads(via_logos.stdout)["verified"] is True


def test_cli_error_codes_transport_limits_and_budget_exhaustion(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    def assert_cli_error(code: str, args: list[str], data: bytes = b"") -> None:
        res = subprocess.run(
            [sys.executable, "-BS", "-m", "logos_engine.portable_receipts", *args],
            cwd=ROOT,
            input=data,
            capture_output=True,
            env=_subproc_env(),
            timeout=20,
        )
        assert (res.returncode, res.stdout) == (2, b"")
        assert res.stderr in (code.encode() + b"\n", code.encode() + b"\r\n")
        assert b"Traceback" not in res.stderr

    for bad_raw in (b"{", b'{"premises":[],"private-goal":{}}', b'{"a":0,"a":1}', b'{"extra":NaN}', b"\xff"):
        assert_cli_error("input-format", ["issue", "-"], bad_raw)
    assert_cli_error("input-format", ["verify", "-", "-"], b"{}")

    ent_raw = (ROOT / "receipts/entailed.json").read_bytes()
    assert_cli_error("wrong-query", ["verify", "examples/independent.json", "-"], ent_raw)
    assert_cli_error("input-format", ["verify", "examples/independent.json", "-"], host.dumps(dict(host.loads(ent_raw), sha256="broken")))

    atoms = [l0.Atom(name, (l0.Var("x"),)) for name in "abc"]
    pre7 = []
    for mask in range(7):
        a, b, c = [atom if mask & (1 << bit) else l0.Not(atom) for bit, atom in enumerate(atoms)]
        pre7.append(l0.Exists("x", "Entity", l0.And(a, l0.And(b, c))))
    q7 = dict(premises=list(map(codec.formula_to_dict, pre7)), conclusion=codec.formula_to_dict(l0.Atom("P")))
    assert_cli_error("portable-evidence-unavailable", ["issue", "-"], host.dumps(q7))

    assert host.MAX_RECEIPT_BYTES == 1 << 20
    exact_1mib = b"{}" + b" " * ((1 << 20) - 2)
    assert host.loads(exact_1mib) == {}
    with pytest.raises(ValueError, match="1 MiB"):
        host.loads(exact_1mib + b" ")

    p_dict = codec.formula_to_dict(Atom("p"))
    with pytest.raises(codec.ASTValidationError, match="MAX_TOTAL_AST_NODES=512"):
        host.issue({"premises": [p_dict] * 512, "conclusion": p_dict})
    nested = p_dict
    for _ in range(33):
        nested = {"op": "not", "sub": nested}
    with pytest.raises(codec.ASTValidationError, match="MAX_AST_DEPTH=32"):
        host.issue({"premises": [], "conclusion": nested})

    for change in [
        {"premises": None}, {"allow_infinite_model": 0}, {"epistemic_system": "unknown"},
        {"domain_mode": "other"}, {"include_receipt": False}, {"file": "unused"}, {"receipt": {}},
    ]:
        q_ind = json.loads((ROOT / "examples/independent.json").read_bytes())
        with pytest.raises(ValueError):
            host.issue(dict(q_ind, **change))

    # Replay budget exhaustion raises EvalBudgetExceededError in Python and exits 2 with replay-budget on CLI
    monkeypatch.setattr(l0, "MAX_MODEL_EVAL_STEPS", 0)
    q_p, r_p = ROOT / "examples/independent.json", ROOT / "receipts/independent.json"
    with pytest.raises(l0.EvalBudgetExceededError):
        host.verify(host.loads(q_p.read_bytes()), host.loads(r_p.read_bytes()))
    assert host.main(["verify", q_p, r_p]) == 2
    assert capsys.readouterr() == ("", "replay-budget\n")


def test_one_shot_iterator_and_vanilla_mcp_contract() -> None:
    rec = l0.check_entailment([Atom("P")], Atom("P"))
    assert host.verify_finite_receipt(iter([Atom("P")]), Atom("P"), rec)
    assert not host.verify_finite_receipt(iter([l0.Not(Atom("P"))]), Atom("P"), rec)

    (schema,) = [x["inputSchema"] for x in TOOLS_CATALOG if x["name"] == "logos_check_entailment"]
    assert not {"receipt", "include_receipt"}.intersection(schema["properties"])
    q = json.loads((ROOT / "examples/entailed.json").read_bytes())
    with pytest.raises(ValueError):
        dispatch_tool_call("logos_check_entailment", dict(q, include_receipt=True))


CASES_PRIORITY = [
    (None, True, None),
    ({}, False, None),
    ({"r": {}}, True, None),
    ({"r": {"status": "pending", "claim_id": "A"}}, True, None),
    ({"r": {"status": "expired", "claim_id": "A"}}, True, None),
    ({"r": {"status": "revoked", "claim_id": "A"}}, False, None),
    ({"r": "false"}, True, None),
    ({"r": {"status": "verified", "claim_id": "B"}}, True, "B"),
    ({"r": {"status": "verified", "claim_id": "A"}}, True, "A"),
]


def _claims(holders: str, order: str) -> list[LedgerClaim]:
    p = Atom("p", ())
    return [
        LedgerClaim(cid, cid, 1, p if cid == "A" else Not(p), verified_receipt_id="r" if cid in holders else None)
        for cid in order
    ]


@pytest.mark.parametrize(("registry", "stock_accepts", "bound"), CASES_PRIORITY)
@pytest.mark.parametrize("holder", "AB")
@pytest.mark.parametrize("order", ["AB", "BA"])
def test_strict_claim_bound_priority_matrix(registry, stock_accepts: bool, bound, holder: str, order: str) -> None:
    pair = _claims(holder, order)
    before = deepcopy((pair, registry))
    rep_sym = audit_commitments(pair, trusted_receipt_registry=registry)
    assert set(rep_sym.dung_grounded_ids) == set(rep_sym.externally_verified_ids) == set()
    rep_stock = audit_commitments(pair, defeat_policy=PRIORITY, trusted_receipt_registry=registry)
    expected_stock = {holder} if stock_accepts else set()
    assert set(rep_stock.dung_grounded_ids) == set(rep_stock.externally_verified_ids) == expected_stock

    rep_strict_sym = audit_commitments_strict(pair, trusted_registry=registry)
    assert set(rep_strict_sym.dung_grounded_ids) == set(rep_strict_sym.externally_verified_ids) == set()
    rep_strict = audit_commitments_strict(pair, defeat_policy=PRIORITY, trusted_registry=registry)
    expected_strict = {holder} if holder == bound else set()
    assert set(rep_strict.dung_grounded_ids) == set(rep_strict.externally_verified_ids) == expected_strict
    assert (pair, registry) == before


def test_strict_claim_binding_exactness_and_untrusted_packet_rejection() -> None:
    for bound in ("A", "B"):
        for order in ("AB", "BA"):
            pair = _claims("AB", order)
            reg = {"r": {"status": "verified", "claim_id": bound}}
            rep = audit_commitments_strict(pair, trusted_registry=reg, defeat_policy=PRIORITY)
            assert set(rep.dung_grounded_ids) == set(rep.externally_verified_ids) == {bound}

    for bad_owner in ("A ", " A", "Ａ", "a"):
        p = Atom("Ready")
        pair_o = [LedgerClaim("A", "x", 1, p, verified_receipt_id="r"), LedgerClaim("B", "y", 1, Not(p))]
        rep_o = audit_commitments_strict(pair_o, trusted_registry={"r": dict(status="verified", claim_id=bad_owner)}, defeat_policy=PRIORITY)
        assert rep_o.dung_grounded_ids == rep_o.externally_verified_ids == ()

    for bad_reg in (True, [], {"r": True}, {"r": {"status": "verified"}}, {"r": {"status": True, "claim_id": "A"}}, {"r": {"status": " Verified ", "claim_id": "A"}}):
        rep_m = audit_commitments_strict(_claims("A", "A"), trusted_registry=bad_reg)  # type: ignore[arg-type]
        assert rep_m.active_claim_ids == rep_m.dung_grounded_ids == ("A",) and rep_m.externally_verified_ids == ()

    for bad_rid in (None, [], 1, "", "  "):
        cl = replace(_claims("A", "A")[0], verified_receipt_id=bad_rid)  # type: ignore[arg-type]
        reg_all = {k: {"status": "verified", "claim_id": "A"} for k in (None, 1, "", "  ")}
        rep_id = audit_commitments_strict([cl], trusted_registry=reg_all)  # type: ignore[arg-type]
        assert rep_id.externally_verified_ids == ()

    packet = {"claims": _claims("A", "AB"), "trusted_receipt_registry": {"r": {"status": "verified", "claim_id": "A"}}}
    with pytest.raises(TypeError, match="trusted_receipt_registry"):
        audit_commitments_strict(**packet, defeat_policy=PRIORITY)  # type: ignore[arg-type]


def test_packet_exchange_and_560_propositional_oracle(tmp_path: Path) -> None:
    dest = tmp_path / "receipts"

    def invoke(mode: str) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(
            [sys.executable, "-BS", str(ROOT / "scripts/exchange_receipts.py"), mode, str(dest)],
            capture_output=True,
            timeout=20,
            cwd=tmp_path,
            env=_subproc_env(),
        )

    assert invoke("emit").returncode == 0
    assert invoke("check").returncode == 0
    files = sorted(dest.glob("*.json"))
    assert len(files) == 5
    wrong = files[-1].read_bytes()
    files[0].write_bytes(wrong)
    assert invoke("check").returncode != 0
    assert invoke("emit").returncode != 0
    assert files[0].read_bytes() == wrong

    from scripts.verify_receipt_oracle import oracle
    counts = oracle()
    assert sum(counts.values()) == 560 and set(counts) == {"ENTAILED", "REFUTED", "NOT_ENTAILED", "INCONSISTENT"}
