# -*- coding: utf-8 -*-
"""Consolidated v1.0.0 regression suite for L0 bounded calculus, L2 argument graphs, and L3 commitment ledgers."""
from __future__ import annotations

from contextlib import closing
from dataclasses import replace
from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from logos_engine import json_ast, l0_calculus as l0, l2_fallacy as l2, proofcheck
from logos_engine.invariants import ConservationPart, DimensionalConservationLedger
from logos_engine.l0_calculus import (
    And,
    Atom,
    Const,
    Exists,
    ForAll,
    Implies,
    Not,
    Or,
    ParseStatus,
    QueryVerdict as V,
    Says,
    Var,
    check_consistency,
    check_entailment,
)
from logos_engine.proofcheck import verify_evaluation_receipt_proof
from logos_engine.l2_fallacy import ProvenanceTag, StepNode, audit_argument_graph
from logos_engine.l3_ledger import LedgerClaim, LogosSQLiteLedger, audit_commitments
from logos_engine.mcp_server import dispatch_tool_call
from logos_engine.upstream_core import UpstreamStandardError, project_aif_json

ROOT = Path(__file__).resolve().parents[1]
P, Q, R = map(Atom, ("P", "Q", "R"))
BOX = l0.ModalKind.EPISTEMIC_NECESSARY
DIA = l0.ModalKind.EPISTEMIC_POSSIBLE


def _subproc_env(**extra: str) -> dict[str, str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT) + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    env.update(extra)
    return env


def _quantified(want_true: bool) -> l0.Formula:
    variables = tuple(l0.Var(f"x{i}") for i in range(6))
    body: l0.Formula = l0.Or(Atom("p"), l0.Atom("R", variables)) if want_true else Atom("p")
    for x in variables:
        body = l0.Exists(x.name, x.sort, body) if want_true else l0.ForAll("x", x.sort, body)
    return body if want_true else l0.And(Atom("p"), l0.Or(Atom("q"), body))


@pytest.mark.parametrize(
    ("pre", "goal", "verdict"),
    [
        ([Atom("p"), Implies(Atom("p"), Atom("q"))], Atom("q"), "ENTAILED"),
        ([Atom("p"), Atom("q")], And(Atom("p"), Not(Atom("q"))), "REFUTED"),
        ([Atom("p"), Not(Atom("p"))], Atom("q"), "INCONSISTENT"),
        ([Atom("p")], Atom("q"), "NOT_ENTAILED"),
        ([Says("a", Atom("p"))], Atom("p"), "NOT_ENTAILED"),
    ],
)
def test_existing_native_and_mcp_contract_and_fresh_constant_horizon(pre, goal, verdict: str) -> None:
    r = check_entailment(pre, goal)
    obj = {"premises": list(map(json_ast.formula_to_dict, pre)), "conclusion": json_ast.formula_to_dict(goal)}
    arg = json_ast.strict_json_loads(json.dumps(obj))
    wire = dispatch_tool_call("logos_check_entailment", arg)
    assert r.verdict.value == wire["verdict"] == verdict
    assert r.parse_status.value == wire["parse_status"] == "RESOLVED"
    assert wire["proof_certificate_present"] is (r.proof_certificate is not None)
    if verdict == "NOT_ENTAILED":
        other = check_consistency([*pre, goal]).countermodel
        assert other is not None
        for raw, expected in [(wire["countermodel"], False), (json_ast.countermodel_to_dict(other), True)]:
            model = json_ast.countermodel_from_dict(json_ast.strict_json_loads(json.dumps(raw)))
            assert json_ast.countermodel_to_dict(model) == raw
            assert l0.verify_countermodel_well_formed(model, formulas=[*pre, goal], expected_domain_mode="constant")[0]
            assert all(l0.eval_in_model(model, model.root_world, f, strict_vocabulary=True) for f in pre)
            assert l0.eval_in_model(model, model.root_world, goal, strict_vocabulary=True) is expected
    else:
        assert r.proof_certificate is not None and wire["proof_certificate_verified"] is True
        assert verify_evaluation_receipt_proof(premises=pre, conclusion=goal, receipt=r)[0]
        assert not verify_evaluation_receipt_proof(premises=pre[:-1], conclusion=goal, receipt=r)[0]
        assert verify_evaluation_receipt_proof(premises=pre, conclusion=Not(goal), receipt=r)[0] is (verdict == "INCONSISTENT")


def test_fresh_constant_horizon_and_incompatible_readings() -> None:
    x = Var("x")
    predicates = [Atom(k, (x,)) for k in "abc"]
    pre = []
    for i in range(7):
        a, b, c = [atom if i & (1 << bit) else Not(atom) for bit, atom in enumerate(predicates)]
        pre.append(Exists("x", "Entity", And(a, And(b, c))))
    for n, expected in [(6, "NOT_ENTAILED"), (7, "UNDETERMINED")]:
        r = check_entailment(pre[:n], Atom("p"))
        assert r.parse_status.value == "RESOLVED" and r.verdict.value == expected
        assert r.proof_certificate is None and bool(r.countermodel) is (n == 6)

    p, q = Atom("p"), Atom("q")
    obligation = l0.ModalOp(l0.ModalKind.DEONTIC_OBLIGATORY, p)
    for facts, goal, verd in [
        ([obligation], p, "NOT_ENTAILED"),
        ([p], p, "ENTAILED"),
        ([Says("a", p), Says("b", Not(p))], q, "NOT_ENTAILED"),
        ([p, Not(p)], q, "INCONSISTENT"),
        ([Not(p)], p, "REFUTED"),
    ]:
        rec = check_entailment(facts, goal)
        assert (rec.parse_status.value, rec.verdict.value) == ("RESOLVED", verd)


@pytest.mark.parametrize("cheap", ["w0", "w1"])
@pytest.mark.parametrize(
    ("operator", "want_true"),
    [
        (lambda b: l0.ModalOp(DIA, b), True),
        (lambda b: l0.ModalOp(BOX, b), False),
        (lambda b: l0.ModalOp(l0.ModalKind.DEONTIC_PERMITTED, b), True),
        (lambda b: l0.ModalOp(l0.ModalKind.DEONTIC_OBLIGATORY, b), False),
        (lambda b: l0.Says("s", b, "e"), False),
        (lambda b: l0.Knows("k", b), False),
    ],
)
def test_cheap_modal_witness_survives_expensive_sibling(cheap: str, operator, want_true: bool) -> None:
    p = Atom("p")
    edges = frozenset([("w0", "w0"), ("w1", "w1"), ("w0", "w1")])
    dom = tuple(l0.Const(str(i)) for i in range(7 if want_true else 8))
    facts = frozenset((w, p) for w in ("w0", "w1") if (w == cheap) == want_true)
    cm = l0.Countermodel(
        ("w0", "w1"), "w0", {"Entity": dom}, edges, edges,
        {("s", "e"): edges}, facts, agent_epistemic_edges={"k": edges},
    )
    budget = [128]
    assert l0.eval_in_model(cm, "w0", operator(_quantified(want_true)), strict_vocabulary=True, _step_budget=budget) is want_true


def test_l0_witness_ordering_display_ties_and_option_guards() -> None:
    def body(x):
        return l0.Atom("R", (x, x, l0.Const("a"), l0.Const("b")))

    first: l0.Formula = body(l0.Var("x0"))
    for i in reversed(range(5)):
        first = l0.Exists(f"x{i}", "Entity", first)
    second = l0.ModalOp(BOX, l0.Exists("x", "Entity", body(l0.Var("x"))))
    assert l0.check_entailment([first, second], l0.ModalOp(BOX, Atom("q"))).verdict == l0.QueryVerdict.NOT_ENTAILED

    goal = l0.ModalOp(BOX, l0.Or(l0.Says("s", Atom("p")), l0.Says("s", Atom("q"))))
    cm = l0.check_entailment([], goal).countermodel
    assert cm is not None
    targets = {v for w, v in cm.speaker_edges["s"] if w != "w0" and w != v}
    assert len(targets) == 2 and ("w0", min(targets)) in cm.speaker_edges["s"]

    for bad in (l0.Atom("B", (l0.Var("u"),)), l0.Atom("p", (l0.Const("a"),))):
        claims = [l0.AmbiguousClaim("p", (Atom("p"),)), l0.AmbiguousClaim("not_p", (l0.Not(Atom("p")),))]
        rec = l0.check_entailment_ambiguous(claims, [Atom("q"), bad])
        assert rec.parse_status == l0.ParseStatus.INVALID_INPUT and rec.verdict == l0.QueryVerdict.UNDETERMINED

    alt = l0.Atom("p", (l0.Const("a"),))
    rec_amb = l0.check_entailment_ambiguous([l0.AmbiguousClaim("p", (Atom("p"), alt))], [Atom("q")])
    assert rec_amb.parse_status == l0.ParseStatus.AMBIGUOUS and rec_amb.verdict == l0.QueryVerdict.NOT_ENTAILED

    for loc in ("hard", "default", "query"):
        bad_f = l0.Exists("x", "A", l0.Atom("p", (l0.Var("x", "B"),)))
        rep = l0.evaluate_defeasible_theory(
            [l0.DefeasibleConstraint("r", bad_f if loc != "query" else Atom("p"), int(loc == "default"))],
            bad_f if loc == "query" else Atom("q"),
        )
        assert rep.parse_status == l0.ParseStatus.INVALID_INPUT and not rep.preferred_extensions

    for val in (0, 1, "false"):
        for api, args in ((l0.check_consistency, ([],)), (l0.check_entailment, ([], Atom("p")))):
            with pytest.raises(ValueError, match="allow_infinite_model"):
                api(*args, allow_infinite_model=val)  # type: ignore[arg-type]

    for n in (249, 250, 256):
        sort = "S" * n
        at = l0.Atom("R", (l0.Var("x", sort),))
        cert = l0.check_entailment([], l0.Implies(l0.ForAll("x", sort, at), l0.Exists("x", sort, at))).proof_certificate
        assert cert is not None and len(cert.root_step.child.term.name) <= 256  # type: ignore[attr-defined]

    edges = frozenset([("w0", "w0"), ("w0", "w1"), ("w1", "w1")])
    cm_b = l0.Countermodel(("w0", "w1"), "w0", {"Entity": tuple(map(l0.Const, "ab"))}, edges, edges, {}, frozenset())
    budget = [20]
    with pytest.raises(l0.EvalBudgetExceededError):
        l0.eval_in_model(cm_b, "w0", l0.ModalOp(DIA, _quantified(True)), _step_budget=budget)
    assert budget[0] < 0

    for quant in (l0.ForAll, l0.Exists):
        for var, sort_s, b_fm, dom in [
            (True, "S", Atom("p"), (l0.Const("a", "S"),)),
            ("x", 1, Atom("p"), (l0.Const("a", "S"),)),
            ("x", "S", l0.Atom("T", (l0.Var("x", "U"),)), (l0.Const("a", "S"),)),
            ("x", "S", Atom("p"), (l0.Const("a", "U"),)),
        ]:
            cm_q = l0.Countermodel(("w0",), "w0", {sort_s: dom}, frozenset([("w0", "w0")]), frozenset([("w0", "w0")]), {}, frozenset())  # type: ignore[dict-item]
            with pytest.raises(ValueError):
                l0.eval_in_model(cm_q, "w0", quant(var, sort_s, b_fm), strict_vocabulary=True)  # type: ignore[arg-type]

    for want_t in (False, True):
        pre_r = [] if want_t else [Atom("p"), l0.Atom("T", tuple(map(l0.Const, "abcdefgh")))]
        g_r = l0.ModalOp(DIA if want_t else BOX, _quantified(want_t))
        rec_r = l0.check_entailment(pre_r, g_r)
        assert rec_r.verdict == l0.QueryVerdict.NOT_ENTAILED
        for m_w, exp_b in [(rec_r.countermodel, False), (l0.check_consistency([*pre_r, g_r]).countermodel, True)]:
            assert m_w is not None and l0.eval_in_model(m_w, m_w.root_world, g_r, strict_vocabulary=True) is exp_b

    cm_p = l0.check_consistency([Atom("p")]).countermodel
    assert cm_p is not None
    for val_s in (1, "false"):
        with pytest.raises(ValueError, match="strict_vocabulary"):
            l0.eval_in_model(cm_p, "w0", Atom("p"), strict_vocabulary=val_s)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="strict_semantic_minimal"):
            l0.extract_minimal_unsat_core([], strict_semantic_minimal=val_s)  # type: ignore[arg-type]

    # Display collision tie-breaking across hash seeds + speaker channel summary labels
    probe = (
        "import json\n"
        "from logos_engine import Atom, Const, check_consistency, json_ast\n"
        "plain = Atom('P', (Const('a@b'),))\n"
        "scoped = Atom('P', (Const('a', concept_scope='b'),))\n"
        "cm = check_consistency([plain, scoped]).countermodel\n"
        "rows = json_ast.countermodel_to_dict(cm)['true_atoms']\n"
        "print(json.dumps([r['atom']['args'][0]['name'] for r in rows]))\n"
    )
    for seed in (1, 2, 7, 917):
        raw = subprocess.check_output([sys.executable, "-BS", "-c", probe], cwd=ROOT, env=_subproc_env(PYTHONHASHSEED=str(seed)), timeout=10)
        assert json.loads(raw) == ["a", "a@b"]

    for rev in (False, True):
        pair = ("A", "事件")
        label = json.dumps(dict(speaker=pair[0], event_id=pair[1]), ensure_ascii=False)
        names = [pair, label, "#" + label, "ordinary", ("B", "t")]
        channels = {name: frozenset({("w0", f"w{i}")}) for i, name in enumerate(names)}
        if rev:
            channels = dict(reversed(channels.items()))
        display = replace(cm_p, speaker_edges=channels).summary()["speaker_edges"]
        assert len(display) == len(channels)

    for pred, sys_name in [(" ", "T"), ("P", "K")]:
        pf0 = l0.check_entailment([P], P).proof_certificate
        assert pf0 is not None
        at_bad = l0.Atom(pred)
        cert_bad = replace(pf0, root_nodes=tuple(replace(nd, formula=at_bad) for nd in pf0.root_nodes), epistemic_system=sys_name)
        assert not proofcheck.verify_tableau_closure_proof([(True, at_bad), (False, at_bad)], cert_bad, expected_epistemic_system=sys_name, ignore_hash_for_structural_test=True)[0]


def _node(key: str, formula: l0.Formula, premises=(), rules=(), kind: str = "observed", receipt=None) -> StepNode:
    return StepNode(key, formula, ProvenanceTag(kind, "speaker", receipt), premises, rules)


def _audit(*steps: StepNode):
    return audit_argument_graph({s.node_id: s for s in steps})


def test_l2_argument_graph_joint_roots_provenance_and_step_id_guards(monkeypatch: pytest.MonkeyPatch) -> None:
    for reverse in (False, True):
        for left, middle, right, goal in [(P, Or(P, Q), Not(P), Q), (Not(P), Implies(P, Not(Q)), P, Not(Q))]:
            nodes = [_node("a", left), _node("b", right), _node("c", middle, rules=("a",)), _node("d", goal, ("b",), ("c",)), _node("last", R, ("d",))]
            rep = _audit(*(reversed(nodes) if reverse else nodes))
            assert rep.verdict == V.INCONSISTENT
            conflicts = {d.node_id: d for d in rep.diagnostics if d.code == "E09_INCONSISTENT_PREMISES"}
            for tgt in ("d", "last"):
                assert set(conflicts[tgt].witness_ids) == {"a", "b", tgt}
            assert _audit(*nodes[:3], _node("other", right, ("b",))).verdict == V.ENTAILED

    for goal, verd, codes in [
        (And(P, Not(P)), V.REFUTED, ["E07_SELF_REFUTING_INFERENCE"]),
        (Or(P, Not(P)), V.ENTAILED, []),
        (P, V.NEEDS_ASSUMPTION, ["E08_UNSUPPORTED_ZERO_PREMISE_CLAIM"]),
    ]:
        rep_z = _audit(_node("d", goal, kind="derived"))
        assert rep_z.verdict == verd and [d.code for d in rep_z.diagnostics] == codes

    rep_tr = _audit(_node("a", P), _node("b", Or(P, Q), ("a",)), _node("c", Not(P), ("b",)))
    assert rep_tr.verdict == V.NOT_ENTAILED and rep_tr.diagnostics[-1].candidate_bridge is None

    for kind in ("observed", "reported", "assumed", "derived", "receipt"):
        for edge in ("premises", "rules"):
            a = _node("a", P, receipt="independent")
            deps = {edge: ("a",)}
            rep_p = _audit(a, _node("b", P, **deps, kind=kind, receipt="claimed"))
            assert rep_p.verdict == V.NOT_ENTAILED and [(d.node_id, d.code) for d in rep_p.diagnostics] == [("b", "E04_PROVENANCE_FABRICATION")]

    for bad_k, ref_k in [("c", "d"), ("d", "c")]:
        steps = [_node("a", P), _node("b", Not(P)), _node(bad_k, R, ("a", "b")), _node(ref_k, Not(P), ("a",))]
        for order in (steps, list(reversed(steps))):
            rep_o = _audit(*order)
            assert rep_o.verdict == V.INCONSISTENT
            assert {(d.node_id, d.code) for d in rep_o.diagnostics} == {(bad_k, "E09_INCONSISTENT_PREMISES"), (ref_k, "E07_SELF_REFUTING_INFERENCE")}

    for bad_steps in [
        [_node("a", Atom("bad", (Var("x"),)))],
        [_node("a", Atom("bad", (Var("x"),)), kind="derived")],
        [_node("a", P), _node("d", P, ("a",)), _node("bad", Atom("bad", (Var("x"),)))],
        [_node("a", P), _node("d", Atom("P", (Const("c"),)), ("a",))],
        [_node("a", P), _node("b", Atom("P", (Const("c"),))), _node("c", Or(Q, Not(Q)), ("a",)), _node("d", Or(Q, Not(Q)), ("c", "b"))],
    ]:
        rep_inv = _audit(*bad_steps)
        assert (rep_inv.parse_status, rep_inv.verdict) == (ParseStatus.INVALID_INPUT, V.UNDETERMINED)

    unary = Atom("P", (Const("c"),))
    assert _audit(_node("a", P), _node("b", unary), _node("c", P, ("a",)), _node("d", unary, rules=("b",))).verdict == V.ENTAILED

    taut = Or(Q, Not(Q))
    x, y = Var("x", "Thing"), Var("y", "Thing")
    edge_f, back_f = Atom("before", (x, y)), Atom("before", (y, x))
    assumptions = [
        ForAll("x", "Thing", Exists("y", "Thing", edge_f)),
        ForAll("x", "Thing", Not(Atom("before", (x, x)))),
        ForAll("x", "Thing", ForAll("y", "Thing", Implies(edge_f, Not(back_f)))),
    ]
    steps_h, copies = [], []
    for i, assump in enumerate(assumptions):
        k_r, k_c = f"root{i}", f"copy{i}"
        steps_h.extend((_node(k_r, assump), _node(k_c, taut, rules=(k_r,))))
        copies.append(k_c)
    rep_h = _audit(*steps_h, _node("merge", taut, tuple(copies)))
    assert (rep_h.parse_status, rep_h.verdict) == (ParseStatus.RESOLVED, V.UNDETERMINED)
    assert rep_h.diagnostics[0].code == "E10_UNDETERMINED_INFERENCE_HORIZON"

    rep_sep = _audit(_node("a", P), _node("b", Not(P)), _node("c", Or(P, Q), ("a",)), _node("d", Not(Q), ("c", "b")))
    assert {(d.code, d.witness_ids) for d in rep_sep.diagnostics} == {("E09_INCONSISTENT_PREMISES", ("a", "b", "d")), ("E07_SELF_REFUTING_INFERENCE", ("c", "b", "d"))}

    rep_ed = _audit(_node("a", P, kind="derived"), _node("b", Not(P)), _node("c", Or(P, Q), ("a",)), _node("d", Q, ("c", "b")))
    assert rep_ed.verdict == V.NEEDS_ASSUMPTION and [d.node_id for d in rep_ed.diagnostics] == ["a"]

    rep_miss = _audit(_node("a", P, ("absent",), ("no_rule",)))
    assert [d.code for d in rep_miss.diagnostics] == ["E00_UNBOUND_PREMISE", "E00_UNBOUND_RULE"]
    rep_cyc = _audit(_node("a", P, rules=("b",)), _node("b", Q, ("a",)))
    assert rep_cyc.diagnostics[0].code == "E03_CIRCULAR_PROOF"
    rep_sh = _audit(_node("a", P), _node("d", Q, ("a", "a"), ("a",)))
    assert rep_sh.diagnostics[0].witness_ids == ("a", "d") and rep_sh.diagnostics[0].candidate_bridge == Implies(P, Q)

    # Swapped step IDs rejected before inference
    tag = l2.ProvenanceTag("observed", "s")
    swapped = {"a": l2.StepNode("b", P, tag), "b": l2.StepNode("a", Not(P), tag), "goal": l2.StepNode("goal", P, tag, ("a",))}
    monkeypatch.setattr(l2, "check_entailment", lambda *_: pytest.fail("inference before ID validation"))
    res_sw = l2.audit_argument_graph(swapped)
    assert (res_sw.parse_status, res_sw.verdict) == (ParseStatus.INVALID_INPUT, V.UNDETERMINED)
    assert [(d.code, d.witness_ids) for d in res_sw.diagnostics] == [("E00_NODE_ID_MISMATCH", ("a", "b")), ("E00_NODE_ID_MISMATCH", ("b", "a"))]


def test_l3_ledger_minimality_sqlite_decimal_span_digest_and_aif_speaker(tmp_path: Path) -> None:
    for formulas in [[Atom("p", (Var("x"),))], [Atom("p"), Atom("p", (Const("c"),))]]:
        cls = [LedgerClaim(str(i), str(i), i, f, verified_receipt_id="r") for i, f in enumerate(formulas)]
        rep = audit_commitments(cls)
        assert rep.parse_status == ParseStatus.INVALID_INPUT and rep.dung_grounded_ids == ()

    def q_clash(depth: int) -> l0.Formula:
        vs = tuple(Var(f"x{i}") for i in range(depth))
        qf = Atom("Q", vs)
        b_f: l0.Formula = And(qf, Not(qf))
        for v in reversed(vs):
            b_f = Exists(v.name, v.sort, b_f)
        return b_f

    for depth, ids, status in [(0, ("a", "b"), "CERTIFIED_SUBSET_MINIMAL"), (6, ("b",), "CERTIFIED_SUBSET_MINIMAL"), (7, ("a", "b"), "REDUCED_UNPROVEN_MINIMAL")]:
        p_a = Atom("p")
        b_fm = Not(p_a) if not depth else And(Not(p_a), q_clash(depth))
        rep_m = audit_commitments([LedgerClaim("a", "s", 0, p_a), LedgerClaim("b", "s", 1, b_fm)])
        assert rep_m.verdict == V.INCONSISTENT
        (diag,) = rep_m.diagnostics
        assert (diag.minimal_witness_ids, diag.minimality_status) == (ids, status)

    for digits in (512, 513):
        bound, part, tol = Decimal("1" * digits), Decimal("2" * digits), Decimal("0." + "3" * (digits - 1) + "0")
        ledger = DimensionalConservationLedger("budget", "u", bound, "cap", (ConservationPart("A", part, "a"),), tolerance=tol)
        db_path = tmp_path / f"ledger_{digits}.db"
        with closing(LogosSQLiteLedger(db_path)) as db:
            db.add_conservation(ledger)
        with closing(LogosSQLiteLedger(db_path)) as db:
            (restored,) = db.load_all_conservations()
            for n_val, exp_val in zip((restored.total_bound, restored.parts[0].value, restored.tolerance), (bound, part, tol)):
                assert isinstance(n_val, Decimal) and n_val.as_tuple() == exp_val.as_tuple()
            assert db.audit() == audit_commitments([], conservation_ledgers=[ledger])

    with closing(LogosSQLiteLedger()) as db_leg:
        db_leg._conn.execute("INSERT INTO conservation_ledgers VALUES (1, 'old', 'u', '10.0', 'cap', ?, 0, 1, '0')", ('[{"label":"A","value":"11","source_claim_id":"a"}]',))
        (old,) = db_leg.load_all_conservations()
        assert (old.total_bound, old.parts[0].value, old.tolerance) == ("10.0", "11", "0")
        assert db_leg.audit().verdict == V.INCONSISTENT

    with closing(LogosSQLiteLedger()) as db_cap:
        db_cap.add_conservation(DimensionalConservationLedger("budget", "u", "1" * 513, "cap", ()))
        assert db_cap.audit().parse_status == ParseStatus.INVALID_INPUT

    # Pure memory path works without _sqlite3 C extension
    no_sqlite_code = (
        "import sys; sys.modules['_sqlite3'] = None\n"
        "from logos_engine import mcp_server\n"
        "from logos_engine.upstream_core import solve_iccma_af\n"
        "from logos_engine.l3_ledger import LogosSQLiteLedger, audit_commitments\n"
        "assert not audit_commitments([]).diagnostics\n"
        "assert solve_iccma_af('p af 1').grounded_extension == (1,)\n"
        "assert 'sqlite3' not in sys.modules\n"
    )
    subprocess.run([sys.executable, "-B", "-c", no_sqlite_code], cwd=ROOT, env=_subproc_env(), check=True)

    # Restored span digest tamper guard & per_speaker consistency_scope
    for field, val in [("source_span", "¬p"), ("span_sha256", "0" * 64)]:
        sp_db = tmp_path / f"span_{field}.db"
        p_lc = Atom("p")
        claim = LedgerClaim("a", "甲", 1, p_lc, "原文 p", verified_receipt_id="receipt")
        with closing(LogosSQLiteLedger(sp_db)) as db, db._conn:
            db._conn.execute(
                "INSERT INTO claims VALUES (?,?,?,?,?,?,?,?)",
                ("a", "甲", 1, '{"op":"atom","predicate":"p","args":[]}', "原文 p", "383b35d5f05e54feaa0e9c02e7cda4ed17b46c1753f8f36c16b739cd2e06a93f", None, "receipt"),
            )
        with closing(LogosSQLiteLedger(sp_db)) as db:
            assert db.load_all_claims() == {"a": claim}
            with db._conn:
                db._conn.execute(f"UPDATE claims SET {field}=? WHERE claim_id=?", (val, "a"))
        with closing(LogosSQLiteLedger(sp_db)) as db:
            with pytest.raises(ValueError, match="span_sha256.*'a'"):
                db.load_all_claims()

    for same_sp, third, joint_v, local_v in [
        (False, Not(And(Atom("p"), Atom("q"))), V.INCONSISTENT, V.CONSISTENT),
        (True, Not(And(Atom("p"), Atom("q"))), V.INCONSISTENT, V.INCONSISTENT),
        (False, Atom("r"), V.CONSISTENT, V.CONSISTENT),
    ]:
        cls_sp = [LedgerClaim(k, "s" if same_sp else k, i, f) for i, (k, f) in enumerate(zip("abc", (Atom("p"), Atom("q"), third)))]
        assert check_consistency([c.formula for c in cls_sp]).verdict == joint_v
        res_sp = audit_commitments(cls_sp)
        assert res_sp.verdict == local_v and res_sp.consistency_scope == "per_speaker"

    for people in [(1, "1"), (1, 2), (2, 1)]:
        doc_aif = {
            "nodes": [{"nodeID": "l", "type": "L"}, {"nodeID": "ya", "type": "YA", "text": "Asserting"}, {"nodeID": "i", "type": "I", "text": "p"}],
            "edges": [{"fromID": "l", "toID": "ya"}, {"fromID": "ya", "toID": "i"}],
            "locutions": [{"nodeID": "l", "personID": people[0]}, {"nodeID": "l", "participantID": people[1]}],
        }
        if str(people[0]) == str(people[1]):
            (cl_aif,) = project_aif_json(doc_aif).asserted_claims
            assert (cl_aif.speaker_id, cl_aif.claim_node_id) == ("1", "i")
        else:
            with pytest.raises(UpstreamStandardError, match="AIF_CONFLICTING_LOCUTION_SPEAKER"):
                project_aif_json(doc_aif)
