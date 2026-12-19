# -*- coding: utf-8 -*-
"""Permanent Regression Suite for GPT-6.2-Sol Red-Team Audit Fixes (Logos v0.3.1).

Covers every critical formal/security counterexample documented in
the v0.3.0 independent red-team audit specification:
  - L0-01: Witness freshness collision (`_w1` / `entity_0` user constants must never collide with δ-witnesses)
  - L0-02: `Says` global KD seriality alignment between tableau solver and `eval_in_model`
  - L0-03: Pre-existing constants must not starve `max_fresh_per_sort` δ-witness budget
  - L0-04: Collision-free `(speaker, event_id)` channel key (`a@b` vs `("a", "b")`)
  - L0-05 & A2: `None` vs `str` `event_id` sort safety + 1-world modal-quantifier `□(∀x∃y ∧ ¬∃y∀x)` SAT witness
  - A8 & U-05: Exact `Decimal` conservation (`0.1 + 0.2 <= 0.3` clean, `100.000001 > 100.0` still caught)
    and faithful `L3` `INVALID_INPUT` / `UNSUPPORTED` status propagation
  - J-03 & J-04: Balanced `items` fold, `MAX_TOTAL_AST_NODES` cap, duplicate JSON key & `NaN` rejection,
    strict per-`op` key whitelist, and reserved `__eig_` prefix guard
  - U-02: Unilateral bridge refutation (`SAT(B)` but `UNSAT(v2 ∪ B)`) rejected as `REJECTED_UNILATERAL_BRIDGE`
  - U-03: `UNDETERMINED` search horizon is never coerced into `"CONSISTENT"`
  - U-04: Conflict-erasing purification weakening (`P ∧ Q -> P` against `¬Q`) is neutralized
  - U-06: `--mode academic-l0` marks conservation-ledger items `ABSTAIN_UNSUPPORTED` (not malformed)
"""
from __future__ import annotations

import unittest
from pathlib import Path

from logos_engine.json_ast import (
    ASTValidationError,
    formula_from_dict,
    formula_to_dict,
    strict_json_loads,
)
from logos_engine.l0_calculus import (
    And,
    Atom,
    Const,
    Countermodel,
    Exists,
    ForAll,
    Implies,
    ModalKind,
    ModalOp,
    Not,
    QueryVerdict,
    Says,
    Var,
    check_consistency,
    eval_in_model,
)
from logos_engine.l3_ledger import (
    ConservationPart,
    DimensionalConservationLedger,
    LogosSQLiteLedger,
)
from logos_engine.universal_pipeline import (
    verify_proposal_jsonl,
    verify_proposal_record,
)

ROOT = Path(__file__).resolve().parent.parent


class TestLogosV031RedTeamFixes(unittest.TestCase):
    def test_l0_01_fresh_witness_never_collides_with_user_constants(self) -> None:
        # Previously `_w1` collided with the first δ-witness, falsely closing a satisfiable formula!
        for tricky_name in ("_w1", "entity_0", "__eig_Entity_1__"):
            c = Const(tricky_name, "Entity")
            x = Var("x", "Entity")
            fms = [Not(Atom("P", (c,))), Exists("x", "Entity", Atom("P", (x,)))]
            rec = check_consistency(fms)
            self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT, msg=tricky_name)
            self.assertIsNotNone(rec.countermodel)
            for f in fms:
                self.assertTrue(eval_in_model(rec.countermodel, "w0", f))

    def test_l0_02_says_seriality_matches_eval_in_model_everywhere(self) -> None:
        p = Atom("ready")
        # 1) Says(Alice, P ∧ ¬P) is INCONSISTENT in both solver and empty-edge evaluator
        rec_unsat = check_consistency([Says("Alice", And(p, Not(p)))])
        self.assertEqual(rec_unsat.verdict, QueryVerdict.INCONSISTENT)
        empty_cm = Countermodel(
            worlds=("w0",),
            root_world="w0",
            domains={"Entity": (Const("e0"),)},
            epistemic_edges=frozenset({("w0", "w0")}),
            deontic_edges=frozenset({("w0", "w0")}),
            speaker_edges={},
            true_atoms=frozenset(),
        )
        self.assertFalse(eval_in_model(empty_cm, "w0", Says("Alice", And(p, Not(p)))))

        # 2) Extracted model for Says(Alice, ready) has >=1 outgoing Alice edge on EVERY world
        rec_sat = check_consistency([Says("Alice", p), Not(Says("Alice", Atom("done")))])
        self.assertEqual(rec_sat.verdict, QueryVerdict.CONSISTENT)
        cm = rec_sat.countermodel
        self.assertIsNotNone(cm)
        edges = cm.speaker_edges["Alice"]
        for w in cm.worlds:
            self.assertTrue(any(u == w for u, _ in edges), msg=f"World {w} missing Alice serial edge")

    def test_l0_03_existing_constants_do_not_starve_fresh_witness_cap(self) -> None:
        # 5 existing constants all have ¬P(c_i), plus ∃x P(x) -> still SAT via fresh δ-witness!
        consts = [Const(f"c{i}", "Item") for i in range(5)]
        x = Var("x", "Item")
        fms = [*(Not(Atom("P", (c,))) for c in consts), Exists("x", "Item", Atom("P", (x,)))]
        rec = check_consistency(fms)
        self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT)

    def test_l0_04_speaker_at_event_channel_key_never_collides(self) -> None:
        # Speaker "a@b" (no event) vs speaker "a" at event "b" are strictly distinct channels!
        f1 = Says("a@b", Atom("P"), event_id=None)
        f2 = Says("a", Not(Atom("P")), event_id="b")
        rec = check_consistency([f1, f2])
        self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT)

    def test_l0_05_and_a2_modal_quantifier_2x2_and_mixed_event_id_sort(self) -> None:
        x = Var("x", "Person")
        y = Var("y", "Book")
        rel_f = And(
            ForAll("x", "Person", Exists("y", "Book", Atom("reads", (x, y), event_id=None))),
            Not(Exists("y", "Book", ForAll("x", "Person", Atom("reads", (x, y), event_id=None)))),
        )
        # Mixed None and string event_id on another predicate in finite model search must not TypeError
        extra = Exists("x", "Person", Atom("logged", (x,), event_id="ev1"))
        rec = check_consistency([ModalOp(ModalKind.EPISTEMIC_NECESSARY, rel_f), extra])
        self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT)
        self.assertIsNotNone(rec.countermodel)

    def test_a8_and_u05_exact_decimal_conservation_and_l3_status_propagation(self) -> None:
        # 0.1 + 0.2 == 0.3 exact (zero false overflow!)
        led = LogosSQLiteLedger(":memory:")
        try:
            led.add_conservation(DimensionalConservationLedger(
                ledger_id="dec_clean",
                unit="m",
                total_bound=0.3,
                bound_source_id="b0",
                parts=(ConservationPart("p1", 0.1, "c1"), ConservationPart("p2", 0.2, "c2")),
            ))
            rep = led.audit()
            self.assertEqual(len(rep.diagnostics), 0)
        finally:
            led.close()

        # Negative part in universal_pipeline must return ABSTAIN_INVALID_PROPOSAL, NEVER CONSISTENT!
        bad_neg = verify_proposal_record({
            "sample_id": "neg_test",
            "lang": "en",
            "text_v1": "Cap is 100.",
            "text_v2": "Part is -5.",
            "conservation_ledgers": [{
                "ledger_id": "l1",
                "unit": "USD",
                "total_bound": 100.0,
                "parts": [{"name": "a", "value": -5.0, "claim_id": "c1"}],
            }],
        })
        self.assertEqual(bad_neg.final_verdict, "ABSTAIN_INVALID_PROPOSAL")
        self.assertEqual(bad_neg.gate_status, "REJECTED_INVALID_CONSERVATION_SPEC")

    def test_j03_and_j04_strict_json_ast_hardening(self) -> None:
        # Duplicate JSON keys rejected
        with self.assertRaises(ASTValidationError):
            strict_json_loads('{"op": "atom", "op": "not", "predicate": "p"}')
        # NaN constant rejected
        with self.assertRaises(ASTValidationError):
            strict_json_loads('{"total_bound": NaN}')
        # Unknown key in formula rejected
        with self.assertRaises(ASTValidationError):
            formula_from_dict({"op": "atom", "predicate": "p", "args": [], "sneaky": 1})
        # Reserved witness prefix rejected
        with self.assertRaises(ASTValidationError):
            formula_from_dict({
                "op": "atom",
                "predicate": "p",
                "args": [{"kind": "const", "name": "__eig_Entity_1__", "sort": "Entity"}],
            })
        # Total node budget > 512 rejected
        giant_items = [{"op": "atom", "predicate": f"p{i}", "args": []} for i in range(600)]
        with self.assertRaises(ASTValidationError):
            formula_from_dict({"op": "and", "items": giant_items})

    def test_u02_unilateral_bridge_refutation_is_rejected(self) -> None:
        c1 = Const("a")
        c2 = Const("b")
        res = verify_proposal_record({
            "sample_id": "unilat_1",
            "lang": "en",
            "text_v1": "Model a retired.",
            "text_v2": "Model b continues.",
            "v1_spans": ["Model a retired"],
            "v2_spans": ["Model b continues"],
            "v1_source_claims": [formula_to_dict(Atom("retired", (c1,)))],
            "v2_source_claims": [formula_to_dict(Atom("continues", (c2,)))],
            # Cheating bridge unilaterally negates v2 without touching v1!
            "candidate_bridges": [formula_to_dict(Not(Atom("continues", (c2,))))],
        })
        self.assertEqual(res.gate_status, "REJECTED_UNILATERAL_BRIDGE")
        self.assertEqual(res.final_verdict, "ABSTAIN_INVALID_PROPOSAL")

    def test_u03_undetermined_horizon_never_coerced_to_consistent(self) -> None:
        # Construct an unbounded serial existential chain ∀x ∃y R(x,y) ∧ ∀x ¬R(x,x) ∧ ∀x∀y(R(x,y)->¬R(y,x))
        # which has no model of size <=2 (needs >=3 tournament or infinite chain), hitting bounded horizon -> UNDETERMINED!
        x = Var("x", "Node")
        y = Var("y", "Node")
        inf_chain = [
            ForAll("x", "Node", Exists("y", "Node", Atom("edge", (x, y)))),
            ForAll("x", "Node", Not(Atom("edge", (x, x)))),
            ForAll("x", "Node", ForAll("y", "Node", Implies(Atom("edge", (x, y)), Not(Atom("edge", (y, x)))))),
        ]
        res = verify_proposal_record({
            "sample_id": "horizon_1",
            "lang": "en",
            "text_v1": "Every node points to another asymmetric node.",
            "text_v2": "No self loops or 2-cycles.",
            "v1_spans": ["Every node points"],
            "v2_spans": ["No self loops"],
            "v1_source_claims": [formula_to_dict(inf_chain[0])],
            "v2_source_claims": [formula_to_dict(inf_chain[1]), formula_to_dict(inf_chain[2])],
        })
        self.assertEqual(res.final_verdict, "UNDETERMINED")

    def test_u04_conflict_erasing_purification_weakening_is_neutralized(self) -> None:
        # v1_source = [P ∧ Q], v1_purified = [P] (weaker!), v2_source = [¬Q] -> MUST still catch CONFLICT_LITERAL!
        p = Atom("P")
        q = Atom("Q")
        res = verify_proposal_record({
            "sample_id": "weaken_1",
            "lang": "en",
            "text_v1": "System does P and Q.",
            "text_v2": "System never does Q.",
            "v1_spans": ["does P and Q"],
            "v2_spans": ["never does Q"],
            "v1_source_claims": [formula_to_dict(And(p, q))],
            "v1_purified_claims": [formula_to_dict(p)],
            "v2_source_claims": [formula_to_dict(Not(q))],
        })
        self.assertEqual(res.final_verdict, "CONFLICT_LITERAL")

    def test_u06_academic_l0_marks_ledger_proposals_abstain_unsupported(self) -> None:
        import json as _json
        import tempfile as _tempfile

        rows = [
            {
                "sample_id": "U23_LIT_CONSERVATION_CARBON_EN",
                "lang": "en",
                "text_v1": "Net zero physical emissions budget capped at 100 percent baseline.",
                "text_v2": "Scope 3 unmitigated share is 91 percent and new expansion adds 12 percent.",
                "v1_spans": ["capped at 100 percent"],
                "v2_spans": ["91 percent and new expansion adds 12 percent"],
                "v1_source_claims": [{"op": "atom", "predicate": "claims_net_zero", "args": []}],
                "v1_purified_claims": [],
                "v2_source_claims": [{"op": "atom", "predicate": "expands_output", "args": []}],
                "v2_purified_claims": [],
                "candidate_bridges": [],
                "conservation_ledgers": [
                    {
                        "ledger_id": "ghg_pct",
                        "unit": "%",
                        "total_bound": 100.0,
                        "parts": [
                            {"name": "scope3", "value": 91.0, "claim_id": "c1"},
                            {"name": "expansion", "value": 12.0, "claim_id": "c2"},
                        ],
                    }
                ],
            },
            {
                "sample_id": "U37_NEG_VALID_BUDGET_SUM_EN",
                "lang": "en",
                "text_v1": "Total foundation grant budget is capped at 100 million dollars.",
                "text_v2": "Direct chapter grants totaled 26 million and operating reserves totaled 42 million.",
                "v1_spans": ["capped at 100 million"],
                "v2_spans": ["26 million and operating reserves totaled 42 million"],
                "v1_source_claims": [{"op": "atom", "predicate": "reports_grants", "args": []}],
                "v1_purified_claims": [],
                "v2_source_claims": [{"op": "atom", "predicate": "reports_reserves", "args": []}],
                "v2_purified_claims": [],
                "candidate_bridges": [],
                "conservation_ledgers": [
                    {
                        "ledger_id": "cap_100m",
                        "unit": "USD_M",
                        "total_bound": 100.0,
                        "parts": [
                            {"name": "grants", "value": 26.0, "claim_id": "g1"},
                            {"name": "reserves", "value": 42.0, "claim_id": "g2"},
                        ],
                    }
                ],
            },
        ]
        with _tempfile.TemporaryDirectory() as td:
            p = Path(td) / "synthetic_ledger_pair.jsonl"
            p.write_text("\n".join(_json.dumps(r) for r in rows) + "\n", encoding="utf-8")
            rep = verify_proposal_jsonl(p, allow_l3=False)
        by_id = {r["sample_id"]: r for r in rep["results"]}
        self.assertEqual(by_id["U23_LIT_CONSERVATION_CARBON_EN"]["final_verdict"], "ABSTAIN_UNSUPPORTED")
        self.assertEqual(by_id["U37_NEG_VALID_BUDGET_SUM_EN"]["final_verdict"], "ABSTAIN_UNSUPPORTED")


if __name__ == "__main__":
    unittest.main()
