# -*- coding: utf-8 -*-
"""Strict positive regression suite converting ALL 38 blind-review cases + 4,608
bounded exhaustive oracle checks into verified v0.2 correctness assertions."""
from __future__ import annotations

import itertools
import math
import unittest

from logos_engine import (
    AmbiguousClaim,
    And,
    Atom,
    Const,
    Exists,
    ForAll,
    Implies,
    ModalKind,
    ModalOp,
    Not,
    ParseStatus,
    QueryVerdict,
    Says,
    Var,
    check_conservative_purification,
    check_consistency,
    check_entailment,
)
from logos_engine.l1_evaporator import EventFrame, PredicateValency, RoleStatus, compile_event_frame
from logos_engine.l2_fallacy import ProvenanceTag, StepNode, audit_argument_graph
from logos_engine.l3_ledger import (
    ConservationPart,
    DimensionalConservationLedger,
    LedgerClaim,
    LogosSQLiteLedger,
    TemporalConstraint,
    is_temporal_satisfiable,
    solve_dung_grounded_extension,
)
from logos_engine.l4_typology import (
    ClauseNegationPattern,
    compile_east_asian_bare_noun_subject,
    compile_negated_construction,
    compile_subjunctive_conditional,
)


class TestBlindReviewFrontendAndEngine1_22Cases(unittest.TestCase):
    """Covers all 22 cases (F01..F04, G01..G05, I01..I10, CTRL01..CTRL03) + Section 2 scope cases."""

    def setUp(self) -> None:
        self.alice = Const("alice", "Person")
        self.bob = Const("bob", "Person")
        self.P_alice = Atom("P", (self.alice,))

    # ---- F01..F04: Negation, Ellipsis, Unknown Lang, Modal Scope ----
    def test_F01_turkish_licensed_negative_concord_is_single_negation(self) -> None:
        # Hiçbir öğrenci toplantıya gelmedi -> ¬∃x:Student. came(x)
        x = Var("x", "Student")
        res = compile_negated_construction(
            "tr",
            ClauseNegationPattern.LICENSED_NEG_CONCORD,
            Exists("x", "Student", Atom("came_to_meeting", (x,))),
        )
        self.assertEqual(res.parse_status, ParseStatus.RESOLVED)
        self.assertIsInstance(res.readings[0], Not)
        # Must refute `came_to_meeting(s1)`!
        s1 = Const("s1", "Student")
        ent = check_entailment(res.readings, Atom("came_to_meeting", (s1,)))
        self.assertEqual(ent.verdict, QueryVerdict.REFUTED)

    def test_F02_russian_elliptical_fragment_requires_or_uses_context(self) -> None:
        # Without question context -> NEEDS_CONTEXT (never silently POS!)
        raw = compile_negated_construction(
            "ru",
            ClauseNegationPattern.ELLIPTICAL_FRAGMENT_NWORD,
            Atom("placeholder"),
            question_predicate_context=None,
        )
        self.assertEqual(raw.parse_status, ParseStatus.NEEDS_CONTEXT)

        # With question `Кто пришёл?` -> ¬∃x:Person. came(x)
        resolved = compile_negated_construction(
            "ru",
            ClauseNegationPattern.ELLIPTICAL_FRAGMENT_NWORD,
            Atom("placeholder"),
            question_predicate_context=("Person", "came"),
        )
        self.assertEqual(resolved.parse_status, ParseStatus.RESOLVED)
        self.assertEqual(
            check_entailment(resolved.readings, Atom("came", (self.alice,))).verdict,
            QueryVerdict.REFUTED,
        )

    def test_F03_unknown_language_rejected_as_unsupported(self) -> None:
        res = compile_negated_construction("unlisted_lang", ClauseNegationPattern.LICENSED_NEG_CONCORD, self.P_alice)
        self.assertEqual(res.parse_status, ParseStatus.UNSUPPORTED)
        self.assertEqual(res.readings, ())

    def test_F04_modal_double_negation_retains_scope_and_does_not_entail_actual(self) -> None:
        # ¬□¬Leave(alice)  <=>  ◇Leave(alice), which MUST NOT entail Leave(alice)!
        leave_a = Atom("leave", (self.alice,))
        not_nec_not = Not(ModalOp(ModalKind.EPISTEMIC_NECESSARY, Not(leave_a)))
        poss_leave = ModalOp(ModalKind.EPISTEMIC_POSSIBLE, leave_a)
        # Equivalent to ◇Leave(alice)
        self.assertEqual(check_entailment([not_nec_not], poss_leave).verdict, QueryVerdict.ENTAILED)
        # Does NOT entail actual Leave(alice)!
        rec = check_entailment([not_nec_not], leave_a)
        self.assertEqual(rec.verdict, QueryVerdict.NOT_ENTAILED)
        self.assertIsNotNone(rec.countermodel)

    # ---- G01..G05: Conservative Purification & Valency Gate ----
    def test_G01_G02_G03_conservative_purification_catches_silent_tampering(self) -> None:
        # G01: Bob approved -> Alice approved
        ok1, cm1, _ = check_conservative_purification(
            [Atom("approved", (self.bob,))],
            [Atom("approved", (self.alice,))],
        )
        self.assertFalse(ok1)
        self.assertIsNotNone(cm1)

        # G02: Some swans are white -> All swans are white
        sx = Var("x", "Swan")
        ok2, cm2, _ = check_conservative_purification(
            [Exists("x", "Swan", Atom("white", (sx,)))],
            [ForAll("x", "Swan", Atom("white", (sx,)))],
        )
        self.assertFalse(ok2)
        self.assertIsNotNone(cm2)

        # G03: Alice may leave -> Alice actually leaves
        ok3, cm3, _ = check_conservative_purification(
            [ModalOp(ModalKind.EPISTEMIC_POSSIBLE, Atom("leave", (self.alice,)))],
            [Atom("leave", (self.alice,))],
        )
        self.assertFalse(ok3)
        self.assertIsNotNone(cm3)

    def test_G04_weather_and_unaccusative_do_not_fabricate_agent(self) -> None:
        st_rain, fm_rain, inq_rain = compile_event_frame(EventFrame(
            frame_id="rain_01",
            predicate="rain",
            valency=PredicateValency.ZERO_VALENT_WEATHER,
            agent_status=RoleStatus.NOT_APPLICABLE,
        ))
        self.assertEqual(st_rain, ParseStatus.RESOLVED)
        self.assertEqual(fm_rain, Atom("rain", ()))
        self.assertIsNone(inq_rain)

        st_glass, fm_glass, inq_glass = compile_event_frame(EventFrame(
            frame_id="glass_01",
            predicate="shatter",
            valency=PredicateValency.UNACCUSATIVE_STATE,
            agent_status=RoleStatus.NOT_APPLICABLE,
            patient=Const("glass_1", "Object"),
        ))
        self.assertEqual(st_glass, ParseStatus.RESOLVED)
        self.assertIsNone(inq_glass)
        self.assertEqual(fm_glass, Atom("shatter", (Const("glass_1", "Object"),)))

    def test_G05_bare_noun_preserves_multi_readings_instead_of_bypassing_gate(self) -> None:
        bare = compile_east_asian_bare_noun_subject("c_bare", "zh", "Swan", "white")
        self.assertEqual(len(bare.readings), 3)
        # Cannot falsely overcommit bare noun to strict ForAll!
        sx = Var("x", "Swan")
        ok, _, _ = check_conservative_purification(
            bare.readings,
            [ForAll("x", "Swan", Atom("white", (sx,)))],
        )
        self.assertFalse(ok)

    # ---- I01..I10 & CTRL01..CTRL03: Genuine Proof & Abduction Checks ----
    def test_I01_to_I10_all_invalid_inferences_blocked_with_exact_reasons(self) -> None:
        prov = ProvenanceTag("assumed", "spk")
        dprov = ProvenanceTag("derived", "spk")

        # I01: P(alice) -> ¬P(alice) => REFUTED!
        r_i01 = audit_argument_graph({
            "c0": StepNode("c0", self.P_alice, prov),
            "i": StepNode("i", Not(self.P_alice), dprov, premise_ids=("c0",)),
        })
        self.assertEqual(r_i01.verdict, QueryVerdict.REFUTED)
        self.assertEqual(r_i01.diagnostics[0].code, "E07_SELF_REFUTING_INFERENCE")

        # I02: P(alice) -> P(bob) => NOT ENTAILED / NEEDS_ASSUMPTION + countermodel!
        r_i02 = audit_argument_graph({
            "c0": StepNode("c0", self.P_alice, prov),
            "i": StepNode("i", Atom("P", (self.bob,)), dprov, premise_ids=("c0",)),
        })
        self.assertNotEqual(r_i02.verdict, QueryVerdict.ENTAILED)
        self.assertIsNotNone(r_i02.diagnostics[0].countermodel)

        # I03: loves(alice, bob) -> loves(bob, alice) => blocked!
        r_i03 = audit_argument_graph({
            "c0": StepNode("c0", Atom("loves", (self.alice, self.bob)), prov),
            "i": StepNode("i", Atom("loves", (self.bob, self.alice)), dprov, premise_ids=("c0",)),
        })
        self.assertNotEqual(r_i03.verdict, QueryVerdict.ENTAILED)
        self.assertIsNotNone(r_i03.diagnostics[0].countermodel)

        # I04: ◇P -> □P => blocked with 2-world Kripke countermodel!
        r_i04 = audit_argument_graph({
            "c0": StepNode("c0", ModalOp(ModalKind.EPISTEMIC_POSSIBLE, self.P_alice), prov),
            "i": StepNode("i", ModalOp(ModalKind.EPISTEMIC_NECESSARY, self.P_alice), dprov, premise_ids=("c0",)),
        })
        self.assertNotEqual(r_i04.verdict, QueryVerdict.ENTAILED)
        self.assertIsNotNone(r_i04.diagnostics[0].countermodel)

        # I05: Dangling rule_ids=('NONEXISTENT_RULE',) => INVALID_INPUT (E00_UNBOUND_RULE)!
        sx = Var("x", "Swan")
        r_i05 = audit_argument_graph({
            "c0": StepNode("c0", Exists("x", "Swan", Atom("white", (sx,))), prov),
            "i": StepNode("i", ForAll("x", "Swan", Atom("flies", (sx,))), dprov, premise_ids=("c0",), rule_ids=("NONEXISTENT_RULE",)),
        })
        self.assertEqual(r_i05.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(r_i05.diagnostics[0].code, "E00_UNBOUND_RULE")

        # I06: Some swans white + All swans birds -> All swans white => blocked with 2-swan countermodel!
        r_i06 = audit_argument_graph({
            "c0": StepNode("c0", Exists("x", "Swan", Atom("white", (sx,))), prov),
            "c1": StepNode("c1", ForAll("x", "Swan", Atom("bird", (sx,))), prov),
            "i": StepNode("i", ForAll("x", "Swan", Atom("white", (sx,))), dprov, premise_ids=("c0", "c1")),
        })
        self.assertNotEqual(r_i06.verdict, QueryVerdict.ENTAILED)
        self.assertIsNotNone(r_i06.diagnostics[0].countermodel)

        # I07: Derived step claiming verified_receipt_id => E04_PROVENANCE_FABRICATION!
        r_i07 = audit_argument_graph({
            "c0": StepNode("c0", self.P_alice, ProvenanceTag("reported", "rumor")),
            "i": StepNode("i", self.P_alice, ProvenanceTag("derived", "spk", verified_receipt_id="FAKE_REC"), premise_ids=("c0",)),
        })
        self.assertEqual(r_i07.verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(r_i07.diagnostics[0].code, "E04_PROVENANCE_FABRICATION")

        # I08: P(alice) -> Q(alice) => NEEDS_ASSUMPTION (NEVER ENTAILED!)
        r_i08 = audit_argument_graph({
            "c0": StepNode("c0", self.P_alice, prov),
            "i": StepNode("i", Atom("Q", (self.alice,)), dprov, premise_ids=("c0",)),
        })
        self.assertEqual(r_i08.verdict, QueryVerdict.NEEDS_ASSUMPTION)

        # I09: No premises -> P(alice) => NEEDS_ASSUMPTION (NEVER ENTAILED!)
        r_i09 = audit_argument_graph({
            "i": StepNode("i", self.P_alice, dprov, premise_ids=()),
        })
        self.assertEqual(r_i09.verdict, QueryVerdict.NEEDS_ASSUMPTION)
        self.assertEqual(r_i09.diagnostics[0].code, "E08_UNSUPPORTED_ZERO_PREMISE_CLAIM")

        # I10: transfer(alice, bob) -> owns(bob, alice) => candidate bridge preserves BOTH arguments!
        r_i10 = audit_argument_graph({
            "c0": StepNode("c0", Atom("transfer", (self.alice, self.bob)), prov),
            "i": StepNode("i", Atom("owns", (self.bob, self.alice)), dprov, premise_ids=("c0",)),
        })
        bridge_str = str(r_i10.diagnostics[0].candidate_bridge)
        self.assertIn("transfer(alice, bob)", bridge_str)
        self.assertIn("owns(bob, alice)", bridge_str)

    def test_CTRL01_to_CTRL03_and_valid_modus_ponens_syllogism(self) -> None:
        prov = ProvenanceTag("observed", "spk")
        dprov = ProvenanceTag("derived", "spk")

        # CTRL01: P(alice) |- P(alice) => ENTAILED
        r1 = audit_argument_graph({
            "c0": StepNode("c0", self.P_alice, prov),
            "i": StepNode("i", self.P_alice, dprov, premise_ids=("c0",)),
        })
        self.assertEqual(r1.verdict, QueryVerdict.ENTAILED)

        # Valid Universal Syllogism: ∀x:Swan (white(x) -> bird(x)) & white(cygnus) |- bird(cygnus)
        sx = Var("x", "Swan")
        cyg = Const("cygnus", "Swan")
        r_syl = audit_argument_graph({
            "rule": StepNode("rule", ForAll("x", "Swan", Implies(Atom("white", (sx,)), Atom("bird", (sx,)))), prov),
            "fact": StepNode("fact", Atom("white", (cyg,)), prov),
            "i": StepNode("i", Atom("bird", (cyg,)), dprov, premise_ids=("fact",), rule_ids=("rule",)),
        })
        self.assertEqual(r_syl.verdict, QueryVerdict.ENTAILED)

        # CTRL03: Missing premise reference => INVALID_INPUT (E00_UNBOUND_PREMISE)
        r3 = audit_argument_graph({
            "i": StepNode("i", self.P_alice, dprov, premise_ids=("MISSING_PREMISE",)),
        })
        self.assertEqual(r3.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(r3.diagnostics[0].code, "E00_UNBOUND_PREMISE")

    def test_section2_scope_conditionals_attributions_and_anderson_subjunctive(self) -> None:
        # 1. Conditional If(Crash, Lose) neither entails Crash nor Lose
        crash = Atom("crash", (Const("sys"),))
        lose = Atom("lose", (Const("data"),))
        cond = Implies(crash, lose)
        self.assertEqual(check_entailment([cond], crash).verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(check_entailment([cond], lose).verdict, QueryVerdict.NOT_ENTAILED)

        # 2. Double quantifier scope: ∀x:Person ∃y:Book read(x,y)  |/=  ∃y:Book ∀x:Person read(x,y)
        px, by = Var("x", "Person"), Var("y", "Book")
        every_reads_some = ForAll("x", "Person", Exists("y", "Book", Atom("read", (px, by))))
        one_book_for_all = Exists("y", "Book", ForAll("x", "Person", Atom("read", (px, by))))
        rec_dq = check_entailment([every_reads_some], one_book_for_all)
        self.assertEqual(rec_dq.verdict, QueryVerdict.NOT_ENTAILED)
        self.assertIsNotNone(rec_dq.countermodel)
        # Converse DOES hold: ∃y ∀x read(x,y)  |=  ∀x ∃y read(x,y) !
        self.assertEqual(check_entailment([one_book_for_all], every_reads_some).verdict, QueryVerdict.ENTAILED)

        # 3. Deontic scope: ¬Permitted(Dance) vs Permitted(¬Dance)
        dance = Atom("dance", (self.alice,))
        forbidden = Not(ModalOp(ModalKind.DEONTIC_PERMITTED, dance))
        allowed_not = ModalOp(ModalKind.DEONTIC_PERMITTED, Not(dance))
        self.assertEqual(check_entailment([allowed_not], forbidden).verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(check_entailment([forbidden], allowed_not).verdict, QueryVerdict.ENTAILED)

        # 4. Nested attribution: Says(甲, ¬Says(乙, Changed(丙))) leaks neither Changed nor ¬Changed
        chg = Atom("changed_ledger", (Const("bing"),))
        nested = Says("jia", Not(Says("yi", chg)))
        self.assertEqual(check_entailment([nested], chg).verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(check_entailment([nested], Not(chg)).verdict, QueryVerdict.NOT_ENTAILED)

        # 5. von Fintel (1998) Anderson arsenic subjunctive stays consistent with taking arsenic!
        arsenic = Atom("took_arsenic", (self.bob,))
        symptoms = Atom("has_symptoms", (self.bob,))
        subj = compile_subjunctive_conditional(arsenic, symptoms)
        self.assertEqual(check_consistency([*subj.readings, symptoms, arsenic]).verdict, QueryVerdict.CONSISTENT)


class TestBlindReviewEngines2And3_16CasesAndExhaustiveOracles(unittest.TestCase):
    """Covers all 16 cases in `repro_engines23.py` + 4,096 temporal & 512 Dung exhaustive checks."""

    def test_E3_TIME_E3_EXISTS_E3_QUANTIFIER_IGNORED_E3_POSSIBLE_are_all_consistent(self) -> None:
        a = Const("A")
        x = Var("x", "GroupA")

        # E3_TIME: Monday on-duty, Tuesday NOT on-duty
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, Atom("on_duty", (a,), event_id="monday")))
        led.add_claim(LedgerClaim("c2", "S", 2, Not(Atom("on_duty", (a,), event_id="tuesday"))))
        self.assertEqual(led.audit().verdict, QueryVerdict.CONSISTENT)
        led.close()

        # E3_EXISTS: ∃x P(x) ∧ ∃x ¬P(x)
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, Exists("x", "GroupA", Atom("P", (x,)))))
        led.add_claim(LedgerClaim("c2", "S", 2, Exists("x", "GroupA", Not(Atom("P", (x,))))))
        self.assertEqual(led.audit().verdict, QueryVerdict.CONSISTENT)
        led.close()

        # E3_QUANTIFIER_IGNORED: ∃x P(x) ∧ ¬∀x P(x)
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, Exists("x", "GroupA", Atom("P", (x,)))))
        led.add_claim(LedgerClaim("c2", "S", 2, Not(ForAll("x", "GroupA", Atom("P", (x,))))))
        self.assertEqual(led.audit().verdict, QueryVerdict.CONSISTENT)
        led.close()

        # E3_POSSIBLE: ◇P ∧ ◇¬P
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, ModalOp(ModalKind.EPISTEMIC_POSSIBLE, Atom("P", (a,)))))
        led.add_claim(LedgerClaim("c2", "S", 2, ModalOp(ModalKind.EPISTEMIC_POSSIBLE, Not(Atom("P", (a,))))))
        self.assertEqual(led.audit().verdict, QueryVerdict.CONSISTENT)
        led.close()

    def test_E3_retraction_permissions_and_E2_stale_retraction_unified_view(self) -> None:
        p = Atom("P", (Const("A"),))

        # E3_CROSS_SPEAKER_RETRACTION rejected!
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, p))
        led.add_claim(LedgerClaim("c2", "S", 2, Not(p)))
        led.add_claim(LedgerClaim("x", "Other", 3, Atom("Q"), replaces_claim_id="c1"))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(rep.diagnostics[0].code, "L3_E03_CROSS_SPEAKER_RETRACTION")
        led.close()

        # E3_BACKWARDS_RETRACTION rejected!
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("x", "S", 0, Atom("Q"), replaces_claim_id="c1"))
        led.add_claim(LedgerClaim("c1", "S", 10, p))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(rep.diagnostics[0].code, "L3_E04_BACKWARDS_RETRACTION_ORDER")
        led.close()

        # E3_SELF_RETRACTION rejected!
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, p, replaces_claim_id="c1"))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(rep.diagnostics[0].code, "L3_E01_SELF_RETRACTION")
        led.close()

        # E2_STALE_RETRACTION: c1 retracted validly by S in c3 -> c1's temporal edge `a < b` exits active view!
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "S", 1, Atom("Earlier")))
        led.add_claim(LedgerClaim("c2", "S", 2, Atom("Later")))
        led.add_claim(LedgerClaim("c3", "S", 3, Atom("Corrected"), replaces_claim_id="c1"))
        led.add_temporal(TemporalConstraint("a", "<", "b", "c1"))
        led.add_temporal(TemporalConstraint("b", "<", "a", "c2"))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.RESOLVED)
        self.assertEqual(rep.verdict, QueryVerdict.CONSISTENT)
        self.assertEqual(rep.retracted_claim_ids, ("c1",))
        led.close()

    def test_E2_invalid_kind_nan_negative_epsilon_and_subset_minimal_cores(self) -> None:
        # E2_INVALID_KIND (`<=`) -> UNSUPPORTED!
        led = LogosSQLiteLedger(":memory:")
        led.add_temporal(TemporalConstraint("a", "<", "b", "c1"))
        led.add_temporal(TemporalConstraint("b", "<=", "a", "c2"))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.UNSUPPORTED)
        self.assertEqual(rep.diagnostics[0].code, "L3_E05_UNSUPPORTED_TEMPORAL_KIND")
        led.close()

        # E2_NAN -> INVALID_INPUT!
        led = LogosSQLiteLedger(":memory:")
        led.add_conservation(DimensionalConservationLedger(
            "cash", "USD", 100.0, "b0",
            (ConservationPart("x", math.nan, "c1"), ConservationPart("y", 200.0, "c2")),
        ))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(rep.diagnostics[0].code, "L3_E06_NONFINITE_NUMBER")
        led.close()

        # E2_NEGATIVE_PART on non-negative headcount -> INVALID_INPUT!
        led = LogosSQLiteLedger(":memory:")
        led.add_conservation(DimensionalConservationLedger(
            "people", "person", 100.0, "b0",
            (ConservationPart("x", 120.0, "c1"), ConservationPart("y", -30.0, "c2")),
            allow_negative=False,
        ))
        rep = led.audit()
        self.assertEqual(rep.parse_status, ParseStatus.INVALID_INPUT)
        self.assertEqual(rep.diagnostics[0].code, "L3_E07_NEGATIVE_QUANTITY_FORBIDDEN")
        led.close()

        # E2_FIXED_EPSILON: bound 1e-10, part 2e-10 -> caught as overflow under exact default tolerance=0.0!
        led = LogosSQLiteLedger(":memory:")
        led.add_conservation(DimensionalConservationLedger(
            "exact", "mol", 1e-10, "b0",
            (ConservationPart("x", 2e-10, "c1"),),
        ))
        rep = led.audit()
        self.assertEqual(rep.verdict, QueryVerdict.INCONSISTENT)
        self.assertEqual(rep.diagnostics[0].code, "E05_CONSERVATION_OVERFLOW")
        led.close()

        # E2_NONMINIMAL_WITNESS: c1=101, c2=0 against bound b0=100 -> witness is ONLY ('b0', 'c1')!
        led = LogosSQLiteLedger(":memory:")
        led.add_conservation(DimensionalConservationLedger(
            "count", "items", 100.0, "b0",
            (ConservationPart("x", 101.0, "c1"), ConservationPart("y", 0.0, "c2")),
        ))
        rep = led.audit()
        self.assertEqual(rep.diagnostics[0].minimal_witness_ids, ("b0", "c1"))
        led.close()

        # E2_GROUPED_NONMINIMAL_CORE: s:{u<v}, a:{v<w, x<y}, b:{w<u, y<x} -> ONLY ('a', 'b'), NOT ('a', 'b', 's')!
        led = LogosSQLiteLedger(":memory:")
        for ev1, ev2, cid in [("u", "v", "s"), ("v", "w", "a"), ("w", "u", "b"), ("x", "y", "a"), ("y", "x", "b")]:
            led.add_temporal(TemporalConstraint(ev1, "<", ev2, cid))
        rep = led.audit()
        self.assertEqual(len(rep.diagnostics), 1)
        self.assertEqual(rep.diagnostics[0].minimal_witness_ids, ("a", "b"))
        led.close()

    def test_E3_unattested_grounded_and_receipt_policy_guard(self) -> None:
        # E3_UNATTESTED_GROUNDED: UnicornExists is Dung-acceptable in empty attack graph, NOT externally verified!
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "A", 1, Atom("UnicornExists")))
        rep = led.audit()
        self.assertEqual(rep.dung_grounded_ids, ("c1",))
        self.assertEqual(rep.externally_verified_ids, ())
        led.close()

        # E3_EVIDENTIAL_OVERRIDE: Default symmetric policy leaves unverified conflicting speaker claims both out of grounded;
        # Only explicit `verified_receipt_id` under `verified_receipt_priority` breaks symmetry!
        p = Atom("transfer_done", (Const("tx1"),))
        led = LogosSQLiteLedger(":memory:")
        led.add_claim(LedgerClaim("c1", "A", 1, p, verified_receipt_id=None))
        led.add_claim(LedgerClaim("c2", "B", 2, Not(p), verified_receipt_id=None))
        rep_sym = led.audit(defeat_policy="symmetric_conflict")
        self.assertEqual(rep_sym.dung_grounded_ids, ())
        led.close()

        led2 = LogosSQLiteLedger(":memory:")
        led2.add_claim(LedgerClaim("c1", "Bank", 1, p, verified_receipt_id="BANK_SHA_001"))
        led2.add_claim(LedgerClaim("c2", "Rumor", 2, Not(p), verified_receipt_id=None))
        rep_ver = led2.audit(defeat_policy="verified_receipt_priority")
        self.assertEqual(rep_ver.dung_grounded_ids, ("c1",))
        self.assertEqual(rep_ver.externally_verified_ids, ("c1",))
        led2.close()

    def test_exhaustive_4096_temporal_and_512_dung_oracles_zero_mismatch(self) -> None:
        # 1) 4,096 3-event `<` / `==` configurations
        events = ("a", "b", "c")
        possible_rels = [(a, "<", b) for a in events for b in events] + [
            (events[i], "==", events[j]) for i in range(3) for j in range(i + 1, 3)
        ]
        time_models = [dict(zip(events, vs)) for vs in itertools.product(range(3), repeat=3)]

        for mask in range(1 << len(possible_rels)):
            rs = [possible_rels[i] for i in range(len(possible_rels)) if (mask >> i) & 1]
            t_rels = [TemporalConstraint(a, k, b, f"r{i}") for i, (a, k, b) in enumerate(rs)]
            actual_sat = is_temporal_satisfiable(t_rels)
            expected_sat = any(
                all((m[a] < m[b] if k == "<" else m[a] == m[b]) for a, k, b in rs)
                for m in time_models
            )
            self.assertEqual(actual_sat, expected_sat, msg=f"Temporal mismatch at mask={mask}")

        # 2) 512 3-argument Dung attack graphs
        nodes = ("a", "b", "c")
        possible_attacks = list(itertools.product(nodes, repeat=2))
        subsets = [set(nodes[i] for i in range(3) if (mask >> i) & 1) for mask in range(8)]

        def oracle_grounded(attacks_seq):
            aset = set(attacks_seq)
            def defended(s, x):
                return all(any((c, b) in aset for c in s) for b in nodes if (b, x) in aset)
            complete = [
                s for s in subsets
                if not any(u in s and v in s for u, v in aset) and {x for x in nodes if defended(s, x)} == s
            ]
            return tuple(sorted(next(s for s in complete if all(s <= t for t in complete))))

        for mask in range(1 << len(possible_attacks)):
            ats = [possible_attacks[i] for i in range(len(possible_attacks)) if (mask >> i) & 1]
            actual = solve_dung_grounded_extension(nodes, ats)
            expected = oracle_grounded(ats)
            self.assertEqual(actual, expected, msg=f"Dung mismatch at mask={mask}")


if __name__ == "__main__":
    unittest.main()
