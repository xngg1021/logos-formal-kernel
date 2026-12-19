# -*- coding: utf-8 -*-
"""TDD Suite for Logos v0.6.0 Formal Philosophy Kernel Upgrades.

Built strictly via Vertical Tracer Bullets (RED -> Verify Fail -> Minimal GREEN -> Verify Pass):
- Bullet 1: Hansson (1969) Preference-Ranked Dyadic Conditional Obligation `CondObl(consequent, condition)`
  resolving Chisholm's Contrary-to-Duty Paradox, Prior's Good Samaritan Paradox, and Ross Free-Choice checks.
"""
from __future__ import annotations

import unittest

from logos_engine import (
    And,
    Atom,
    CondObl,
    Const,
    DefeasibleConstraint,
    DefeasibleTheoryReport,
    Implies,
    InfiniteModelWitness,
    Knows,
    ModalKind,
    ModalOp,
    Not,
    Or,
    QueryVerdict,
    Var,
    Exists,
    ForAll,
    check_consistency,
    check_entailment,
    evaluate_defeasible_theory,
    extract_minimal_unsat_core,
    verify_countermodel_well_formed,
)
from logos_engine.json_ast import (
    countermodel_from_dict,
    countermodel_to_dict,
    formula_from_dict,
    formula_to_dict,
)
from logos_engine.l0_calculus import eval_in_model


class TestBullet1HanssonDyadicDeonticLogic(unittest.TestCase):
    def test_tb1_chisholm_contrary_to_duty_4_premises_consistent_with_ranked_model(self) -> None:
        go = Atom("go_help_neighbor")
        tell = Atom("tell_neighbor_coming")
        top = Or(go, Not(go))

        # Chisholm (1963) 4 premises encoded with Hansson dyadic conditional obligations:
        # 1. O(go | T)          -- Primarily, he ought to go help his neighbor.
        # 2. O(tell | go)       -- Given that he goes, he ought to tell them he is coming.
        # 3. O(~tell | ~go)     -- Given that he does NOT go (CTD!), he ought NOT tell them.
        # 4. ~go                -- Factually, he does not go.
        premises = [
            CondObl(go, top),
            CondObl(tell, go),
            CondObl(Not(tell), Not(go)),
            Not(go),
        ]
        rec = check_consistency(premises)
        self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT)
        self.assertIsNotNone(rec.countermodel)
        assert rec.countermodel is not None
        ok, msg = verify_countermodel_well_formed(rec.countermodel)
        self.assertTrue(ok, msg)
        self.assertIsNotNone(rec.countermodel.world_ranks)
        for fm in premises:
            self.assertTrue(eval_in_model(rec.countermodel, rec.countermodel.root_world, fm))

        # Round-trip JSON serialization for both CondObl AST and ranked Countermodel
        for fm in premises:
            self.assertEqual(formula_from_dict(formula_to_dict(fm)), fm)
        cm_rt = countermodel_from_dict(countermodel_to_dict(rec.countermodel))
        self.assertEqual(cm_rt.world_ranks, rec.countermodel.world_ranks)
        for fm in premises:
            self.assertTrue(eval_in_model(cm_rt, cm_rt.root_world, fm))

    def test_tb1_good_samaritan_blocked_and_ross_free_choice_permission_blocked(self) -> None:
        help_v = Atom("help_robbed_victim")
        robbed = Atom("victim_is_robbed")
        top = Or(robbed, Not(robbed))

        # Prior's Good Samaritan: victim WAS robbed, helping logically requires having been robbed,
        # and given that the victim was robbed one ought to help: O(help | robbed).
        # Must NOT entail unconditional O(robbed | T)!
        rec_gs = check_entailment(
            [
                robbed,
                ModalOp(ModalKind.EPISTEMIC_NECESSARY, Implies(help_v, robbed)),
                CondObl(help_v, robbed),
                CondObl(Not(robbed), top),
            ],
            CondObl(robbed, top),
        )
        self.assertEqual(rec_gs.verdict, QueryVerdict.REFUTED)

        # Even without O(~robbed | T), O(robbed | T) is NOT entailed by robbed + □(help -> robbed) + O(help | robbed)
        rec_gs_open = check_entailment(
            [
                robbed,
                ModalOp(ModalKind.EPISTEMIC_NECESSARY, Implies(help_v, robbed)),
                CondObl(help_v, robbed),
            ],
            CondObl(robbed, top),
        )
        self.assertEqual(rec_gs_open.verdict, QueryVerdict.NOT_ENTAILED)

        # Ross Free-Choice check: O(mail | T) does NOT entail Permitted(burn) (i.e. ~O(~burn | T))!
        mail = Atom("mail_letter")
        burn = Atom("burn_letter")
        top_m = Or(mail, Not(mail))
        free_choice_burn = Not(CondObl(Not(burn), top_m))
        rec_ross_fc = check_entailment([CondObl(mail, top_m)], free_choice_burn)
        self.assertEqual(rec_ross_fc.verdict, QueryVerdict.NOT_ENTAILED)

    def test_tb1_dyadic_dsdl3_soundness_laws_unsat_and_lle_and_rational_monotonicity(self) -> None:
        a = Atom("a")
        b = Atom("b")
        c = Atom("c")
        # 1. Conflicting conditional obligations under realized/possible condition -> INCONSISTENT
        r_clash = check_consistency([
            CondObl(a, c),
            CondObl(Not(a), c),
            ModalOp(ModalKind.EPISTEMIC_POSSIBLE, c),
        ])
        self.assertEqual(r_clash.verdict, QueryVerdict.INCONSISTENT)

        # 2. Vacuous impossible condition is CONSISTENT in Hansson semantics: O(a | c & ~c) & O(~a | c & ~c)
        imp_cond = And(c, Not(c))
        r_vac = check_consistency([CondObl(a, imp_cond), CondObl(Not(a), imp_cond)])
        self.assertEqual(r_vac.verdict, QueryVerdict.CONSISTENT)

        # 3. Left Logical Equivalence (LLE): O(a | b & c) |- O(a | c & b)
        r_lle = check_entailment([CondObl(a, And(b, c))], CondObl(a, And(c, b)))
        self.assertEqual(r_lle.verdict, QueryVerdict.ENTAILED)

        # 4. Rational Monotonicity (Total Preorder Law): O(c | a) & ~O(~b | a) |- O(c | a & b)
        r_rm = check_entailment(
            [CondObl(c, a), Not(CondObl(Not(b), a))],
            CondObl(c, And(a, b)),
        )
        self.assertEqual(r_rm.verdict, QueryVerdict.ENTAILED)


class TestBullet2VariableDomainsMultiAgentAndModalSystems(unittest.TestCase):
    def test_tb2_barcan_formula_entailed_in_constant_domain_but_refuted_by_variable_domain_model(self) -> None:
        xs = Var("x", "Suspect")
        barcan = Implies(
            ModalOp(ModalKind.EPISTEMIC_POSSIBLE, Exists("x", "Suspect", Atom("Spy", (xs,)))),
            Exists("x", "Suspect", ModalOp(ModalKind.EPISTEMIC_POSSIBLE, Atom("Spy", (xs,)))),
        )
        # Constant domain (default): Barcan formula holds
        r_const = check_entailment([], barcan, domain_mode="constant")
        self.assertEqual(r_const.verdict, QueryVerdict.ENTAILED)

        # Variable domain (Kripke 1963): Barcan formula is NOT entailed; yields verified variable-domain countermodel
        r_var = check_entailment([], barcan, domain_mode="variable")
        self.assertEqual(r_var.verdict, QueryVerdict.NOT_ENTAILED)
        self.assertIsNotNone(r_var.countermodel)
        assert r_var.countermodel is not None
        ok, msg = verify_countermodel_well_formed(r_var.countermodel)
        self.assertTrue(ok, msg)
        self.assertIsNotNone(r_var.countermodel.world_domains)
        self.assertFalse(eval_in_model(r_var.countermodel, r_var.countermodel.root_world, barcan))

        # JSON round-trip preserves world_domains
        cm_rt = countermodel_from_dict(countermodel_to_dict(r_var.countermodel))
        self.assertEqual(cm_rt.world_domains, r_var.countermodel.world_domains)
        self.assertFalse(eval_in_model(cm_rt, cm_rt.root_world, barcan))

    def test_tb2_godel_ontological_step_switches_between_T_S4_and_S5_frames(self) -> None:
        g = Atom("PerfectBeingExists")
        prem = [ModalOp(ModalKind.EPISTEMIC_POSSIBLE, ModalOp(ModalKind.EPISTEMIC_NECESSARY, g))]
        target = ModalOp(ModalKind.EPISTEMIC_NECESSARY, g)

        # Under T and S4, ◇□G does NOT entail □G
        r_t = check_entailment(prem, target, epistemic_system="T")
        r_s4 = check_entailment(prem, target, epistemic_system="S4")
        self.assertEqual(r_t.verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(r_s4.verdict, QueryVerdict.NOT_ENTAILED)

        # Under S5 (symmetric + transitive equivalence relation), ◇□G DOES entail □G!
        r_s5 = check_entailment(prem, target, epistemic_system="S5")
        self.assertEqual(r_s5.verdict, QueryVerdict.ENTAILED)

        # S4 positive introspection □G -> □□G holds in S4 & S5, but fails in T!
        pos_intro_prem = [ModalOp(ModalKind.EPISTEMIC_NECESSARY, g)]
        pos_intro_conc = ModalOp(ModalKind.EPISTEMIC_NECESSARY, ModalOp(ModalKind.EPISTEMIC_NECESSARY, g))
        self.assertEqual(check_entailment(pos_intro_prem, pos_intro_conc, epistemic_system="T").verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(check_entailment(pos_intro_prem, pos_intro_conc, epistemic_system="S4").verdict, QueryVerdict.ENTAILED)

    def test_tb2_multi_agent_knows_solves_muddy_children_round0_vs_round1(self) -> None:
        ma = Atom("muddy_alice")
        mb = Atom("muddy_bob")

        # Observation axioms: Alice sees Bob's forehead; Bob sees Alice's forehead
        obs = [
            ma,
            mb,
            Implies(mb, Knows("alice", mb)),
            Implies(Not(mb), Knows("alice", Not(mb))),
            Implies(ma, Knows("bob", ma)),
            Implies(Not(ma), Knows("bob", Not(ma))),
            Knows("alice", Or(ma, mb)),
            Knows("bob", Or(ma, mb)),
        ]
        # Round 0 (before Bob speaks): Alice does NOT yet know she is muddy!
        r_round0 = check_entailment(obs, Knows("alice", ma), epistemic_system="S5")
        self.assertEqual(r_round0.verdict, QueryVerdict.NOT_ENTAILED)
        assert r_round0.countermodel is not None
        ok, msg = verify_countermodel_well_formed(r_round0.countermodel, epistemic_system="S5")
        self.assertTrue(ok, msg)

        # Round 1: Alice knows Bob's observation law, knows Bob knows (ma v mb), and hears Bob doesn't know mb!
        round1_extra = [
            Knows("alice", Implies(Not(ma), Knows("bob", Not(ma)))),
            Knows("alice", Knows("bob", Or(ma, mb))),
            Knows("alice", Not(Knows("bob", mb))),
        ]
        r_round1 = check_entailment(obs + round1_extra, Knows("alice", ma), epistemic_system="S5")
        self.assertEqual(r_round1.verdict, QueryVerdict.ENTAILED)

        # JSON codec round-trip for Knows
        for fm in round1_extra:
            self.assertEqual(formula_from_dict(formula_to_dict(fm)), fm)


class TestBullet3StratifiedDefeasibleAndSupervaluationistSolver(unittest.TestCase):
    def test_tb3_kyburg_lottery_paradox_avoids_explosion_and_preserves_symmetric_extensions(self) -> None:
        t1, t2, t3 = Atom("win_1"), Atom("win_2"), Atom("win_3")
        exactly_one = And(
            Or(t1, Or(t2, t3)),
            And(Not(And(t1, t2)), And(Not(And(t1, t3)), Not(And(t2, t3)))),
        )
        rules = [
            DefeasibleConstraint("hard_draw", exactly_one, stratum=0),
            DefeasibleConstraint("d1", Not(t1), stratum=1),
            DefeasibleConstraint("d2", Not(t2), stratum=1),
            DefeasibleConstraint("d3", Not(t3), stratum=1),
        ]
        # Single ticket ~t1 is contingent across the 3 symmetric preferred extensions
        rep_single: DefeasibleTheoryReport = evaluate_defeasible_theory(rules, query=Not(t1))
        self.assertEqual(rep_single.hard_core_status, "CONSISTENT")
        self.assertEqual(len(rep_single.preferred_extensions), 3)
        self.assertEqual(rep_single.skeptical_verdict, QueryVerdict.AMBIGUOUS_CONTINGENT)
        self.assertTrue(rep_single.credulously_entailed)

        # "At least two tickets lose" holds skeptically across ALL 3 preferred extensions!
        at_least_two_lose = Or(
            And(Not(t1), Not(t2)),
            Or(And(Not(t1), Not(t3)), And(Not(t2), Not(t3))),
        )
        rep_skep = evaluate_defeasible_theory(rules, query=at_least_two_lose)
        self.assertEqual(rep_skep.skeptical_verdict, QueryVerdict.ENTAILED)

    def test_tb3_sorites_vagueness_supervaluation_and_sartre_dilemma_non_explosion(self) -> None:
        # 1. Sorites heap chain: 0 is not heap, 4 is heap, 4 defeasible tolerance steps
        h = [Atom(f"heap_{i}") for i in range(5)]
        sorites_rules = [
            DefeasibleConstraint("hard_0", Not(h[0]), stratum=0),
            DefeasibleConstraint("hard_4", h[4], stratum=0),
            DefeasibleConstraint("tol_0", Implies(Not(h[0]), Not(h[1])), stratum=1),
            DefeasibleConstraint("tol_1", Implies(Not(h[1]), Not(h[2])), stratum=1),
            DefeasibleConstraint("tol_2", Implies(Not(h[2]), Not(h[3])), stratum=1),
            DefeasibleConstraint("tol_3", Implies(Not(h[3]), Not(h[4])), stratum=1),
        ]
        rep_border = evaluate_defeasible_theory(sorites_rules, query=h[2])
        self.assertEqual(rep_border.hard_core_status, "CONSISTENT")
        self.assertEqual(len(rep_border.preferred_extensions), 4)
        self.assertEqual(rep_border.skeptical_verdict, QueryVerdict.AMBIGUOUS_CONTINGENT)

        # 2. Sartre's dilemma: conflicting equal-rank obligations yield 2 extensions and skeptically entail O(stay v depart)
        stay, depart = Atom("stay_with_mother"), Atom("join_resistance")
        sartre_rules = [
            DefeasibleConstraint("hard_incompat", ModalOp(ModalKind.DEONTIC_OBLIGATORY, Not(And(stay, depart))), stratum=0),
            DefeasibleConstraint("duty_filial", ModalOp(ModalKind.DEONTIC_OBLIGATORY, stay), stratum=1),
            DefeasibleConstraint("duty_civic", ModalOp(ModalKind.DEONTIC_OBLIGATORY, depart), stratum=1),
        ]
        rep_sartre = evaluate_defeasible_theory(
            sartre_rules,
            query=ModalOp(ModalKind.DEONTIC_OBLIGATORY, Or(stay, depart)),
        )
        self.assertEqual(len(rep_sartre.preferred_extensions), 2)
        self.assertEqual(rep_sartre.skeptical_verdict, QueryVerdict.ENTAILED)


class TestBullet4MinimalUnsatCoreAndInfiniteContinuumWitness(unittest.TestCase):
    def test_tb4_extract_minimal_unsat_core_strips_irrelevant_noise_premises(self) -> None:
        x = Var("x", "Ship")
        orig = Const("theseus_orig", "Ship")
        patched = Const("theseus_patched", "Ship")
        reassembled = Const("theseus_reassembled", "Ship")
        s1, s2, s3 = Var("s1", "Ship"), Var("s2", "Ship"), Var("s3", "Ship")

        premises = [
            Atom("FloatsInHarbor", (orig,)),                                      # 0: noise
            Atom("SameShip", (orig, patched)),                                    # 1: core
            Atom("PaintedBlue", (patched,)),                                      # 2: noise
            Atom("SameShip", (orig, reassembled)),                                # 3: core
            Not(Atom("SameShip", (patched, reassembled))),                        # 4: core
            ForAll("x", "Ship", Or(Atom("Wooden", (x,)), Not(Atom("Wooden", (x,))))),  # 5: noise
            ForAll("s1", "Ship", ForAll("s2", "Ship",
                Implies(Atom("SameShip", (s1, s2)), Atom("SameShip", (s2, s1))))),     # 6: core (symmetry)
            ForAll("s1", "Ship", ForAll("s2", "Ship", ForAll("s3", "Ship",
                Implies(And(Atom("SameShip", (s1, s2)), Atom("SameShip", (s2, s3))), Atom("SameShip", (s1, s3)))))),  # 7: core (transitivity)
        ]
        core = extract_minimal_unsat_core(premises)
        self.assertEqual(core, (1, 3, 4, 6, 7))
        # Every proper subset removing 1 element from `core` is CONSISTENT
        assert core is not None
        for drop in core:
            reduced = [premises[i] for i in core if i != drop]
            self.assertEqual(check_consistency(reduced).verdict, QueryVerdict.CONSISTENT)

        # Consistent premise set returns None
        self.assertIsNone(extract_minimal_unsat_core([premises[0], premises[2]]))

    def test_tb4_zeno_dense_unbounded_continuum_verified_consistent_via_rational_ultrahomogeneity(self) -> None:
        u, v, w = Var("u", "Instant"), Var("v", "Instant"), Var("w", "Instant")
        # Unbounded strict order + Zeno infinite bisection density (NO finite model exists!)
        zeno_axioms = [
            ForAll("u", "Instant", Exists("v", "Instant", Atom("before", (u, v)))),
            ForAll("u", "Instant", Exists("v", "Instant", Atom("before", (v, u)))),
            ForAll("u", "Instant", Not(Atom("before", (u, u)))),
            ForAll("u", "Instant", ForAll("v", "Instant", ForAll("w", "Instant",
                Implies(And(Atom("before", (u, v)), Atom("before", (v, w))), Atom("before", (u, w)))
            ))),
            ForAll("u", "Instant", ForAll("v", "Instant",
                Implies(
                    Atom("before", (u, v)),
                    Exists("w", "Instant", And(Atom("before", (u, w)), Atom("before", (w, v)))),
                )
            )),
        ]
        # Bounded default remains UNDETERMINED; opt-in `allow_infinite_model=True` proves CONSISTENT over (Q, <)!
        self.assertEqual(check_consistency(zeno_axioms).verdict, QueryVerdict.UNDETERMINED)
        rec = check_consistency(zeno_axioms, allow_infinite_model=True)
        self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT)
        self.assertIsNone(rec.countermodel)  # Must NOT fake a finite model!
        self.assertIsInstance(rec.infinite_model, InfiniteModelWitness)
        assert rec.infinite_model is not None
        self.assertEqual(rec.infinite_model.carrier, "Q_dense_linear_order")
        self.assertEqual(rec.infinite_model.binary_relation, "before")

        # Contradictory cycle added to Zeno axioms MUST still be caught as INCONSISTENT!
        t0_c, t1_c = Const("t0", "Instant"), Const("t1", "Instant")
        rec_cycle = check_consistency(
            zeno_axioms + [Atom("before", (t0_c, t1_c)), Atom("before", (t1_c, t0_c))],
            allow_infinite_model=True,
        )
        self.assertEqual(rec_cycle.verdict, QueryVerdict.INCONSISTENT)

        # Subtle metatheoretic soundness check: unbounded strict order WITHOUT density does NOT entail density!
        # Must return UNDETERMINED (never falsely ENTAILED!), because (Q, <) satisfies density rather than ~density.
        strict_unbounded = zeno_axioms[:4]
        density = zeno_axioms[4]
        rec_ent = check_entailment(strict_unbounded, density, allow_infinite_model=True)
        self.assertNotEqual(rec_ent.verdict, QueryVerdict.ENTAILED)


if __name__ == "__main__":
    unittest.main()
