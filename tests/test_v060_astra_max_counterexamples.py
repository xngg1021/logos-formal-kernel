# -*- coding: utf-8 -*-
"""Regression suite for 15 adversarial modal, epistemic, defeasible, and dense-order counterexamples on Logos v0.6.0."""
from __future__ import annotations

from dataclasses import replace
import unittest

import logos_engine.l0_calculus as L
from logos_engine import (
    And,
    Atom,
    CondObl,
    Const,
    Countermodel,
    DefeasibleConstraint,
    Exists,
    ForAll,
    Implies,
    Knows,
    ModalKind,
    ModalOp,
    Not,
    Or,
    QueryVerdict,
    Says,
    Var,
    check_consistency,
    check_entailment,
    check_entailment_ambiguous,
    evaluate_defeasible_theory,
    extract_minimal_unsat_core,
    verify_countermodel_well_formed,
)
from logos_engine.json_ast import (
    ASTValidationError,
    countermodel_from_dict,
    countermodel_to_dict,
    formula_from_dict,
    formula_to_dict,
)


S = "Entity"
a = Const("a", S)
b = Const("b", S)
p = Atom("p")
q = Atom("q")
top = Or(p, Not(p))


def _P(t):
    return Atom("P", (t,))


def _D(f):
    return ModalOp(ModalKind.EPISTEMIC_POSSIBLE, f)


def _B(f):
    return ModalOp(ModalKind.EPISTEMIC_NECESSARY, f)


def _K(f):
    return Knows("i", f)


def _make_model(rows, *, doms=None, ranks=None, edges=(), agents=()):
    ws = tuple("uvw"[: len(rows)])
    loops = frozenset((w, w) for w in ws)
    pool = (
        (Const("d", S),)
        if doms is None
        else tuple(dict.fromkeys(c for row in doms for c in row))
    )
    return Countermodel(
        worlds=ws,
        root_world=ws[0],
        domains={S: pool},
        epistemic_edges=loops.union(edges),
        deontic_edges=loops,
        speaker_edges={},
        true_atoms=frozenset((w, t) for w, row in zip(ws, rows) for t in row),
        world_ranks=None if ranks is None else dict(zip(ws, ranks)),
        world_domains=None if doms is None else {w: {S: tuple(row)} for w, row in zip(ws, doms)},
        agent_epistemic_edges={ag: loops for ag in agents},
    )


class TestAstraMaxV060Counterexamples(unittest.TestCase):
    def test_blocker_01_cond_obl_lle_respects_variable_domain_mode(self) -> None:
        x = Var("x", S)
        A = _D(Exists("x", S, _P(x)))
        G = Exists("x", S, _D(_P(x)))
        prem, target = CondObl(q, G), CondObl(q, A)

        m = _make_model([(), (_P(b), q)], doms=[(a,), (a, b)], ranks=[1, 0], edges=[("u", "v")])
        self.assertTrue(verify_countermodel_well_formed(m)[0])
        self.assertTrue(L.eval_in_model(m, m.root_world, prem))
        self.assertFalse(L.eval_in_model(m, m.root_world, target))

        self.assertEqual(check_entailment([prem], target, domain_mode="variable").verdict, QueryVerdict.NOT_ENTAILED)
        self.assertEqual(check_consistency([prem, Not(target)], domain_mode="variable").verdict, QueryVerdict.CONSISTENT)

    def test_blocker_02_variable_domain_does_not_force_shared_anonymous_seed(self) -> None:
        x = Var("x", S)
        g = And(ForAll("x", S, _B(Not(_P(x)))), _D(ForAll("x", S, _P(x))))
        m = _make_model([(), (_P(b),)], doms=[(a,), (b,)], edges=[("u", "v")])
        self.assertTrue(verify_countermodel_well_formed(m)[0])
        self.assertTrue(L.eval_in_model(m, m.root_world, g))

        self.assertEqual(check_consistency([g], domain_mode="variable").verdict, QueryVerdict.CONSISTENT)
        rep = evaluate_defeasible_theory([DefeasibleConstraint("d", g)], Not(g), domain_mode="variable")
        self.assertEqual(rep.preferred_extensions, (("d",),))
        self.assertEqual(rep.skeptical_verdict, QueryVerdict.REFUTED)

    def test_blocker_03_serious_actualism_forbids_out_of_domain_true_atoms_uniformly(self) -> None:
        ey = Exists("y", S, _P(Var("y", S)))
        fs = [_P(a), _D(And(_P(b), Not(ey)))]
        s0, _ = L._solve_signed_tableau([(True, f) for f in fs], max_steps=0, domain_mode="variable")
        s1, _ = L._solve_signed_tableau([(True, f) for f in fs], domain_mode="variable")
        self.assertNotEqual(s0, "SAT")
        self.assertEqual(s1, "UNSAT")

        f2 = Exists("x", S, _D(And(_P(Var("x", S)), Not(ey))))
        self.assertEqual(check_consistency([f2], domain_mode="variable").verdict, QueryVerdict.INCONSISTENT)

    def test_major_04_cond_entails_respects_s4_s5_and_three_vacuous_quantifiers(self) -> None:
        alpha, beta = _K(p), _K(_K(p))
        for sys_name in ("S4", "S5"):
            self.assertEqual(
                check_entailment([CondObl(q, beta)], CondObl(q, alpha), epistemic_system=sys_name).verdict,
                QueryVerdict.ENTAILED,
            )
        n = Exists("x", S, Exists("y", S, Exists("z", S, p)))
        self.assertTrue(L._cond_entails(n, p))
        self.assertEqual(check_entailment([CondObl(q, n)], CondObl(q, p)).verdict, QueryVerdict.ENTAILED)

    def test_major_05_and_06_three_tier_and_tied_best_world_ranks_found(self) -> None:
        alpha = _K(p)
        fs5 = [alpha, q, CondObl(Not(alpha), top), CondObl(Not(q), alpha)]
        rec5 = check_consistency(fs5)
        self.assertEqual(rec5.verdict, QueryVerdict.CONSISTENT)
        assert rec5.countermodel is not None
        self.assertTrue(verify_countermodel_well_formed(rec5.countermodel)[0])

        fs6 = [q, CondObl(q, top), Not(CondObl(p, top)), Not(CondObl(Not(p), top)), Not(CondObl(q, Not(q)))]
        rec6 = check_consistency(fs6)
        self.assertEqual(rec6.verdict, QueryVerdict.CONSISTENT)
        assert rec6.countermodel is not None
        self.assertTrue(verify_countermodel_well_formed(rec6.countermodel)[0])

    def test_major_07_and_08_contradictory_self_obligations_on_valid_conditions_and_true_mus(self) -> None:
        h = CondObl(p, p)
        bad = CondObl(Not(h), h)
        conditions = [
            top,
            h,
            _K(top),
            _B(top),
            Says("s", top),
            ForAll("x", S, Or(_P(Var("x", S)), Not(_P(Var("x", S))))),
        ]
        for cond in conditions:
            self.assertEqual(check_consistency([CondObl(Not(cond), cond)]).verdict, QueryVerdict.INCONSISTENT)

        self.assertEqual(extract_minimal_unsat_core([h, bad]), (1,))
        self.assertEqual(extract_minimal_unsat_core([h, bad], strict_semantic_minimal=True), (1,))

        # Also test `strict_semantic_minimal=True` when a redundant premise itself is UNDETERMINED once contradiction is removed:
        u_v, w_v = Var("u", S), Var("w", S)
        inf_order = And(
            ForAll("u", S, Exists("w", S, Atom("lt", (u_v, w_v)))),
            And(
                ForAll("u", S, Not(Atom("lt", (u_v, u_v)))),
                ForAll("u", S, ForAll("w", S, Implies(Atom("lt", (u_v, w_v)), Not(Atom("lt", (w_v, u_v)))))),
            ),
        )
        # `[inf_order, p, ~p]`: dropping `p` or `~p` leaves `inf_order` which is UNDETERMINED in bounded mode!
        # Irreducible UNSAT core `(1, 2)` drops `0` first (`[p, ~p]` is INCONSISTENT), and `{p}`, `{~p}` are CONSISTENT!
        self.assertEqual(extract_minimal_unsat_core([inf_order, p, Not(p)], strict_semantic_minimal=True), (1, 2))
        # Whereas `[inf_order, And(p, Not(p))]` ordered `[And(p, Not(p)), inf_order]` drops `inf_order`, leaving `(0,)`!
        # Construct coupled `[Implies(inf_order, p), Implies(inf_order, Not(p)), inf_order]`:
        # Dropping `0` or `1` leaves `inf_order & ...` which is UNDETERMINED in bounded mode!
        coupled = [Implies(inf_order, p), Implies(inf_order, Not(p)), inf_order]
        self.assertEqual(extract_minimal_unsat_core(coupled, strict_semantic_minimal=False), (0, 1, 2))
        self.assertIsNone(extract_minimal_unsat_core(coupled))
        self.assertIsNone(extract_minimal_unsat_core(coupled, strict_semantic_minimal=True))

    def test_major_09_refuted_and_ambiguous_never_mask_unsat_or_unknown(self) -> None:
        h = CondObl(p, p)
        bad = CondObl(Not(h), h)
        self.assertEqual(check_entailment([], bad).verdict, QueryVerdict.REFUTED)
        self.assertEqual(evaluate_defeasible_theory([], query=bad).skeptical_verdict, QueryVerdict.REFUTED)
        self.assertEqual(check_entailment_ambiguous([], [top, Not(bad)]).verdict, QueryVerdict.ENTAILED)

    def test_major_10_infinite_q_witness_preserves_distinct_scoped_constants_and_honest_note(self) -> None:
        left, right = Const("k", S, "tag"), Const("k@tag", S)
        self.assertNotEqual(left, right)
        R = lambda u, v: Atom("lt", (u, v))
        fs = [
            R(left, right),
            ForAll("x", S, Exists("y", S, R(Var("x", S), Var("y", S)))),
            ForAll("x", S, ForAll("y", S, Implies(R(Var("x", S), Var("y", S)), Not(R(Var("y", S), Var("x", S)))))),
        ]
        rec = check_consistency(fs, allow_infinite_model=True)
        self.assertEqual(rec.verdict, QueryVerdict.CONSISTENT)
        assert rec.infinite_model is not None
        self.assertEqual(len(rec.infinite_model.constant_assignment), 2)
        self.assertEqual(rec.infinite_model.constant_assignment[left], "0")
        self.assertEqual(rec.infinite_model.constant_assignment[right], "1")
        self.assertTrue(all("无有限模型" not in nt or "有界搜索未找到有限模型" in nt for nt in rec.notes))

    def test_major_11_and_minor_14_json_roundtrip_preserves_agent_whitespace_and_rejects_bool_rank(self) -> None:
        f = Not(Knows(" i ", p))
        m = check_consistency([p, f], epistemic_system="S5").countermodel
        assert m is not None
        mr, fr = countermodel_from_dict(countermodel_to_dict(m)), formula_from_dict(formula_to_dict(f))
        self.assertTrue(verify_countermodel_well_formed(mr, epistemic_system="S5")[0])
        self.assertEqual(L.eval_in_model(m, m.root_world, f), L.eval_in_model(mr, mr.root_world, fr))

        bad_rank_m = replace(_make_model([()]), world_ranks={"u": True})
        with self.assertRaises(ASTValidationError):
            countermodel_to_dict(bad_rank_m)

    def test_major_12_and_13_two_world_kd_cycle_and_incremental_domain_and_default_serial_says(self) -> None:
        f_alt = And(p, Says("s", And(Not(p), Says("s", p))))
        st_alt, _ = L._solve_signed_tableau([(True, f_alt)], max_worlds=2)
        self.assertEqual(st_alt, "SAT")

        ground4 = Atom("R4", (a, a, a, a))
        for n in (1, 2):
            self.assertIsNotNone(L._small_finite_model_search([(True, ground4)], max_domain_size=n))

        m0 = check_consistency([]).countermodel
        assert m0 is not None
        f_new_says = Says("new", top)
        self.assertTrue(L.eval_in_model(m0, m0.root_world, f_new_says))
        self.assertEqual(check_entailment([], f_new_says).verdict, QueryVerdict.ENTAILED)

    def test_minor_15_max_worlds_cap_and_defeasible_max_extensions_contract(self) -> None:
        st, m = L._solve_signed_tableau([(True, Not(p)), (True, _D(p))], max_worlds=1)
        self.assertNotEqual(st, "SAT")
        self.assertIsNone(m)

        rules = [DefeasibleConstraint("yes", p), DefeasibleConstraint("no", Not(p))]
        r_trunc = evaluate_defeasible_theory(rules, query=p, max_extensions=1)
        self.assertEqual(r_trunc.skeptical_verdict, QueryVerdict.UNDETERMINED)
        self.assertIsNone(r_trunc.credulously_entailed)

        with self.assertRaises(ValueError):
            evaluate_defeasible_theory([], query=top, max_extensions=0)


if __name__ == "__main__":
    unittest.main()
