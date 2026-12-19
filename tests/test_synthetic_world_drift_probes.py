# -*- coding: utf-8 -*-
"""100% synthetic generic multi-agent world-state drift probes (`Knows`, MUS, `CondObl`, `Decimal`)."""
from __future__ import annotations

from decimal import Decimal
import unittest

from logos_engine.invariants import (
    ConservationPart,
    DimensionalConservationLedger,
    InvariantStatus,
    check_conservation_ledger,
)
from logos_engine.l0_calculus import (
    And,
    Atom,
    CondObl,
    Const,
    Implies,
    Knows,
    Not,
    QueryVerdict,
    Says,
    check_consistency,
    check_entailment,
    extract_minimal_unsat_core,
)


class TestSyntheticWorldDriftProbes(unittest.TestCase):
    def test_epistemic_compartment_isolation_blocks_unbriefed_leak(self) -> None:
        secret = Atom("ProjectActive", (Const("horizon_array"),))
        kb = [
            Knows("director_alpha", secret),
            Not(Knows("envoy_beta", secret)),
            Says("envoy_beta", secret),
            Implies(Says("envoy_beta", secret), Knows("envoy_beta", secret)),
        ]
        res = check_consistency(kb, epistemic_system="S5")
        self.assertEqual(res.verdict, QueryVerdict.INCONSISTENT)
        mus = extract_minimal_unsat_core(kb, epistemic_system="S5", strict_semantic_minimal=True)
        assert mus is not None
        self.assertEqual(mus, (1, 2, 3))

    def test_surgical_timeline_splice_minimal_unsat_core(self) -> None:
        loc_north = Atom("StationedAt", (Const("unit_07"), Const("sector_north")))
        loc_south = Atom("StationedAt", (Const("unit_07"), Const("sector_south")))
        noise_1 = Atom("WeatherClear", (Const("sector_north"),))
        noise_2 = Atom("SupplyNominal", (Const("unit_07"),))
        disjoint_axiom = Not(And(loc_north, loc_south))
        spliced_kb = [noise_1, loc_north, noise_2, disjoint_axiom, loc_south]
        mus = extract_minimal_unsat_core(spliced_kb, strict_semantic_minimal=True)
        self.assertEqual(mus, (1, 3, 4))

    def test_dyadic_conditional_obligation_charter_breach(self) -> None:
        limited_tier = Atom("LimitedTier", (Const("series_x"),))
        capped_output = Atom("OutputCapped", (Const("series_x"),))
        premises = [
            CondObl(capped_output, limited_tier),
            limited_tier,
            Not(capped_output),
        ]
        # Conditional obligation with factual violation is satisfiable in non-ideal worlds,
        # while ideal-world entailment distinguishes normative duty from factual breach.
        sat_res = check_consistency(premises)
        self.assertEqual(sat_res.verdict, QueryVerdict.CONSISTENT)
        ent_res = check_entailment([CondObl(capped_output, limited_tier)], CondObl(capped_output, limited_tier))
        self.assertEqual(ent_res.verdict, QueryVerdict.ENTAILED)

    def test_exact_decimal_fleet_partition_conservation(self) -> None:
        parts = (
            ConservationPart("wing_a", Decimal("41250"), "c1"),
            ConservationPart("wing_b", Decimal("58750"), "c2"),
        )
        ok_led = DimensionalConservationLedger(
            ledger_id="g1",
            unit="fleet_units",
            total_bound=Decimal("100000"),
            bound_source_id="c_total",
            parts=parts,
        )
        st_ok, diags_ok = check_conservation_ledger(ok_led)
        self.assertEqual(st_ok, InvariantStatus.RESOLVED)
        self.assertEqual(diags_ok, ())

        bad_led = DimensionalConservationLedger(
            ledger_id="g1",
            unit="fleet_units",
            total_bound=Decimal("99999"),
            bound_source_id="c_total_bad",
            parts=parts,
        )
        st_bad, diags_bad = check_conservation_ledger(bad_led)
        self.assertEqual(st_bad, InvariantStatus.RESOLVED)
        self.assertEqual(len(diags_bad), 1)
        self.assertEqual(diags_bad[0].code, "E05_CONSERVATION_OVERFLOW")


if __name__ == "__main__":
    unittest.main()
