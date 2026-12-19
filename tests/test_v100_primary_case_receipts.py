# -*- coding: utf-8 -*-
"""Live v1.0.0 formal verification and zero-solver portable receipt tests for primary-source showcase cases."""
from __future__ import annotations

import logos_engine as lg
from logos_engine import json_ast, portable_receipts as receipts


def _q(premises: list[lg.Formula], conclusion: lg.Formula) -> dict:
    return {
        "premises": [json_ast.formula_to_dict(f) for f in premises],
        "conclusion": json_ast.formula_to_dict(conclusion),
    }


def test_a01_bls_three_vintage_payroll_revisions_coexist_without_entailing_unobserved_truth() -> None:
    """A01 (bls.gov, US Aug 2024 nonfarm payrolls): +142k initial (Sep 6), +159k 1st rev (Oct 4),
    +78k 2nd rev (Nov 1) coexist as dated institutional reports without entailing that initial == true gain."""
    bls_sep = lg.Says("BLS_2024_09_06", lg.Atom("aug_payroll_gain_142k"))
    bls_oct = lg.Says("BLS_2024_10_04", lg.Atom("aug_payroll_gain_159k"))
    bls_nov = lg.Says("BLS_2024_11_01", lg.Atom("aug_payroll_gain_78k"))
    true_is_142k = lg.Atom("unobserved_true_aug_gain_142k")

    assert lg.check_consistency([bls_sep, bls_oct, bls_nov]).verdict == lg.QueryVerdict.CONSISTENT
    q_entailed = _q([bls_sep, bls_oct, bls_nov], bls_sep)
    q_unentailed = _q([bls_sep, bls_oct, bls_nov], true_is_142k)

    # Note: `Says` queries evaluate over Kripke speaker channels; check native L0 verdicts directly:
    assert lg.check_entailment([bls_sep, bls_oct, bls_nov], bls_sep).verdict == lg.QueryVerdict.ENTAILED
    assert lg.check_entailment([bls_sep, bls_oct, bls_nov], true_is_142k).verdict == lg.QueryVerdict.NOT_ENTAILED

    # Indexed classical vintage propositions produce portable zero-solver dual-model receipts:
    v_sep = lg.Atom("bls_vintage_142k", (), event_id="2024-09-06")
    v_oct = lg.Atom("bls_vintage_159k", (), event_id="2024-10-04")
    v_nov = lg.Atom("bls_vintage_78k", (), event_id="2024-11-01")
    pkt = receipts.issue(_q([v_sep, v_oct, v_nov], true_is_142k))
    verified = receipts.verify(_q([v_sep, v_oct, v_nov], true_is_142k), pkt)
    assert verified["verified"] is True and verified["verdict"] == "NOT_ENTAILED"
    assert pkt["positive_model"] is not None and pkt["evidence"]["countermodel"] is not None


def test_d01_sec_edgar_10k_vs_10ka_restatement_and_open_q1_evaluation() -> None:
    """D01 (SEC EDGAR Form 10-K vs Form 10-K/A): FY2025 net loss restated from $14,241,975 to $14,550,632
    (+$308,657), withdrawing reliance on original 10-K while leaving Q1 2026 restatement undecided."""
    orig_filed = lg.Atom("filed_10k_loss_14241975", (), event_id="2026-03-26")
    amended_filed = lg.Atom("filed_10ka_loss_14550632", (), event_id="2026-12-15")
    non_reliance_orig = lg.Atom("non_reliance_original_10k", (), event_id="2026-12-15")
    q1_under_review = lg.Atom("q1_2026_restatement_under_assessment", (), event_id="2026-12-15")
    q1_must_restate = lg.Atom("q1_2026_restatement_confirmed", (), event_id="2026-12-15")

    premises = [orig_filed, amended_filed, non_reliance_orig, q1_under_review]
    pkt_confirmed = receipts.issue(_q(premises, non_reliance_orig))
    assert receipts.verify(_q(premises, non_reliance_orig), pkt_confirmed)["verdict"] == "ENTAILED"

    pkt_open_q1 = receipts.issue(_q(premises, q1_must_restate))
    assert receipts.verify(_q(premises, q1_must_restate), pkt_open_q1)["verdict"] == "NOT_ENTAILED"


def test_d02_boe_split_vote_hold_leaves_future_meeting_hike_open() -> None:
    """D02 (bankofengland.co.uk, 2026-12-17): MPC 5-4 majority hold at 4% coexists with 4 hike votes
    without entailing a Bank Rate hike at the February 2027 meeting."""
    dec_hold_5_4 = lg.Atom("boe_dec_2026_hold_4pct_5_to_4", (), event_id="2026-12-16")
    minority_4_votes = lg.Atom("boe_dec_2026_four_members_voted_hike", (), event_id="2026-12-16")
    feb_2027_hike = lg.Atom("boe_feb_2027_meeting_rate_hike", (), event_id="2027-02-04")

    assert lg.check_consistency([dec_hold_5_4, minority_4_votes]).verdict == lg.QueryVerdict.CONSISTENT
    q = _q([dec_hold_5_4, minority_4_votes], feb_2027_hike)
    pkt = receipts.issue(q)
    assert receipts.verify(q, pkt)["verdict"] == "NOT_ENTAILED"


def test_d03_ecb_policy_rate_hike_does_not_entail_universal_retail_deposit_passthrough() -> None:
    """D03 (ecb.europa.eu): ECB raises three key policy rates by 25bp effective 2026-12-23;
    does NOT entail that every euro-area commercial bank raises every retail deposit rate by 25bp on that day."""
    b = lg.Var("b", "EuroBank")
    ecb_hike = lg.Atom("ecb_three_key_rates_up_25bp_eff_2026_12_23")
    some_bank_exists = lg.Atom("euro_area_bank", (lg.Const("bank_alpha", "EuroBank"),))
    all_retail_up_25bp = lg.ForAll("b", "EuroBank", lg.Atom("raises_all_deposits_25bp_on_eff_date", (b,)))

    q = _q([ecb_hike, some_bank_exists], all_retail_up_25bp)
    pkt = receipts.issue(q)
    res = receipts.verify(q, pkt)
    assert res["verified"] is True and res["verdict"] == "NOT_ENTAILED"


def test_d06_oracle_operating_vs_free_cash_flow_coexist_without_entailing_h2_guidance() -> None:
    """D06 (investor.oracle.com, Q2 FY27 release 2026-12-14): +$6.4B operating cash flow and -$24.4B
    free cash flow coexist in the same quarter without entailing realized H2 free cash flow >= -$5.0B."""
    ocf_pos = lg.Atom("q2_fy27_operating_cash_flow_pos_6_4b", (), event_id="2026-12-14")
    fcf_neg = lg.Atom("q2_fy27_free_cash_flow_neg_24_4b", (), event_id="2026-12-14")
    h2_guidance_realized = lg.Atom("h2_fy27_realized_free_cash_flow_ge_neg_5_0b")

    assert lg.check_consistency([ocf_pos, fcf_neg]).verdict == lg.QueryVerdict.CONSISTENT
    q = _q([ocf_pos, fcf_neg], h2_guidance_realized)
    pkt = receipts.issue(q)
    assert receipts.verify(q, pkt)["verdict"] == "NOT_ENTAILED"


def test_e02_eu_montenegro_accession_chapters_temporal_windows_and_open_year_end_target() -> None:
    """E02 (consilium.europa.eu, 2026-11-19 & 2026-12-15): 25 provisionally closed chapters on Nov 19 and
    27 on Dec 15 reject unindexed temporal flattening under strict governance and leave 33/33 by year-end open."""
    from logos_engine.universal_pipeline import verify_proposal_record

    unindexed_atom = {"op": "atom", "predicate": "provisionally_closed_le_26", "args": []}
    neg_unindexed = {"op": "not", "sub": unindexed_atom}
    doc = {
        "sample_id": "E02-window",
        "text_v1": "twenty-five of these chapters have now been provisionally closed",
        "text_v2": "twenty-seven of these chapters have now been provisionally closed",
        "v1_spans": ["twenty-five of these chapters have now been provisionally closed"],
        "v2_spans": ["twenty-seven of these chapters have now been provisionally closed"],
        "v1_source_claims": [unindexed_atom],
        "v2_source_claims": [neg_unindexed],
        "v1_claim_metadata": [{"speaker": "council", "utterance_date": "2026-11-19", "claim_id": "c-nov", "validity_window": {"start": "2026-11-19", "end": "2026-11-19"}}],
        "v2_claim_metadata": [{"speaker": "council", "utterance_date": "2026-12-15", "claim_id": "c-dec", "validity_window": {"start": "2026-12-15", "end": "2026-12-15"}}],
    }
    rep = verify_proposal_record(
        doc,
        strict_governance=True,
        audit_profile="legacy-v04",
        expected_comparison={"kind": "joint_consistency"},
    )
    assert rep.final_verdict == "ABSTAIN_INVALID_PROPOSAL"
    assert rep.gate_status == "REJECTED_TEMPORAL_FLATTENING"

    nov_25 = lg.Atom("montenegro_closed_chapters_25", (), event_id="2026-11-19")
    dec_27 = lg.Atom("montenegro_closed_chapters_27", (), event_id="2026-12-15")
    all_33_year_end = lg.Atom("montenegro_closed_chapters_33", (), event_id="2026-12-31")
    q = _q([nov_25, dec_27], all_33_year_end)
    pkt = receipts.issue(q)
    assert receipts.verify(q, pkt)["verdict"] == "NOT_ENTAILED"


def test_e03_uk_supreme_court_revocation_leaves_remanded_frand_rate_open() -> None:
    """E03 (supremecourt.uk UKSC 2025/0144, Optis v Apple): UKSC sets aside Court of Appeal $0.15 DPU rate
    and remands valuation to the High Court without entailing that the new rate is strictly below $0.15."""
    ewca_rate = lg.Atom("ewca_2025_set_frand_015_dpu", (), event_id="2025-05-01")
    uksc_set_aside = lg.Atom("uksc_set_aside_ewca_determination", (), event_id="2026-12-02")
    remanded_to_hc = lg.Atom("remanded_for_high_court_revaluation", (), event_id="2026-12-02")
    rule_not_binding = lg.Implies(uksc_set_aside, lg.Not(lg.Atom("ewca_015_dpu_currently_binding", (), event_id="2026-12-02")))
    new_rate_below_015 = lg.Atom("remanded_high_court_rate_below_015_dpu")

    premises = [ewca_rate, uksc_set_aside, remanded_to_hc, rule_not_binding]
    q_revoked = _q(premises, lg.Not(lg.Atom("ewca_015_dpu_currently_binding", (), event_id="2026-12-02")))
    pkt_revoked = receipts.issue(q_revoked)
    assert receipts.verify(q_revoked, pkt_revoked)["verdict"] == "ENTAILED"

    q_remand = _q(premises, new_rate_below_015)
    pkt_remand = receipts.issue(q_remand)
    assert receipts.verify(q_remand, pkt_remand)["verdict"] == "NOT_ENTAILED"


def test_e04_who_312x_group_average_ratio_blocks_pairwise_universal_ecological_fallacy() -> None:
    """E04 (who.int, 2026 global health financing): HIC group mean ($2,814) / LIC group mean ($9) > 300:1
    cannot be upgraded into ∀h:HIC ∀l:LIC Exceeds300x(h, l)."""
    h = lg.Var("h", "HighIncomeCountry")
    l = lg.Var("l", "LowIncomeCountry")
    group_mean_gt_300x = lg.Atom("group_mean_public_health_ratio_gt_300_to_1")
    hic_sample = lg.Atom("in_who_report", (lg.Const("hic_1", "HighIncomeCountry"),))
    lic_sample = lg.Atom("in_who_report_lic", (lg.Const("lic_1", "LowIncomeCountry"),))
    pairwise_all = lg.ForAll(
        "h",
        "HighIncomeCountry",
        lg.ForAll("l", "LowIncomeCountry", lg.Atom("country_pair_exceeds_300x", (h, l))),
    )

    ok_pur, cm, _ = lg.check_conservative_purification([group_mean_gt_300x, hic_sample, lic_sample], [pairwise_all])
    assert ok_pur is False and cm is not None

    q = _q([group_mean_gt_300x, hic_sample, lic_sample], pairwise_all)
    pkt = receipts.issue(q)
    assert receipts.verify(q, pkt)["verdict"] == "NOT_ENTAILED"
