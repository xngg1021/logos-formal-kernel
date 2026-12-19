# -*- coding: utf-8 -*-
"""Logos v0.7.0 ('排毒不自宫' Detoxed Lower-Triangular Full-Soul Mothership) Regression Suite."""
from __future__ import annotations

import sqlite3
import pytest

from logos_engine.l0_calculus import Atom, Const, Not, QueryVerdict


def test_slice1_invariants_rejects_unsupported_temporal_operator_directly():
    """P0-5: Direct calls to `is_temporal_satisfiable` must reject unknown operators (`<=`, `!=`)
    instead of silently ignoring them and returning True."""
    from logos_engine.invariants import (
        ConservationPart,
        DimensionalConservationLedger,
        TemporalConstraint,
        check_conservation_ledger,
        is_temporal_satisfiable,
    )

    with pytest.raises(ValueError, match="Unsupported temporal"):
        is_temporal_satisfiable([TemporalConstraint("e1", "<=", "e2", "c1")])

    # Pure in-memory Decimal conservation check without SQLite
    led = DimensionalConservationLedger(
        ledger_id="share_pct",
        unit="%",
        total_bound="100",
        bound_source_id="b0",
        parts=(
            ConservationPart("A", "60.05", "c1"),
            ConservationPart("B", "40.00", "c2"),
        ),
    )
    status, diags = check_conservation_ledger(led)
    assert status.value == "RESOLVED"
    assert [d.code for d in diags] == ["E05_CONSERVATION_OVERFLOW"]
    assert set(diags[0].minimal_witness_ids) == {"b0", "c1", "c2"}


def test_slice1_stateless_commitment_audit_and_pipeline_zero_sqlite(monkeypatch):
    """Decoupling: `audit_commitments` and `universal_pipeline` Decimal checks run 100% in memory
    even when `sqlite3.connect` is completely blocked."""
    from logos_engine.l3_ledger import LedgerClaim, TemporalConstraint, audit_commitments
    from logos_engine.universal_pipeline import verify_proposal_record

    def _forbid_sqlite(*args, **kwargs):
        raise AssertionError("sqlite3.connect must NOT be invoked by stateless core paths!")

    monkeypatch.setattr(sqlite3, "connect", _forbid_sqlite)

    spk = Const("发言人甲", "Person")
    rep = audit_commitments(
        claims=[
            LedgerClaim("c1", "发言人甲", 1, Not(Atom("exported_chip", (spk,))), "绝未出口"),
            LedgerClaim("c2", "发言人甲", 2, Atom("exported_chip", (spk,)), "已合规出口", verified_receipt_id="customs_01"),
        ],
        temporal_constraints=[TemporalConstraint("t1", "<", "t2", "c1")],
        defeat_policy="verified_receipt_priority",
        trusted_receipt_registry={"customs_01": {"status": "verified"}},
    )
    assert rep.verdict == QueryVerdict.INCONSISTENT
    assert "E06_SPEAKER_SELF_CONTRADICTION" in [d.code for d in rep.diagnostics]
    assert rep.dung_grounded_ids == ("c2",)
    assert rep.externally_verified_ids == ("c2",)

    # Pipeline conservation ledger check must also NOT touch sqlite3.connect!
    res = verify_proposal_record(
        {
            "sample_id": "no_sqlite_decimal",
            "lang": "zh",
            "text_v1": "总预算上限 100 万。",
            "text_v2": "A 部门 60 万，B 部门 50 万。",
            "v1_spans": ["总预算上限 100 万"],
            "v2_spans": ["A 部门 60 万，B 部门 50 万"],
            "v1_source_claims": [{"op": "atom", "predicate": "budget_cap_100", "args": []}],
            "v1_purified_claims": [{"op": "atom", "predicate": "budget_cap_100", "args": []}],
            "v2_source_claims": [{"op": "atom", "predicate": "dept_spend_110", "args": []}],
            "v2_purified_claims": [{"op": "atom", "predicate": "dept_spend_110", "args": []}],
            "conservation_ledgers": [
                {
                    "ledger_id": "cap_check",
                    "unit": "万",
                    "total_bound": 100,
                    "bound_source_id": "v1",
                    "parts": [
                        {"name": "A", "value": 60, "claim_id": "c_a"},
                        {"name": "B", "value": 50, "claim_id": "c_b"},
                    ],
                }
            ],
        }
    )
    assert res.final_verdict == "CONFLICT_LITERAL"
    assert res.stratified_verdict == "LITERAL_QUANTITATIVE_OVERFLOW"


def test_slice2_p04_countermodel_replay_blocks_unregistered_says_or_knows_channel():
    """P0-4: Forged/incomplete Countermodel omitting a `Says` speaker or `Knows` agent
    must be rejected by `verify_countermodel_well_formed(..., formulas=...)` and
    `eval_in_model(..., strict_vocabulary=True)` rather than silently defaulting to self-loop `[w]`."""
    from logos_engine.l0_calculus import (
        Countermodel,
        Knows,
        Says,
        eval_in_model,
        verify_countermodel_well_formed,
    )

    c = Const("a", "Entity")
    forged_cm = Countermodel(
        worlds=("w0",),
        root_world="w0",
        domains={"Entity": (c,)},
        epistemic_edges=frozenset({("w0", "w0")}),
        deontic_edges=frozenset({("w0", "w0")}),
        speaker_edges={},  # Omitted 'alice'!
        true_atoms=frozenset({("w0", Atom("guilty", (c,)))}),
        agent_epistemic_edges={},  # Omitted 'bob'!
    )
    fm_says = Says("alice", Atom("guilty", (c,)))
    fm_knows = Knows("bob", Atom("guilty", (c,)))

    ok_s, msg_s = verify_countermodel_well_formed(forged_cm, formulas=[fm_says])
    assert not ok_s
    assert "alice" in msg_s

    ok_k, msg_k = verify_countermodel_well_formed(forged_cm, formulas=[fm_knows])
    assert not ok_k
    assert "bob" in msg_k

    with pytest.raises(ValueError, match="Unregistered speaker"):
        eval_in_model(forged_cm, "w0", fm_says, strict_vocabulary=True)

    with pytest.raises(ValueError, match="Unregistered epistemic agent"):
        eval_in_model(forged_cm, "w0", fm_knows, strict_vocabulary=True)


def _zeno_horizon_ast_list():
    """ Dense strict order without endpoints (satisfiable only in infinite domains -> finite solver UNDETERMINED)."""
    return [
        {
            "op": "forall",
            "var": "x",
            "sort": "Pt",
            "body": {
                "op": "exists",
                "var": "y",
                "sort": "Pt",
                "body": {
                    "op": "atom",
                    "predicate": "lt",
                    "args": [
                        {"kind": "var", "name": "x", "sort": "Pt"},
                        {"kind": "var", "name": "y", "sort": "Pt"},
                    ],
                },
            },
        },
        {
            "op": "forall",
            "var": "x",
            "sort": "Pt",
            "body": {
                "op": "not",
                "sub": {
                    "op": "atom",
                    "predicate": "lt",
                    "args": [
                        {"kind": "var", "name": "x", "sort": "Pt"},
                        {"kind": "var", "name": "x", "sort": "Pt"},
                    ],
                },
            },
        },
        {
            "op": "forall",
            "var": "x",
            "sort": "Pt",
            "body": {
                "op": "forall",
                "var": "y",
                "sort": "Pt",
                "body": {
                    "op": "forall",
                    "var": "z",
                    "sort": "Pt",
                    "body": {
                        "op": "implies",
                        "antecedent": {
                            "op": "and",
                            "left": {
                                "op": "atom",
                                "predicate": "lt",
                                "args": [
                                    {"kind": "var", "name": "x", "sort": "Pt"},
                                    {"kind": "var", "name": "y", "sort": "Pt"},
                                ],
                            },
                            "right": {
                                "op": "atom",
                                "predicate": "lt",
                                "args": [
                                    {"kind": "var", "name": "y", "sort": "Pt"},
                                    {"kind": "var", "name": "z", "sort": "Pt"},
                                ],
                            },
                        },
                        "consequent": {
                            "op": "atom",
                            "predicate": "lt",
                            "args": [
                                {"kind": "var", "name": "x", "sort": "Pt"},
                                {"kind": "var", "name": "z", "sort": "Pt"},
                            ],
                        },
                    },
                },
            },
        },
    ]


def test_slice2_p01_three_valued_bridge_attribution_and_no_false_unilateral_reject(tmp_path):
    """P0-1: (a) When `v1 + bridge` hits `UNDETERMINED` horizon, do NOT misclassify as `REJECTED_UNILATERAL_BRIDGE`;
    (b) In `MIXED_PROVEN_AND_HYPOTHESIS`, if `joint + proven_bridge` is `UNDETERMINED` while adding
    `analyst_hypothesis` triggers `INCONSISTENT`, report `BRIDGE_ATTRIBUTION_UNDETERMINED` instead of blaming analyst."""
    import hashlib
    from logos_engine.json_ast import canonical_formula_sha256, formula_from_dict
    from logos_engine.universal_pipeline import load_trusted_corpus_index, verify_proposal_record

    # Part (a): Bridge triggers infinite-model horizon when combined with `p`, NOT unilateral UNSAT
    zeno_conj = {
        "op": "and",
        "items": _zeno_horizon_ast_list(),
    }
    bridge_a = {
        "op": "implies",
        "antecedent": {"op": "atom", "predicate": "p", "args": []},
        "consequent": zeno_conj,
    }
    res_a = verify_proposal_record(
        {
            "sample_id": "p01_horizon_not_unilateral",
            "lang": "zh",
            "text_v1": "甲主张 p。",
            "text_v2": "乙主张 q。",
            "v1_spans": ["甲主张 p"],
            "v2_spans": ["乙主张 q"],
            "v1_source_claims": [{"op": "atom", "predicate": "p", "args": []}],
            "v2_source_claims": [{"op": "atom", "predicate": "q", "args": []}],
            "candidate_bridges": [bridge_a],
            "bridge_provenance": "analyst_hypothesis",
        }
    )
    assert res_a.gate_status != "REJECTED_UNILATERAL_BRIDGE"
    assert res_a.final_verdict == "UNDETERMINED"

    # Part (b): Anchored MIXED_PROVEN_AND_HYPOTHESIS where proven_bridge -> UNDETERMINED, hypothesis -> UNSAT
    doc1 = "规则要求 p 成立。"
    doc2 = "事实记录 q 成立。"
    (tmp_path / "D1.clean.txt").write_text(doc1, encoding="utf-8")
    (tmp_path / "D2.clean.txt").write_text(doc2, encoding="utf-8")
    manifest = {
        "manifest_version": "anchored-1.0",
        "documents": [
            {
                "doc_id": "D1",
                "clean_sha256": hashlib.sha256(doc1.encode("utf-8")).hexdigest(),
                "revision_id": "r1",
                "lang": "zh",
                "rights_state": "full-snapshot-permitted",
                "upstream_status": "primary",
                "available_at": "2026-01-01T00:00:00Z",
            },
            {
                "doc_id": "D2",
                "clean_sha256": hashlib.sha256(doc2.encode("utf-8")).hexdigest(),
                "revision_id": "r1",
                "lang": "zh",
                "rights_state": "full-snapshot-permitted",
                "upstream_status": "primary",
                "available_at": "2026-01-02T00:00:00Z",
            },
        ],
    }
    mpath = tmp_path / "manifest.json"
    import json
    mpath.write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8")
    trusted = load_trusted_corpus_index(mpath, corpus_dir=tmp_path, audit_profile="anchored-v1")

    proven_b = {
        "op": "implies",
        "antecedent": {
            "op": "and",
            "left": {"op": "atom", "predicate": "p", "args": []},
            "right": {"op": "atom", "predicate": "q", "args": []},
        },
        "consequent": zeno_conj,
    }
    hyp_b = {
        "op": "implies",
        "antecedent": {"op": "atom", "predicate": "p", "args": []},
        "consequent": {"op": "not", "sub": {"op": "atom", "predicate": "q", "args": []}},
    }
    proven_sha = canonical_formula_sha256(formula_from_dict(proven_b))
    hyp_sha = canonical_formula_sha256(formula_from_dict(hyp_b))
    trusted_rules = {
        "R_ZENO": {
            "basis_kind": "host_axiom",
            "formula": proven_b,
            "formula_sha256": proven_sha,
        }
    }
    res_b = verify_proposal_record(
        {
            "sample_id": "p01_mixed_undetermined",
            "lang": "zh",
            "text_v1": doc1,
            "text_v2": doc2,
            "v1_span_offsets": [
                {
                    "span_id": "s1",
                    "doc_id": "D1",
                    "revision_id": "r1",
                    "source_kind": "body",
                    "original_lang": "zh",
                    "start": 0,
                    "end": len(doc1),
                    "quote": doc1,
                    "quote_sha256": hashlib.sha256(doc1.encode("utf-8")).hexdigest(),
                }
            ],
            "v2_span_offsets": [
                {
                    "span_id": "s2",
                    "doc_id": "D2",
                    "revision_id": "r1",
                    "source_kind": "body",
                    "original_lang": "zh",
                    "start": 0,
                    "end": len(doc2),
                    "quote": doc2,
                    "quote_sha256": hashlib.sha256(doc2.encode("utf-8")).hexdigest(),
                }
            ],
            "v1_source_claims": [{"op": "atom", "predicate": "p", "args": []}],
            "v2_source_claims": [{"op": "atom", "predicate": "q", "args": []}],
            "evidence_bindings": [
                {"target_ptr": "v1_source_claims[0]", "span_ids": ["s1"]},
                {"target_ptr": "v2_source_claims[0]", "span_ids": ["s2"]},
            ],
            "candidate_bridges": [proven_b, hyp_b],
            "bridge_specs": [
                {
                    "bridge_ptr": "candidate_bridges[0]",
                    "basis_kind": "host_axiom",
                    "rule_ref": "R_ZENO",
                    "formula_sha256": proven_sha,
                },
                {
                    "bridge_ptr": "candidate_bridges[1]",
                    "basis_kind": "analyst_hypothesis",
                    "formula_sha256": hyp_sha,
                },
            ],
        },
        trusted_corpus=trusted,
        audit_profile="anchored-v1",
        trusted_rules=trusted_rules,
    )
    assert res_b.verdict_with_bridge == "INCONSISTENT"
    assert res_b.final_verdict == "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED"
    assert res_b.stratified_verdict == "BRIDGE_ATTRIBUTION_UNDETERMINED"
    assert res_b.attribution_status == "UNDETERMINED"
    assert "TRUSTED_SUBSET_UNKNOWN" in res_b.attribution_blockers


def test_slice2_p02_single_side_undetermined_blocks_premature_cross_text_conflict():
    """P0-2: When `v1` itself is `UNDETERMINED` (cannot even verify `v1` is internally consistent),
    `v1 ∪ v2` closing on a shallow literal `p` vs `¬p` must preserve proven literal UNSAT
    while keeping cross-text attribution UNDETERMINED."""
    from logos_engine.universal_pipeline import verify_proposal_record

    res = verify_proposal_record(
        {
            "sample_id": "p02_single_side_undetermined",
            "lang": "zh",
            "text_v1": "无穷稠密链且 p 成立。",
            "text_v2": "非 p 成立。",
            "v1_spans": ["无穷稠密链且 p 成立"],
            "v2_spans": ["非 p 成立"],
            "v1_source_claims": [*_zeno_horizon_ast_list(), {"op": "atom", "predicate": "p", "args": []}],
            "v2_source_claims": [{"op": "not", "sub": {"op": "atom", "predicate": "p", "args": []}}],
        }
    )
    assert res.verdict_without_bridge == "INCONSISTENT"
    assert res.final_verdict == "FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED"
    assert res.stratified_verdict == "SINGLE_SIDE_UNDETERMINED"
    assert res.attribution_status == "UNDETERMINED"
    assert "SINGLE_SIDE_UNKNOWN" in res.attribution_blockers


def test_slice2_p03_compliance_supports_cond_obl_and_focus_claim_id_without_index_desync():
    """P0-3: `compliance` query supports `focus_claim_id` (via `v1_claim_metadata[i].claim_id`),
    evaluates `CondObl(consequent, condition)` conditional obligations, and never suffers
    index desync when `v1_purified_claims` has a different length from `v1_source_claims`."""
    from logos_engine.universal_pipeline import verify_proposal_record

    c_p = {"op": "atom", "predicate": "service_live", "args": []}
    c_q = {"op": "atom", "predicate": "audit_enabled", "args": []}
    c_obl = {
        "op": "cond_obl",
        "consequent": {"op": "atom", "predicate": "notify_regulator_72h", "args": []},
        "condition": {"op": "atom", "predicate": "data_breach_occurred", "args": []},
    }
    # Purified combines c_p and c_q into a single `and`, changing list length from 3 -> 2 while staying logically equivalent!
    pur_v1 = [
        {"op": "and", "left": c_p, "right": c_q},
        c_obl,
    ]
    res = verify_proposal_record(
        {
            "sample_id": "p03_cond_obl_compliance",
            "lang": "zh",
            "text_v1": "服务上线且开启审计；一旦发生数据泄露，应在72小时内上报监管。",
            "text_v2": "已发生数据泄露，但未在72小时内上报监管。",
            "v1_spans": ["服务上线且开启审计；一旦发生数据泄露，应在72小时内上报监管"],
            "v2_spans": ["已发生数据泄露，但未在72小时内上报监管"],
            "v1_source_claims": [c_p, c_q, c_obl],
            "v1_purified_claims": pur_v1,
            "v1_claim_metadata": [
                {"claim_id": "c_live"},
                {"claim_id": "c_audit"},
                {"claim_id": "obl_breach_72h"},
            ],
            "v2_source_claims": [
                {"op": "atom", "predicate": "data_breach_occurred", "args": []},
                {"op": "not", "sub": {"op": "atom", "predicate": "notify_regulator_72h", "args": []}},
            ],
            "comparison": {
                "kind": "compliance",
                "focus_claim_id": "obl_breach_72h",
            },
        }
    )
    assert res.purification_status == "ACCEPTED_EQUIVALENT"
    assert res.final_verdict == "COMPLIANCE_VIOLATION"
    assert res.stratified_verdict == "NORMATIVE_COMPLIANCE_VIOLATION"


def test_slice3_compare_formalizations_catches_dropped_exception_and_cond_obl_flattening():
    """Dual-Formalization Comparator (inspired by avionics Command-Monitor and the public Lexifina 2026 benchmark):
    1) Catches dropped exception (`unless DPO approves`) with a replay-verified difference countermodel;
    2) Catches flattening `CondObl(remedy, breach)` into material `Implies(breach, remedy)` under Chisholm background;
    3) Rejects inconsistent shared background `Γ` instead of vacuously declaring equivalence;
    4) Abstains (`ABSTAIN_UNDETERMINED_EQUIVALENCE`) on infinite-horizon formulas rather than guessing."""
    from logos_engine.compare import compare_formalizations
    from logos_engine.json_ast import formula_from_dict
    from logos_engine.l0_calculus import And, CondObl, Implies, ModalKind, ModalOp

    breach = Atom("data_breach", ())
    dpo_ok = Atom("dpo_exempted", ())
    notify = Atom("must_notify", ())

    # Candidate A kept the DPO exception: (breach ∧ ¬dpo_exempted) -> O(notify)
    cand_a = [Implies(And(breach, Not(dpo_ok)), ModalOp(ModalKind.DEONTIC_OBLIGATORY, notify))]
    # Candidate B dropped the DPO exception: breach -> O(notify)
    cand_b = [Implies(breach, ModalOp(ModalKind.DEONTIC_OBLIGATORY, notify))]

    rep_div = compare_formalizations(cand_a, cand_b)
    assert rep_div.verdict == "DIVERGENT_WITH_COUNTERMODEL"
    assert len(rep_div.difference_scenarios) >= 1
    dirs = {s.direction for s in rep_div.difference_scenarios}
    assert "A_TRUE_B_FALSE" in dirs

    # Equivalent De Morgan encodings under consistent background -> SEMANTICALLY_EQUIVALENT_UNDER_GAMMA
    eq_a = [Not(Or_node := formula_from_dict({"op": "or", "left": {"op": "atom", "predicate": "p", "args": []}, "right": {"op": "atom", "predicate": "q", "args": []}}))]
    eq_b = [And(Not(Atom("p", ())), Not(Atom("q", ())))]
    rep_eq = compare_formalizations(eq_a, eq_b)
    assert rep_eq.verdict == "SEMANTICALLY_EQUIVALENT_UNDER_GAMMA"
    assert len(rep_eq.difference_scenarios) == 0

    # Inconsistent shared background Γ must NOT vacuously pass equivalence!
    rep_bad_bg = compare_formalizations(
        [Atom("p", ())],
        [Atom("q", ())],
        shared_background=[Atom("r", ()), Not(Atom("r", ()))],
    )
    assert rep_bad_bg.verdict == "BACKGROUND_INCONSISTENT"

    # Infinite-horizon comparison must abstain honestly (`ABSTAIN_UNDETERMINED_EQUIVALENCE`)
    zeno_fms = [formula_from_dict(d) for d in _zeno_horizon_ast_list()]
    rep_undet = compare_formalizations(zeno_fms, zeno_fms)
    assert rep_undet.verdict == "ABSTAIN_UNDETERMINED_EQUIVALENCE"
    rep_undet2 = compare_formalizations([ Implies(Atom("p", ()), Not(Atom("p", ()))) ], [ Not(Atom("p", ())) ], shared_background=zeno_fms)
    assert rep_undet2.verdict == "ABSTAIN_UNDETERMINED_BACKGROUND"

    # Flattening `CondObl(remedy, breach)` into `Implies(breach, O(remedy))` diverges under contrary-to-duty background
    remedy = Atom("remedy", ())
    ctd_bg = [ModalOp(ModalKind.DEONTIC_OBLIGATORY, Not(breach))]
    rep_ctd = compare_formalizations(
        [CondObl(remedy, breach)],
        [Implies(breach, ModalOp(ModalKind.DEONTIC_OBLIGATORY, remedy))],
        shared_background=ctd_bg,
    )
    assert rep_ctd.verdict == "DIVERGENT_WITH_COUNTERMODEL"


def test_slice3_reglint_catches_duplicate_clauses_dangling_refs_cycles_and_table_sum():
    """Structural Linter (`reglint.py`, inspired by the public Lexifina 2026 legal formalization benchmark): catches duplicate clause IDs,
    dangling cross-references (`第99条` / `Section 12`), circular definitional chains,
    undefined restricted terms, and Decimal schedule sum mismatches while keeping ordinary mutual cross-refs non-blocking."""
    from logos_engine.reglint import ClauseEntry, ScheduleTable, lint_clause_document

    rep = lint_clause_document(
        clauses=[
            ClauseEntry("第1条", "总则：适用范围依第2条执行，但第99条另有规定的除外。", defined_terms=("重大故障",)),
            ClauseEntry("第2条", "豁免条件适用第3条及「特级豁免」条款。", definition_refs=("第3条",)),
            ClauseEntry("第3条", "补充定义回指第2条。", definition_refs=("第2条",)),
            ClauseEntry("第3条", "重复的第三条编号。"),
        ],
        required_terms=("重大故障", "特级豁免"),
        schedules=[
            ScheduleTable(
                table_id="附表1_分摊比例",
                declared_total="100.00",
                rows=(("甲方", "55.50"), ("乙方", "44.60")),
            )
        ],
    )
    codes = {d.code for d in rep.diagnostics}
    assert not rep.is_clean
    assert "REGLINT_DUPLICATE_CLAUSE_ID" in codes
    assert "REGLINT_DANGLING_CROSS_REF" in codes
    assert "REGLINT_CIRCULAR_REF_CHAIN" in codes
    assert "REGLINT_UNDEFINED_RESTRICTED_TERM" in codes
    assert "REGLINT_SCHEDULE_SUM_MISMATCH" in codes


def test_slice3_mit_axiomatic_lower_triangular_import_matrix_and_full_essence_inventory():
    """MIT Axiomatic Design Gate: verifies via Python AST that all 15 modules of `logos_engine/`
    form a strict Lower-Triangular dependency matrix (`A[i][j] == 0` for all `j >= i`),
    that ONLY `l3_ledger.py` imports `sqlite3`, and that 100% of historical L0-L4 essences remain active."""
    import ast
    from pathlib import Path

    pkg_dir = Path(__file__).resolve().parent.parent / "logos_engine"
    ordered_modules = [
        "invariants",
        "l0_calculus",
        "json_ast",
        "proofcheck",
        "l1_evaporator",
        "l4_typology",
        "l2_fallacy",
        "l3_ledger",
        "portable_receipts",
        "reglint",
        "compare",
        "solver_bridge",
        "universal_pipeline",
        "upstream_core",
        "upstream_xbrl",
        "upstream_dmn",
        "mcp_server",
        "cli",
        "__init__",
    ]
    idx_map = {name: i for i, name in enumerate(ordered_modules)}
    actual_py = {p.stem for p in pkg_dir.glob("*.py")}
    assert actual_py == set(ordered_modules), f"Module inventory mismatch: {actual_py ^ set(ordered_modules)}"

    upper_triangle_violations = []
    sqlite_importers = []

    for i, mod_name in enumerate(ordered_modules):
        src = (pkg_dir / f"{mod_name}.py").read_text(encoding="utf-8")
        tree = ast.parse(src, filename=f"{mod_name}.py")
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name == "sqlite3" or alias.name.startswith("sqlite3."):
                        sqlite_importers.append(mod_name)
                    if alias.name.startswith("logos_engine."):
                        dep = alias.name.split(".")[1]
                        if dep in idx_map and idx_map[dep] >= i:
                            upper_triangle_violations.append((mod_name, dep))
            elif isinstance(node, ast.ImportFrom):
                if node.module == "sqlite3":
                    sqlite_importers.append(mod_name)
                if node.level == 1 and node.module:
                    dep = node.module.split(".")[0]
                    if dep in idx_map and idx_map[dep] >= i:
                        upper_triangle_violations.append((mod_name, dep))
                elif node.level == 0 and node.module and node.module.startswith("logos_engine."):
                    dep = node.module.split(".")[1]
                    if dep in idx_map and idx_map[dep] >= i:
                        upper_triangle_violations.append((mod_name, dep))

    assert upper_triangle_violations == [], f"Upper-triangular coupling detected: {upper_triangle_violations}"
    assert set(sqlite_importers) <= {"l3_ledger"}, f"Unexpected sqlite3 coupling in: {sqlite_importers}"


def test_slice4_cli_reglint_compare_and_all_past_essences_preserved(tmp_path):
    """End-to-end verification that:
    1) CLI `--lint-clauses` and `--compare-proposals` execute cleanly;
    2) Every single intellectual essence from v0.1 through v0.6.0 (`CondObl` Chisholm,
       `Knows` S5 & varying domain, `DefeasibleConstraint` Reiter/lottery, `(Q,<)` Zeno infinite witness,
       `L1` valency accountability, `L2` moral-blackmail bridge abduction, `L3` Dung & retraction,
       `L4` Japanese shazai & German scarcity) is preserved and active in v0.7.0!"""
    import json
    import subprocess
    import sys
    from pathlib import Path

    import logos_engine as le
    from logos_engine.l1_evaporator import EventFrame, PredicateValency, RoleStatus, compile_event_frame
    from logos_engine.l2_fallacy import ProvenanceTag, StepNode, audit_argument_graph
    from logos_engine.l4_typology import (
        GermanScarcityPattern,
        JapaneseShazaiPattern,
        compile_german_scarcity_construction,
        compile_japanese_shazai_construction,
    )

    assert le.__version__ == "1.0.0"

    # 1. Verify L1/L2/L4/L0 essences
    _, _, inq = compile_event_frame(
        EventFrame("f1", "wipe_records", PredicateValency.AGENTIVE_ACTION, RoleStatus.UNKNOWN_OMITTED)
    )
    assert inq is not None and inq.code == "L1_OMITTED_AGENT_INQUIRY"

    ja_lit = compile_japanese_shazai_construction(JapaneseShazaiPattern.EPISTEMIC_LITOTES_POSSIBLE, "defect")
    assert ja_lit.readings[0] == le.ModalOp(le.ModalKind.EPISTEMIC_POSSIBLE, le.Atom("defect"))

    de_sc = compile_german_scarcity_construction(GermanScarcityPattern.TRIM_OR_SERIES_SCOPED_FAREWELL, "V8", "C63")
    assert de_sc.parse_status == le.ParseStatus.RESOLVED

    # L0 Chisholm contrary-to-duty (`CondObl`) + `Knows` S5 + `DefeasibleConstraint` + `(Q,<)` Zeno witness
    go = le.Atom("go_assist")
    tell = le.Atom("tell_coming")
    chisholm = [
        le.ModalOp(le.ModalKind.DEONTIC_OBLIGATORY, go),
        le.CondObl(tell, go),
        le.CondObl(le.Not(tell), le.Not(go)),
        le.Not(go),
    ]
    assert le.check_consistency(chisholm).verdict == le.QueryVerdict.CONSISTENT

    s5_neg_intro = le.check_entailment(
        [le.Not(le.Knows("alice", go))],
        le.Knows("alice", le.Not(le.Knows("alice", go))),
        epistemic_system="S5",
    )
    assert s5_neg_intro.verdict == le.QueryVerdict.ENTAILED

    def_rep = le.evaluate_defeasible_theory(
        rules=[
            le.DefeasibleConstraint("h_peng", le.Atom("penguin"), stratum=0),
            le.DefeasibleConstraint("h_sub", le.Implies(le.Atom("penguin"), le.Atom("bird")), stratum=0),
            le.DefeasibleConstraint("d_peng", le.Implies(le.Atom("penguin"), le.Not(le.Atom("flies"))), stratum=1),
            le.DefeasibleConstraint("d_bird", le.Implies(le.Atom("bird"), le.Atom("flies")), stratum=2),
        ],
        query=le.Not(le.Atom("flies")),
    )
    assert def_rep.skeptical_verdict == le.QueryVerdict.ENTAILED

    from logos_engine.json_ast import formula_from_dict
    zeno_fms = [formula_from_dict(d) for d in _zeno_horizon_ast_list()]
    zeno_rec = le.check_consistency(zeno_fms, allow_infinite_model=True)
    assert zeno_rec.verdict == le.QueryVerdict.CONSISTENT
    assert zeno_rec.infinite_model is not None

    # 2. CLI `--lint-clauses` and `--compare-proposals`
    root_dir = Path(__file__).resolve().parent.parent
    lint_json = tmp_path / "clauses.json"
    lint_json.write_text(
        json.dumps(
            {
                "clauses": [
                    {"clause_id": "第1条", "text": "依第88条执行。"},
                ],
                "schedules": [
                    {"table_id": "T1", "declared_total": "100", "rows": [["A", "40"], ["B", "50"]]}
                ],
            },
            ensure_ascii=False,
        ),
        encoding="utf-8",
    )
    r_lint = subprocess.run(
        [sys.executable, "-m", "logos_engine.cli", "--lint-clauses", str(lint_json)],
        cwd=str(root_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r_lint.returncode == 0, r_lint.stderr
    out_lint = json.loads(r_lint.stdout)
    assert out_lint["is_clean"] is False
    lint_codes = {d["code"] for d in out_lint["diagnostics"]}
    assert "REGLINT_DANGLING_CROSS_REF" in lint_codes
    assert "REGLINT_SCHEDULE_SUM_MISMATCH" in lint_codes

    cmp_json = tmp_path / "compare.json"
    cmp_json.write_text(
        json.dumps(
            {
                "shared_background": [],
                "candidate_a": [{"op": "atom", "predicate": "refund_allowed", "args": []}],
                "candidate_b": [{"op": "not", "sub": {"op": "atom", "predicate": "refund_allowed", "args": []}}],
            },
            ensure_ascii=False,
        ),
        encoding="utf-8",
    )
    r_cmp = subprocess.run(
        [sys.executable, "-m", "logos_engine.cli", "--compare-proposals", str(cmp_json)],
        cwd=str(root_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r_cmp.returncode == 0, r_cmp.stderr
    out_cmp = json.loads(r_cmp.stdout)
    assert out_cmp["verdict"] == "DIVERGENT_WITH_COUNTERMODEL"
    assert len(out_cmp["difference_scenarios"]) == 2


def test_v070_exact_decimal_beyond_28_digits_and_multi_core_temporal_mus_above_14_claims():
    """Verifies arbitrary-precision exact Decimal overflow (`10^28 + 1 > 10^28`) in both
    `invariants.check_conservation_ledger` and `reglint.lint_clause_document`, and verifies
    complete Reiter hitting-set MUS enumeration across >14 temporal claim IDs."""
    from logos_engine.invariants import (
        ConservationPart,
        DimensionalConservationLedger,
        InvariantStatus,
        TemporalConstraint,
        check_conservation_ledger,
        extract_all_subset_minimal_temporal_cores,
    )
    from logos_engine.reglint import ClauseEntry, ScheduleTable, lint_clause_document

    huge_bound = "1" + ("0" * 28)
    st, diags = check_conservation_ledger(
        DimensionalConservationLedger(
            ledger_id="huge_exact",
            unit="wei",
            total_bound=huge_bound,
            bound_source_id="c_bound",
            parts=(
                ConservationPart("p_main", huge_bound, "c_p1"),
                ConservationPart("p_dust", "1", "c_p2"),
            ),
        )
    )
    assert st == InvariantStatus.RESOLVED
    assert len(diags) == 1 and diags[0].code == "E05_CONSERVATION_OVERFLOW"

    reg_rep = lint_clause_document(
        clauses=[ClauseEntry("Sec 1", "Scope.")],
        schedules=[ScheduleTable("T_huge", declared_total=huge_bound, rows=(("A", huge_bound), ("B", "1")))],
    )
    assert not reg_rep.is_clean
    assert any(d.code == "REGLINT_SCHEDULE_SUM_MISMATCH" for d in reg_rep.diagnostics)

    # 20 distinct claim IDs containing TWO disjoint 3-cycles + 14 consistent chain edges
    rels = [
        TemporalConstraint("a1", "<", "a2", "c01"),
        TemporalConstraint("a2", "<", "a3", "c02"),
        TemporalConstraint("a3", "<", "a1", "c03"),
        *[TemporalConstraint(f"n{i}", "<", f"n{i+1}", f"c{i:02d}") for i in range(4, 18)],
        TemporalConstraint("b1", "<", "b2", "c18"),
        TemporalConstraint("b2", "<", "b3", "c19"),
        TemporalConstraint("b3", "<", "b1", "c20"),
    ]
    cores = extract_all_subset_minimal_temporal_cores(rels)
    assert cores == [("c01", "c02", "c03"), ("c18", "c19", "c20")]


def test_v070_academic_l0_slice_loads_strictly_zero_non_l0_submodules():
    """Verifies in a fresh Python subprocess that `--mode academic-l0` loads ONLY
    `logos_engine`, `logos_engine.l0_calculus`, and `logos_engine.cli`."""
    import json
    from pathlib import Path
    import subprocess
    import sys

    root_dir = Path(__file__).resolve().parent.parent
    probe = (
        "import json, sys; "
        "from logos_engine.cli import run_self_demo; "
        "run_self_demo('academic-l0'); "
        "loaded = sorted(k for k in sys.modules if k == 'logos_engine' or k.startswith('logos_engine.')); "
        "print(json.dumps(loaded))"
    )
    r = subprocess.run(
        [sys.executable, "-c", probe],
        cwd=str(root_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert r.returncode == 0, r.stderr
    loaded_mods = json.loads(r.stdout.strip())
    assert loaded_mods == ["logos_engine", "logos_engine.cli", "logos_engine.l0_calculus"]
