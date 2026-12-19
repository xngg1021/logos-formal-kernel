# -*- coding: utf-8 -*-
"""Strict TDD Suite for Logos v0.5.0 Anchored Evidence, Query & Dereference Contracts.

Follows GPT-6.2-Astra (Max) independent audit roadmap (`astra62_max_fhf_news_reuse_audit_20261124.md`)
using vertical RED -> GREEN tracer bullets while keeping legacy `v0.4.0` behavior 100% intact.
"""
from __future__ import annotations

import unittest

from logos_engine.json_ast import formula_to_dict
from logos_engine.l0_calculus import (
    Atom,
    Const,
    Exists,
    ForAll,
    Implies,
    Not,
    QueryVerdict,
    Var,
)
from logos_engine.l2_fallacy import ProvenanceTag, StepNode, audit_argument_graph
from logos_engine.l3_ledger import LedgerClaim, LogosSQLiteLedger
from logos_engine.universal_pipeline import verify_proposal_record


def _undetermined_tournament_formulas():
    x = Var("x", "Node")
    y = Var("y", "Node")
    return [
        ForAll("x", "Node", Exists("y", "Node", Atom("edge", (x, y)))),
        ForAll("x", "Node", Not(Atom("edge", (x, x)))),
        ForAll("x", "Node", ForAll("y", "Node", Implies(Atom("edge", (x, y)), Not(Atom("edge", (y, x)))))),
    ]


class TestTracerBullet1KernelBugFixes(unittest.TestCase):
    def test_tb1_l2_undetermined_horizon_is_not_misreported_as_countermodel(self) -> None:
        t_fms = _undetermined_tournament_formulas()
        nodes = {
            "p1": StepNode("p1", t_fms[0], ProvenanceTag("observed", "s")),
            "p2": StepNode("p2", t_fms[1], ProvenanceTag("observed", "s")),
            "p3": StepNode("p3", t_fms[2], ProvenanceTag("observed", "s")),
            "c1": StepNode(
                "c1",
                Atom("goal", (Const("n0", "Node"),)),
                ProvenanceTag("derived", "s"),
                premise_ids=("p1", "p2", "p3"),
            ),
        }
        rep = audit_argument_graph(nodes)
        self.assertEqual(rep.verdict, QueryVerdict.UNDETERMINED)
        self.assertTrue(any(d.code == "E10_UNDETERMINED_INFERENCE_HORIZON" for d in rep.diagnostics))
        for d in rep.diagnostics:
            self.assertNotIn("已构造反例模型", d.message)

    def test_tb1_l3_undetermined_speaker_consistency_is_not_collapsed_to_consistent(self) -> None:
        t_fms = _undetermined_tournament_formulas()
        ledger = LogosSQLiteLedger(":memory:")
        try:
            for idx, fm in enumerate(t_fms, 1):
                ledger.add_claim(LedgerClaim(f"c{idx}", "speaker_a", idx, fm, f"span_{idx}"))
            rep = ledger.audit()
            self.assertEqual(rep.verdict, QueryVerdict.UNDETERMINED)
            self.assertTrue(
                any(d.code == "L3_E09_UNDETERMINED_SPEAKER_OR_PAIR_HORIZON" for d in rep.diagnostics)
            )
        finally:
            ledger.close()

    def test_tb1_l3_verified_receipt_priority_requires_registry_dereference_when_provided(self) -> None:
        ledger = LogosSQLiteLedger(":memory:")
        try:
            p = Atom("shipped", (Const("batch_1"),))
            ledger.add_claim(
                LedgerClaim("c_spoof", "alice", 1, p, "shipped", verified_receipt_id="spoofed_unregistered")
            )
            ledger.add_claim(
                LedgerClaim("c_plain", "bob", 2, Not(p), "not shipped", verified_receipt_id=None)
            )
            rep = ledger.audit(
                defeat_policy="verified_receipt_priority",
                trusted_receipt_registry={"rcpt_real": {"status": "verified"}},
            )
            self.assertNotIn("c_spoof", rep.externally_verified_ids)
            self.assertNotIn("c_spoof", rep.dung_grounded_ids)
        finally:
            ledger.close()

    def test_tb1_mixed_normal_literal_ledger_plus_overflowing_counterfactual_ledger_stays_scenario_infeasible(
        self,
    ) -> None:
        res = verify_proposal_record({
            "sample_id": "mixed_ledgers_cf_overflow",
            "lang": "zh",
            "text_v1": "总院内死亡59938例（本院直接5503例，基础病合并54435例）。门诊统筹上限4500元。",
            "text_v2": "全年住院及自费支架总医疗费38200元。",
            "v1_spans": ["总院内死亡59938例", "门诊统筹上限4500元"],
            "v2_spans": ["总医疗费38200元"],
            "conservation_ledgers": [
                {
                    "ledger_id": "hospital_partition_ok",
                    "ledger_kind": "literal_partition",
                    "unit": "cases",
                    "total_bound": 59938,
                    "parts": [
                        {"name": "direct", "value": 5503, "claim_id": "c_dir"},
                        {"name": "underlying", "value": 54435, "claim_id": "c_und"},
                    ],
                },
                {
                    "ledger_id": "outpatient_cap_scenario_overflow",
                    "ledger_kind": "counterfactual_scenario",
                    "unit": "CNY",
                    "total_bound": 4500,
                    "parts": [
                        {"name": "all_medical_spend", "value": 38200, "claim_id": "c_total"},
                    ],
                },
            ],
        })
        self.assertEqual(res.final_verdict, "QUANTITATIVE_SCENARIO_INFEASIBLE")
        self.assertEqual(res.stratified_verdict, "QUANTITATIVE_SCENARIO_INFEASIBLE")


class TestTracerBullet2AnchoredEvidenceAndCorpusRights(unittest.TestCase):
    def _build_temp_anchored_corpus(self, tmp_dir):
        import hashlib
        import json
        from pathlib import Path

        root = Path(tmp_dir)
        cdir = root / "corpus" / "tb2_demo"
        cdir.mkdir(parents=True, exist_ok=True)

        # Contains non-BMP emoji '🧪' (1 Unicode code point, 2 UTF-16 code units)
        txt_doc1 = "标题：全面突破\n正文：🧪实验批次A合格率98%，上限100件，甲组60件，乙组35件。"
        b_doc1 = txt_doc1.encode("utf-8")
        sha_doc1 = hashlib.sha256(b_doc1).hexdigest()
        (cdir / "DOC_PRIMARY.clean.txt").write_bytes(b_doc1)
        # Same content, distinct source occurrence
        (cdir / "DOC_REPOST_1.clean.txt").write_bytes(b_doc1)
        (cdir / "DOC_REPOST_2.clean.txt").write_bytes(b_doc1)
        (cdir / "DOC_UNKNOWN_UP.clean.txt").write_bytes(b_doc1)

        txt_forbid = "机密禁止读取正文。"
        sha_forbid = hashlib.sha256(txt_forbid.encode("utf-8")).hexdigest()
        (cdir / "DOC_FORBIDDEN.clean.txt").write_bytes(txt_forbid.encode("utf-8"))

        txt_future = "未来2026-12-01才公开的公告。"
        sha_future = hashlib.sha256(txt_future.encode("utf-8")).hexdigest()
        (cdir / "DOC_FUTURE.clean.txt").write_bytes(txt_future.encode("utf-8"))

        span_only_quote = "仅获片段授权的核准引文。"
        span_only_sha = hashlib.sha256(span_only_quote.encode("utf-8")).hexdigest()
        # Even if a clean file exists on disk, evidence-spans mode must NOT read it!
        (cdir / "DOC_SPANS_ONLY.clean.txt").write_bytes("整篇未授权落盘全文".encode("utf-8"))

        manifest = {
            "corpus_id": "tb2_demo",
            "documents": [
                {
                    "doc_id": "DOC_PRIMARY",
                    "revision_id": "rev-1",
                    "lang": "zh",
                    "clean_sha256": sha_doc1,
                    "rights_state": "full-snapshot-permitted",
                    "available_at": "2026-11-01T00:00:00Z",
                    "published_at": "2026-11-01T00:00:00Z",
                    "upstream_ref": None,
                    "upstream_status": "primary",
                    "segments": [
                        {"segment_id": "seg_head", "start": 0, "end": 7, "source_kind": "headline", "original_lang": "zh"},
                        {"segment_id": "seg_body", "start": 8, "end": len(txt_doc1), "source_kind": "body", "original_lang": "zh"},
                    ],
                },
                {
                    "doc_id": "DOC_REPOST_1",
                    "revision_id": "rev-1",
                    "lang": "zh",
                    "clean_sha256": sha_doc1,
                    "rights_state": "full-snapshot-permitted",
                    "available_at": "2026-11-02T00:00:00Z",
                    "published_at": "2026-11-02T00:00:00Z",
                    "upstream_ref": "DOC_PRIMARY",
                    "upstream_status": "proven_derivative",
                },
                {
                    "doc_id": "DOC_REPOST_2",
                    "revision_id": "rev-1",
                    "lang": "zh",
                    "clean_sha256": sha_doc1,
                    "rights_state": "full-snapshot-permitted",
                    "available_at": "2026-11-03T00:00:00Z",
                    "published_at": "2026-11-03T00:00:00Z",
                    "upstream_ref": "DOC_REPOST_1",
                    "upstream_status": "proven_derivative",
                },
                {
                    "doc_id": "DOC_UNKNOWN_UP",
                    "revision_id": "rev-1",
                    "lang": "zh",
                    "clean_sha256": sha_doc1,
                    "rights_state": "full-snapshot-permitted",
                    "available_at": "2026-11-03T00:00:00Z",
                    "published_at": None,
                    "upstream_ref": None,
                    "upstream_status": "unknown",
                },
                {
                    "doc_id": "DOC_FORBIDDEN",
                    "revision_id": "rev-2",
                    "lang": "zh",
                    "clean_sha256": sha_forbid,
                    "rights_state": "forbidden",
                    "available_at": "2026-10-01T00:00:00Z",
                    "published_at": "2026-10-01T00:00:00Z",
                },
                {
                    "doc_id": "DOC_FUTURE",
                    "revision_id": "rev-1",
                    "lang": "zh",
                    "clean_sha256": sha_future,
                    "rights_state": "full-snapshot-permitted",
                    "available_at": "2026-12-01T00:00:00Z",
                    "published_at": "2026-12-01T00:00:00Z",
                },
                {
                    "doc_id": "DOC_SPANS_ONLY",
                    "revision_id": "rev-1",
                    "lang": "zh",
                    "clean_sha256": "unused_when_spans_only",
                    "rights_state": "evidence-spans",
                    "available_at": "2026-11-01T00:00:00Z",
                    "published_at": "2026-11-01T00:00:00Z",
                    "segments": [
                        {
                            "segment_id": "approved_seg_1",
                            "quote": span_only_quote,
                            "quote_sha256": span_only_sha,
                            "source_kind": "body",
                            "original_lang": "zh",
                        }
                    ],
                },
            ],
        }
        mp = root / "fixtures" / "tb2_demo_verified_corpus.json"
        mp.parent.mkdir(parents=True, exist_ok=True)
        mp.write_text(json.dumps(manifest, ensure_ascii=False), encoding="utf-8")
        return mp, cdir, txt_doc1

    def test_tb2_anchored_v1_rejects_unbound_second_claim_and_unbound_ledger_part(self) -> None:
        import hashlib
        import tempfile
        from logos_engine.universal_pipeline import load_trusted_corpus_index

        with tempfile.TemporaryDirectory() as tmp:
            mp, cdir, txt = self._build_temp_anchored_corpus(tmp)
            idx = load_trusted_corpus_index(mp, cdir, audit_profile="anchored-v1", as_of="2026-11-10T00:00:00Z")

            q1 = "🧪实验批次A合格率98%"
            st1 = txt.index(q1)
            en1 = st1 + len(q1)
            q_bound = "上限100件"
            stb = txt.index(q_bound)
            enb = stb + len(q_bound)
            q_parts = "甲组60件，乙组35件"
            stp = txt.index(q_parts)
            enp = stp + len(q_parts)

            base_prop = {
                "sample_id": "tb2_bind_check",
                "lang": "zh",
                "text_v1": txt,
                "text_v2": txt,
                "v1_doc_id": "DOC_PRIMARY",
                "v2_doc_id": "DOC_REPOST_1",
                "v1_span_offsets": [
                    {
                        "span_id": "s_v1_1",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-1",
                        "segment_id": "seg_body",
                        "start": st1,
                        "end": en1,
                        "quote": q1,
                        "quote_sha256": hashlib.sha256(q1.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    },
                    {
                        "span_id": "s_v1_b",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-1",
                        "segment_id": "seg_body",
                        "start": stb,
                        "end": enb,
                        "quote": q_bound,
                        "quote_sha256": hashlib.sha256(q_bound.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    },
                ],
                "v2_span_offsets": [
                    {
                        "span_id": "s_v2_p",
                        "doc_id": "DOC_REPOST_1",
                        "revision_id": "rev-1",
                        "start": stp,
                        "end": enp,
                        "quote": q_parts,
                        "quote_sha256": hashlib.sha256(q_parts.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    }
                ],
                "v1_source_claims": [
                    formula_to_dict(Atom("pass_rate_98", (Const("batch_A"),))),
                    formula_to_dict(Atom("extra_unbound_claim", (Const("batch_A"),))),
                ],
                "v2_source_claims": [formula_to_dict(Atom("group_split", (Const("batch_A"),)))],
                "conservation_ledgers": [
                    {
                        "ledger_id": "cap_100",
                        "ledger_kind": "literal_partition",
                        "unit": "items",
                        "total_bound": 100,
                        "parts": [
                            {"name": "g1", "value": 60, "claim_id": "c1"},
                            {"name": "g2", "value": 35, "claim_id": "c2"},
                        ],
                    }
                ],
                "evidence_bindings": [
                    {"target_ptr": "v1_source_claims[0]", "span_ids": ["s_v1_1"]},
                    {"target_ptr": "v2_source_claims[0]", "span_ids": ["s_v2_p"]},
                    {"target_ptr": "conservation_ledgers[0].total_bound", "span_ids": ["s_v1_b"]},
                    {"target_ptr": "conservation_ledgers[0].parts[0].value", "span_ids": ["s_v2_p"]},
                    {"target_ptr": "conservation_ledgers[0].parts[1].value", "span_ids": ["s_v2_p"]},
                ],
            }
            # Case A: 2nd formula in v1_source_claims has no binding -> REJECTED_UNBOUND_EVIDENCE
            r_unbound_claim = verify_proposal_record(base_prop, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_unbound_claim.gate_status, "REJECTED_UNBOUND_EVIDENCE")
            self.assertEqual(r_unbound_claim.final_verdict, "ABSTAIN_INVALID_PROPOSAL")

            # Case B: Fix claim list to 1 claim, but drop parts[1].value binding -> REJECTED_UNBOUND_EVIDENCE
            prop_unbound_part = dict(base_prop)
            prop_unbound_part["v1_source_claims"] = [base_prop["v1_source_claims"][0]]
            prop_unbound_part["evidence_bindings"] = base_prop["evidence_bindings"][:-1]
            r_unbound_part = verify_proposal_record(prop_unbound_part, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_unbound_part.gate_status, "REJECTED_UNBOUND_EVIDENCE")

            # Case C: Complete bindings -> CONSISTENT + EXACT_SPAN_VERIFIED (not semantic truth!)
            prop_ok = dict(base_prop)
            prop_ok["v1_source_claims"] = [base_prop["v1_source_claims"][0]]
            r_ok = verify_proposal_record(prop_ok, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_ok.final_verdict, "CONSISTENT")
            self.assertEqual(r_ok.evidence_grounding_status, "EXACT_SPAN_VERIFIED")

            # Case D (Astra Falsification Guard): Exact slice + totally unrelated AST must NEVER claim semantic entailment!
            prop_unrel = dict(prop_ok)
            prop_unrel["v1_source_claims"] = [formula_to_dict(Atom("moon_made_of_cheese"))]
            r_unrel = verify_proposal_record(prop_unrel, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_unrel.evidence_grounding_status, "EXACT_SPAN_VERIFIED")
            self.assertNotIn("SEMANTIC", r_unrel.evidence_grounding_status)
            self.assertNotIn("PROVEN_TRUE", r_unrel.gate_status)

    def test_tb2_anchored_v1_detects_revision_mismatch_and_non_bmp_utf16_offset_error(self) -> None:
        import hashlib
        import tempfile
        from logos_engine.universal_pipeline import load_trusted_corpus_index

        with tempfile.TemporaryDirectory() as tmp:
            mp, cdir, txt = self._build_temp_anchored_corpus(tmp)
            idx = load_trusted_corpus_index(mp, cdir, audit_profile="anchored-v1", as_of="2026-11-10T00:00:00Z")
            q = "实验批次A合格率98%"
            true_st = txt.index(q)  # after '🧪', UTF-16 offset would be true_st + 1!
            true_en = true_st + len(q)

            # Wrong revision_id -> EXACT_SOURCE_REF_UNPROVEN
            p_bad_rev = {
                "sample_id": "bad_rev",
                "lang": "zh",
                "text_v1": txt,
                "text_v2": "",
                "v1_span_offsets": [
                    {
                        "span_id": "s1",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-999",
                        "start": true_st,
                        "end": true_en,
                        "quote": q,
                        "quote_sha256": hashlib.sha256(q.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    }
                ],
                "v1_source_claims": [formula_to_dict(Atom("ok"))],
                "evidence_bindings": [{"target_ptr": "v1_source_claims[0]", "span_ids": ["s1"]}],
            }
            r_rev = verify_proposal_record(p_bad_rev, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_rev.gate_status, "EXACT_SOURCE_REF_UNPROVEN")

            # UTF-16 shifted offset (+1 because of '🧪') -> REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH
            p_utf16 = dict(p_bad_rev)
            p_utf16["v1_span_offsets"] = [
                {
                    **p_bad_rev["v1_span_offsets"][0],
                    "revision_id": "rev-1",
                    "start": true_st + 1,
                    "end": true_en + 1,
                }
            ]
            r_u16 = verify_proposal_record(p_utf16, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_u16.gate_status, "REJECTED_CORPUS_HASH_OR_OFFSET_MISMATCH")

    def test_tb2_anchored_v1_blocks_headline_masquerading_as_body_and_translation_as_primary(self) -> None:
        import hashlib
        import tempfile
        from logos_engine.universal_pipeline import load_trusted_corpus_index

        with tempfile.TemporaryDirectory() as tmp:
            mp, cdir, txt = self._build_temp_anchored_corpus(tmp)
            idx = load_trusted_corpus_index(mp, cdir, audit_profile="anchored-v1", as_of="2026-11-10T00:00:00Z")
            hq = "标题：全面突破"
            p_head = {
                "sample_id": "head_as_body",
                "lang": "zh",
                "text_v1": txt,
                "text_v2": "",
                "v1_span_offsets": [
                    {
                        "span_id": "sh",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-1",
                        "segment_id": "seg_head",
                        "start": 0,
                        "end": len(hq),
                        "quote": hq,
                        "quote_sha256": hashlib.sha256(hq.encode("utf-8")).hexdigest(),
                        "source_kind": "headline",
                        "original_lang": "zh",
                    }
                ],
                "v1_source_claims": [formula_to_dict(Atom("breakthrough"))],
                "evidence_bindings": [{"target_ptr": "v1_source_claims[0]", "span_ids": ["sh"]}],
            }
            r_head = verify_proposal_record(p_head, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_head.gate_status, "EXACT_SOURCE_REF_UNPROVEN")

            # Translation masquerading as original language evidence -> EXACT_SOURCE_REF_UNPROVEN
            bq = "实验批次A合格率98%"
            bst = txt.index(bq)
            p_tr = {
                "sample_id": "tr_as_primary",
                "lang": "zh",
                "text_v1": txt,
                "text_v2": "",
                "v1_span_offsets": [
                    {
                        "span_id": "st",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-1",
                        "start": bst,
                        "end": bst + len(bq),
                        "quote": bq,
                        "quote_sha256": hashlib.sha256(bq.encode("utf-8")).hexdigest(),
                        "source_kind": "translation",
                        "original_lang": "en",
                    }
                ],
                "v1_source_claims": [formula_to_dict(Atom("ok"))],
                "evidence_bindings": [{"target_ptr": "v1_source_claims[0]", "span_ids": ["st"]}],
            }
            r_tr = verify_proposal_record(p_tr, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_tr.gate_status, "EXACT_SOURCE_REF_UNPROVEN")

    def test_tb2_corpus_rights_denied_and_as_of_cutoff_perform_zero_payload_reads(self) -> None:
        import hashlib
        import json
        import tempfile
        from logos_engine.universal_pipeline import CorpusGovernanceError, load_trusted_corpus_index

        with tempfile.TemporaryDirectory() as tmp:
            mp, cdir, _ = self._build_temp_anchored_corpus(tmp)
            reads: dict[str, int] = {}
            idx = load_trusted_corpus_index(
                mp, cdir, audit_profile="anchored-v1", as_of="2026-11-10T00:00:00Z", read_counter=reads
            )
            # Forbidden, future, and evidence-spans-only clean files MUST have ZERO disk reads!
            self.assertEqual(reads.get("DOC_FORBIDDEN", 0), 0)
            self.assertEqual(reads.get("DOC_FUTURE", 0), 0)
            self.assertEqual(reads.get("DOC_SPANS_ONLY", 0), 0)
            # Distinct occurrences of same content stay separate; 1 primary + 2 proven reposts = 1 proven chain!
            self.assertIn("DOC_PRIMARY", idx)
            self.assertIn("DOC_REPOST_1", idx)
            self.assertEqual(idx["DOC_PRIMARY"]["corpus_proven_independent_chains"], 1)

            # Referencing DOC_FORBIDDEN -> SOURCE_RIGHTS_DENIED (even though available_at was 2026-10-01 < as_of!)
            r_forb = verify_proposal_record(
                {
                    "sample_id": "try_forb",
                    "lang": "zh",
                    "text_v1": "",
                    "text_v2": "",
                    "v1_span_offsets": [
                        {
                            "span_id": "sf",
                            "doc_id": "DOC_FORBIDDEN",
                            "revision_id": "rev-2",
                            "start": 0,
                            "end": 2,
                            "quote": "机密",
                            "quote_sha256": hashlib.sha256("机密".encode("utf-8")).hexdigest(),
                            "source_kind": "body",
                            "original_lang": "zh",
                        }
                    ],
                    "v1_source_claims": [formula_to_dict(Atom("x"))],
                    "evidence_bindings": [{"target_ptr": "v1_source_claims[0]", "span_ids": ["sf"]}],
                },
                trusted_corpus=idx,
                audit_profile="anchored-v1",
            )
            self.assertEqual(r_forb.gate_status, "SOURCE_RIGHTS_DENIED")

            # Referencing DOC_FUTURE -> SOURCE_NOT_AVAILABLE_AS_OF
            r_fut = verify_proposal_record(
                {
                    "sample_id": "try_fut",
                    "lang": "zh",
                    "text_v1": "",
                    "text_v2": "",
                    "v1_span_offsets": [
                        {
                            "span_id": "su",
                            "doc_id": "DOC_FUTURE",
                            "revision_id": "rev-1",
                            "start": 0,
                            "end": 2,
                            "quote": "未来",
                            "quote_sha256": hashlib.sha256("未来".encode("utf-8")).hexdigest(),
                            "source_kind": "body",
                            "original_lang": "zh",
                        }
                    ],
                    "v1_source_claims": [formula_to_dict(Atom("x"))],
                    "evidence_bindings": [{"target_ptr": "v1_source_claims[0]", "span_ids": ["su"]}],
                },
                trusted_corpus=idx,
                audit_profile="anchored-v1",
            )
            self.assertEqual(r_fut.gate_status, "SOURCE_NOT_AVAILABLE_AS_OF")

            # Referencing DOC_SPANS_ONLY via approved segment works with zero full-file read!
            sq = "仅获片段授权的核准引文。"
            r_sp = verify_proposal_record(
                {
                    "sample_id": "try_span_only",
                    "lang": "zh",
                    "text_v1": "",
                    "text_v2": "",
                    "v1_span_offsets": [
                        {
                            "span_id": "ss",
                            "doc_id": "DOC_SPANS_ONLY",
                            "revision_id": "rev-1",
                            "segment_id": "approved_seg_1",
                            "start": 0,
                            "end": len(sq),
                            "quote": sq,
                            "quote_sha256": hashlib.sha256(sq.encode("utf-8")).hexdigest(),
                            "source_kind": "body",
                            "original_lang": "zh",
                        }
                    ],
                    "v1_source_claims": [formula_to_dict(Atom("approved_fact"))],
                    "evidence_bindings": [{"target_ptr": "v1_source_claims[0]", "span_ids": ["ss"]}],
                },
                trusted_corpus=idx,
                audit_profile="anchored-v1",
            )
            self.assertEqual(r_sp.final_verdict, "CONSISTENT")
            self.assertEqual(reads.get("DOC_SPANS_ONLY", 0), 0)

            # Lineage cycle in manifest -> REJECTED_LINEAGE_CYCLE
            cyc_data = json.loads(mp.read_text(encoding="utf-8"))
            cyc_data["documents"][0]["upstream_ref"] = "DOC_REPOST_2"
            mp_cyc = mp.parent / "cyc_manifest.json"
            mp_cyc.write_text(json.dumps(cyc_data, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(CorpusGovernanceError) as ctx:
                load_trusted_corpus_index(mp_cyc, cdir, audit_profile="anchored-v1")
            self.assertEqual(ctx.exception.code, "REJECTED_LINEAGE_CYCLE")


class TestTracerBullet3AttemptReceiptAndComparisonProtocol(unittest.TestCase):
    def test_tb3_attempt_receipt_enforces_xor_and_blocks_failed_receipt_and_keeps_blind_08_10_rejected(self) -> None:
        import hashlib
        import json
        from pathlib import Path
        from logos_engine.universal_pipeline import verify_proposal_jsonl

        prop_body = {
            "sample_id": "rcpt_test",
            "lang": "en",
            "text_v1": "Alpha holds.",
            "text_v2": "Beta holds.",
            "v1_spans": ["Alpha holds"],
            "v2_spans": ["Beta holds"],
            "v1_source_claims": [formula_to_dict(Atom("alpha"))],
            "v2_source_claims": [formula_to_dict(Atom("beta"))],
        }
        body_sha = hashlib.sha256(json.dumps(prop_body, sort_keys=True).encode("utf-8")).hexdigest()
        in_sha = hashlib.sha256(b"prompt").hexdigest()
        pr_sha = hashlib.sha256(b"proto").hexdigest()

        # 1) Failed model receipt MUST NEVER support a proposal (closes failed-receipt claim bug)
        p_failed = {
            **prop_body,
            "attempt_receipt": {
                "request_id": "req_1",
                "input_sha256": in_sha,
                "protocol_sha256": pr_sha,
                "model_version": "gpt-6.2-sol",
                "attempt_index": 1,
                "accepted_proposal_sha256": None,
                "failure_code": "JSON_TRUNCATED",
            },
        }
        r_fail = verify_proposal_record(p_failed)
        self.assertEqual(r_fail.gate_status, "REJECTED_FAILED_ATTEMPT_RECEIPT")
        self.assertEqual(r_fail.final_verdict, "ABSTAIN_INVALID_PROPOSAL")

        # 2) Both accepted_proposal_sha256 and failure_code set -> violates XOR invariant!
        p_both = {
            **prop_body,
            "attempt_receipt": {
                "request_id": "req_2",
                "input_sha256": in_sha,
                "protocol_sha256": pr_sha,
                "model_version": "gpt-6.2-sol",
                "attempt_index": 1,
                "accepted_proposal_sha256": body_sha,
                "failure_code": "ERR",
            },
        }
        r_both = verify_proposal_record(p_both)
        self.assertEqual(r_both.gate_status, "REJECTED_INVALID_ATTEMPT_RECEIPT")

        # 3) Valid attempt receipt passes cleanly
        p_ok = {
            **prop_body,
            "attempt_receipt": {
                "request_id": "req_3",
                "input_sha256": in_sha,
                "protocol_sha256": pr_sha,
                "model_version": "gpt-6.2-sol",
                "attempt_index": 2,
                "accepted_proposal_sha256": body_sha,
                "failure_code": None,
            },
        }
        r_ok = verify_proposal_record(p_ok)
        self.assertEqual(r_ok.final_verdict, "CONSISTENT")

        # 4) Malformed JSON lines in batch JSONL remain strictly rejected fail-closed
        import tempfile as _tmp

        with _tmp.TemporaryDirectory() as td_m:
            q_path = Path(td_m) / "malformed_batch.jsonl"
            valid_line = json.dumps(p_ok)
            lines = [valid_line] * 7 + ["{truncated_json_line_8"] + [valid_line] + ["not_json_line_10"]
            q_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            batch_rep = verify_proposal_jsonl(q_path)
        by_id = {r["sample_id"]: r for r in batch_rep["results"]}
        self.assertEqual(by_id["line_8"]["gate_status"], "REJECTED_MALFORMED_RECORD")
        self.assertEqual(by_id["line_10"]["gate_status"], "REJECTED_MALFORMED_RECORD")

    def test_tb3_compliance_query_separates_deontic_and_says_breach_from_literal_consistency(self) -> None:
        from logos_engine.l0_calculus import ModalKind, ModalOp, Says

        f_forbid = ModalOp(ModalKind.DEONTIC_OBLIGATORY, Not(Atom("hold_sub_ig", (Const("fund_A"),))))
        f_actual = Atom("hold_sub_ig", (Const("fund_A"),))

        base_deontic = {
            "sample_id": "deontic_05_vs_21",
            "lang": "zh",
            "text_v1": "基金章程规定严禁持有低于投资级债券。",
            "text_v2": "季报披露本基金持有BB级高收益债。",
            "v1_spans": ["严禁持有低于投资级债券"],
            "v2_spans": ["持有BB级高收益债"],
            "v1_source_claims": [formula_to_dict(f_forbid)],
            "v2_source_claims": [formula_to_dict(f_actual)],
        }
        # Under joint_consistency (negative control BLIND_21), O(¬P) and P are jointly satisfiable -> CONSISTENT!
        r_joint = verify_proposal_record({**base_deontic, "comparison": {"kind": "joint_consistency"}})
        self.assertEqual(r_joint.final_verdict, "CONSISTENT")

        # Under explicit compliance query (BLIND_05), norm body ¬P clashes with actual P -> COMPLIANCE_VIOLATION!
        r_comp = verify_proposal_record(
            {
                **base_deontic,
                "comparison": {"kind": "compliance", "focus_ptr": "v1_source_claims[0]"},
            }
        )
        self.assertEqual(r_comp.verdict_without_bridge, "CONSISTENT")
        self.assertEqual(r_comp.final_verdict, "COMPLIANCE_VIOLATION")
        self.assertEqual(r_comp.stratified_verdict, "NORMATIVE_COMPLIANCE_VIOLATION")

        # Same separation for Says commitment + lexical bridge (BLIND_07 vs BLIND_19)
        x = Var("x", "Item")
        p_says = {
            "sample_id": "says_07_vs_19",
            "lang": "zh",
            "text_v1": "包装正面宣称本品零糖。",
            "text_v2": "配料表显示含有蔗糖。",
            "v1_spans": ["宣称本品零糖"],
            "v2_spans": ["含有蔗糖"],
            "v1_source_claims": [formula_to_dict(Says("pkg_label", Atom("zero_sugar", (Const("drink_1", "Item"),))))],
            "v2_source_claims": [formula_to_dict(Atom("contains_sucrose", (Const("drink_1", "Item"),)))],
            "candidate_bridges": [
                formula_to_dict(
                    ForAll("x", "Item", Implies(Atom("contains_sucrose", (x,)), Not(Atom("zero_sugar", (x,)))))
                )
            ],
            "comparison": {"kind": "compliance", "focus_ptr": "v1_source_claims[0]"},
        }
        r_says = verify_proposal_record(p_says)
        self.assertEqual(r_says.verdict_without_bridge, "CONSISTENT")
        self.assertEqual(r_says.final_verdict, "COMPLIANCE_VIOLATION")
        self.assertEqual(r_says.stratified_verdict, "NORMATIVE_COMPLIANCE_VIOLATION")

        # Unknown query kind -> UNSUPPORTED_QUERY_KIND
        r_unsup = verify_proposal_record({**base_deontic, "comparison": {"kind": "causal_discovery"}})
        self.assertEqual(r_unsup.gate_status, "UNSUPPORTED_QUERY_KIND")
        self.assertEqual(r_unsup.final_verdict, "ABSTAIN_UNSUPPORTED")

    def test_tb3_required_identity_pairs_distinguishes_mandatory_coreference_from_independent_existentials(
        self,
    ) -> None:
        x = Var("x", "Center")
        p_existential = {
            "sample_id": "blind_22_existential",
            "lang": "zh",
            "text_v1": "部分数据中心已启用液冷。",
            "text_v2": "部分数据中心尚未启用液冷。",
            "v1_spans": ["部分数据中心已启用液冷"],
            "v2_spans": ["部分数据中心尚未启用液冷"],
            "v1_source_claims": [formula_to_dict(Exists("x", "Center", Atom("liquid_cooled", (x,))))],
            "v2_source_claims": [formula_to_dict(Exists("x", "Center", Not(Atom("liquid_cooled", (x,)))))],
            "comparison": {"kind": "joint_consistency", "required_identity_pairs": []},
        }
        r_22 = verify_proposal_record(
            p_existential,
            expected_comparison={"kind": "joint_consistency", "required_identity_pairs": []},
        )
        self.assertEqual(r_22.final_verdict, "CONSISTENT")

        # Mandatory identity pair unresolved (BLIND_14..16) -> ABSTAIN_MISSING_COREFERENCE
        p_14 = {
            **p_existential,
            "sample_id": "blind_14_coref",
            "comparison": {
                "kind": "joint_consistency",
                "required_identity_pairs": [
                    {"pair_id": "case_target", "v1_entity": "某被罚企业", "v2_entity": "甲公司", "status": "unresolved"}
                ],
            },
        }
        r_14 = verify_proposal_record(p_14)
        self.assertEqual(r_14.gate_status, "ABSTAINED_UNRESOLVED_COREFERENCE")
        self.assertEqual(r_14.final_verdict, "ABSTAIN_MISSING_COREFERENCE")

        # Proposer tampers with host-frozen query kind -> REJECTED_QUERY_PROTOCOL_MISMATCH
        r_tamper = verify_proposal_record(
            p_existential,
            expected_comparison={"kind": "compliance", "focus_ptr": "v1_source_claims[0]"},
        )
        self.assertEqual(r_tamper.gate_status, "REJECTED_QUERY_PROTOCOL_MISMATCH")
        self.assertEqual(r_tamper.final_verdict, "ABSTAIN_INVALID_PROPOSAL")

    def test_tb3_scenario_feasibility_rejects_unproven_or_swapped_bound_and_part_roles(self) -> None:
        # Reproduces BLIND_13 swapped bound (38200) vs part (4500)
        p_swapped = {
            "sample_id": "blind_13_swapped",
            "lang": "zh",
            "text_v1": "高血压门诊慢特病统筹基金年度最高支付限额为4500元。",
            "text_v2": "张某全年住院及门诊合计发生医疗总费用38200元。",
            "v1_spans": ["最高支付限额为4500元"],
            "v2_spans": ["医疗总费用38200元"],
            "conservation_ledgers": [
                {
                    "ledger_id": "swapped_led",
                    "ledger_kind": "counterfactual_scenario",
                    "unit": "CNY",
                    "total_bound": 38200,
                    "parts": [{"name": "cap", "value": 4500, "claim_id": "c1"}],
                }
            ],
            "comparison": {
                "kind": "scenario_feasibility",
                "quantity_roles": [
                    {
                        "ledger_id": "swapped_led",
                        "bound_ref": {"value": 38200, "declared_role": "demand_or_part"},
                        "part_refs": [{"value": 4500, "declared_role": "upper_bound"}],
                        "scenario_assumption_ref": "assume_all_covered_by_cap",
                    }
                ],
            },
        }
        r_swap = verify_proposal_record(p_swapped)
        self.assertEqual(r_swap.gate_status, "ABSTAIN_QUANTITY_ROLE_UNPROVEN")
        self.assertEqual(r_swap.final_verdict, "ABSTAIN_QUANTITY_ROLE_UNPROVEN")

        # Properly aligned bound_ref (4500 upper_bound) vs part_ref (38200 demand_or_part) -> QUANTITATIVE_SCENARIO_INFEASIBLE
        p_aligned = {
            **p_swapped,
            "sample_id": "blind_13_aligned",
            "conservation_ledgers": [
                {
                    "ledger_id": "aligned_led",
                    "ledger_kind": "counterfactual_scenario",
                    "unit": "CNY",
                    "total_bound": 4500,
                    "parts": [{"name": "total_spend", "value": 38200, "claim_id": "c1"}],
                }
            ],
            "comparison": {
                "kind": "scenario_feasibility",
                "quantity_roles": [
                    {
                        "ledger_id": "aligned_led",
                        "bound_ref": {"value": 4500, "declared_role": "upper_bound"},
                        "part_refs": [{"value": 38200, "declared_role": "demand_or_part"}],
                        "scenario_assumption_ref": "assume_all_covered_by_cap",
                    }
                ],
            },
        }
        r_ok = verify_proposal_record(p_aligned)
        self.assertEqual(r_ok.final_verdict, "QUANTITATIVE_SCENARIO_INFEASIBLE")


class TestTracerBullet4BridgeDereferenceAndReplayReceipts(unittest.TestCase):
    def test_tb4_bridge_dereference_falsification_same_forall_bridge_under_three_credentials(self) -> None:
        import hashlib
        import tempfile
        from logos_engine.json_ast import canonical_formula_sha256
        from logos_engine.universal_pipeline import load_trusted_corpus_index

        with tempfile.TemporaryDirectory() as tmp:
            mp, cdir, txt = TestTracerBullet2AnchoredEvidenceAndCorpusRights()._build_temp_anchored_corpus(tmp)
            idx = load_trusted_corpus_index(mp, cdir, audit_profile="anchored-v1", as_of="2026-11-10T00:00:00Z")

            q1 = "实验批次A合格率98%"
            st1 = txt.index(q1)
            q2 = "甲组60件"
            st2 = txt.index(q2)

            x = Var("x", "Substance")
            f_v1 = Atom("contains_toluene", (Const("sample_1", "Substance"),))
            f_v2 = Atom("btex_free", (Const("sample_1", "Substance"),))
            forall_bridge = ForAll(
                "x", "Substance", Implies(Atom("contains_toluene", (x,)), Not(Atom("btex_free", (x,))))
            )
            b_sha = canonical_formula_sha256(forall_bridge)

            base_anchored = {
                "sample_id": "forall_cred_test",
                "lang": "zh",
                "text_v1": txt,
                "text_v2": txt,
                "v1_span_offsets": [
                    {
                        "span_id": "sv1",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-1",
                        "start": st1,
                        "end": st1 + len(q1),
                        "quote": q1,
                        "quote_sha256": hashlib.sha256(q1.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    }
                ],
                "v2_span_offsets": [
                    {
                        "span_id": "sv2",
                        "doc_id": "DOC_REPOST_1",
                        "revision_id": "rev-1",
                        "start": st2,
                        "end": st2 + len(q2),
                        "quote": q2,
                        "quote_sha256": hashlib.sha256(q2.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    }
                ],
                "v1_source_claims": [formula_to_dict(f_v1)],
                "v2_source_claims": [formula_to_dict(f_v2)],
                "candidate_bridges": [formula_to_dict(forall_bridge)],
                "evidence_bindings": [
                    {"target_ptr": "v1_source_claims[0]", "span_ids": ["sv1"]},
                    {"target_ptr": "v2_source_claims[0]", "span_ids": ["sv2"]},
                ],
            }

            # (A) Bare ForAll bridge with NO bridge_specs/rule_ref -> MUST NOT auto-promote to axiom!
            r_unproven = verify_proposal_record(base_anchored, trusted_corpus=idx, audit_profile="anchored-v1")
            self.assertEqual(r_unproven.gate_status, "BRIDGE_BASIS_UNPROVEN")
            self.assertEqual(r_unproven.final_verdict, "ABSTAIN_INVALID_PROPOSAL")

            # (B) Same ForAll bridge dereferenced against host-controlled `trusted_rules`
            trusted_rules = {
                "CHEM_BTEX_01": {
                    "rule_id": "CHEM_BTEX_01",
                    "basis_kind": "sourced_rule",
                    "formula": formula_to_dict(forall_bridge),
                    "formula_sha256": b_sha,
                }
            }
            p_sourced = {
                **base_anchored,
                "bridge_specs": [
                    {
                        "bridge_ptr": "candidate_bridges[0]",
                        "basis_kind": "sourced_rule",
                        "rule_ref": "CHEM_BTEX_01",
                        "formula_sha256": b_sha,
                    }
                ],
            }
            r_sourced = verify_proposal_record(
                p_sourced, trusted_corpus=idx, audit_profile="anchored-v1", trusted_rules=trusted_rules
            )
            self.assertEqual(r_sourced.verdict_without_bridge, "CONSISTENT")
            self.assertEqual(r_sourced.verdict_with_bridge, "INCONSISTENT")
            self.assertEqual(r_sourced.stratified_verdict, "SOURCED_RULE_OR_AXIOM_CONFLICT")
            self.assertEqual(r_sourced.final_verdict, "CONFLICT_ONLY_WITH_BRIDGE")

            # (C) Exact same ForAll bridge submitted as explicit `analyst_hypothesis` -> same math, different provenance verdict!
            p_hyp = {
                **base_anchored,
                "bridge_specs": [
                    {
                        "bridge_ptr": "candidate_bridges[0]",
                        "basis_kind": "analyst_hypothesis",
                        "rule_ref": None,
                        "formula_sha256": b_sha,
                    }
                ],
            }
            r_hyp = verify_proposal_record(
                p_hyp, trusted_corpus=idx, audit_profile="anchored-v1", trusted_rules=trusted_rules
            )
            self.assertEqual(r_hyp.verdict_without_bridge, "CONSISTENT")
            self.assertEqual(r_hyp.verdict_with_bridge, "INCONSISTENT")
            self.assertEqual(r_hyp.stratified_verdict, "ANALYST_ASSUMPTION_CONFLICT")
            self.assertEqual(r_hyp.final_verdict, "ANALYST_ASSUMPTION_CONFLICT")

            # (D) Mixed bridge set: harmless sourced rule + conflict-causing analyst hypothesis -> ANALYST_ASSUMPTION_CONFLICT
            harmless_rule = ForAll(
                "x", "Substance", Implies(Atom("contains_toluene", (x,)), Atom("organic_compound", (x,)))
            )
            h_sha = canonical_formula_sha256(harmless_rule)
            trusted_rules["CHEM_ORG_02"] = {
                "rule_id": "CHEM_ORG_02",
                "basis_kind": "sourced_rule",
                "formula": formula_to_dict(harmless_rule),
                "formula_sha256": h_sha,
            }
            p_mixed = {
                **base_anchored,
                "candidate_bridges": [formula_to_dict(harmless_rule), formula_to_dict(forall_bridge)],
                "bridge_specs": [
                    {
                        "bridge_ptr": "candidate_bridges[0]",
                        "basis_kind": "sourced_rule",
                        "rule_ref": "CHEM_ORG_02",
                        "formula_sha256": h_sha,
                    },
                    {
                        "bridge_ptr": "candidate_bridges[1]",
                        "basis_kind": "analyst_hypothesis",
                        "rule_ref": None,
                        "formula_sha256": b_sha,
                    },
                ],
            }
            r_mixed = verify_proposal_record(
                p_mixed, trusted_corpus=idx, audit_profile="anchored-v1", trusted_rules=trusted_rules
            )
            self.assertEqual(r_mixed.stratified_verdict, "ANALYST_ASSUMPTION_CONFLICT")
            self.assertEqual(r_mixed.final_verdict, "ANALYST_ASSUMPTION_CONFLICT")

    def test_tb4_replayable_typed_model_receipt_roundtrips_without_speaker_collision_and_never_fakes_unsat_or_undetermined(
        self,
    ) -> None:
        from logos_engine.json_ast import countermodel_from_dict
        from logos_engine.l0_calculus import Says, eval_in_model, verify_countermodel_well_formed

        p = Atom("p")
        s_plain = Says('["alice", "e1"]', p, event_id=None)
        s_event = Says("alice", Not(p), event_id="e1")

        # 1) SAT exports a typed model that roundtrips and independently evaluates to True
        r_sat = verify_proposal_record({
            "sample_id": "sat_replay",
            "lang": "en",
            "text_v1": "Plain speaker says p.",
            "text_v2": "Indexed speaker says not p.",
            "v1_spans": ["says p"],
            "v2_spans": ["says not p"],
            "v1_source_claims": [formula_to_dict(s_plain)],
            "v2_source_claims": [formula_to_dict(s_event)],
        })
        self.assertEqual(r_sat.final_verdict, "CONSISTENT")
        wb_rcpt = r_sat.solver_receipts["without_bridge"]
        self.assertEqual(wb_rcpt["witness_kind"], "TYPED_FINITE_MODEL")
        cm = countermodel_from_dict(wb_rcpt["typed_model"])
        ok_wf, msg_wf = verify_countermodel_well_formed(cm)
        self.assertTrue(ok_wf, msg=msg_wf)
        self.assertTrue(eval_in_model(cm, cm.root_world, s_plain))
        self.assertTrue(eval_in_model(cm, cm.root_world, s_event))

        # 2a) Narrow propositional UNSAT exports INDEPENDENTLY_VERIFIED_TABLEAU_CLOSURE
        r_unsat = verify_proposal_record({
            "sample_id": "unsat_replay",
            "lang": "en",
            "text_v1": "p holds.",
            "text_v2": "not p holds.",
            "v1_spans": ["p holds"],
            "v2_spans": ["not p holds"],
            "v1_source_claims": [formula_to_dict(p)],
            "v2_source_claims": [formula_to_dict(Not(p))],
        })
        self.assertEqual(r_unsat.final_verdict, "CONFLICT_LITERAL")
        unsat_rcpt = r_unsat.solver_receipts["without_bridge"]
        self.assertEqual(unsat_rcpt["witness_kind"], "INDEPENDENTLY_VERIFIED_TABLEAU_CLOSURE")
        self.assertTrue(unsat_rcpt["solver_config"]["independent_proof_cert"])
        self.assertIsNone(unsat_rcpt["typed_model"])
        self.assertEqual(len(unsat_rcpt["effective_input_hash"]), 64)

        # 2b) Modal UNSAT outside v1 proof fragment honestly exports RECOMPUTABLE_UNSAT_INPUT (independent_proof_cert=False)
        r_modal_unsat = verify_proposal_record({
            "sample_id": "modal_unsat_replay",
            "lang": "en",
            "text_v1": "Speaker says p.",
            "text_v2": "Speaker does not say p.",
            "v1_spans": ["Speaker says p"],
            "v2_spans": ["Speaker does not say p"],
            "v1_source_claims": [formula_to_dict(Says("alice", p))],
            "v2_source_claims": [formula_to_dict(Not(Says("alice", p)))],
        })
        self.assertEqual(r_modal_unsat.final_verdict, "CONFLICT_LITERAL")
        modal_rcpt = r_modal_unsat.solver_receipts["without_bridge"]
        self.assertEqual(modal_rcpt["witness_kind"], "RECOMPUTABLE_UNSAT_INPUT")
        self.assertFalse(modal_rcpt["solver_config"]["independent_proof_cert"])

        # 3) UNDETERMINED exports HORIZON_UNDETERMINED with typed_model=None
        t_fms = _undetermined_tournament_formulas()
        r_und = verify_proposal_record({
            "sample_id": "und_replay",
            "lang": "en",
            "text_v1": "Tournament axioms.",
            "text_v2": "Check.",
            "v1_spans": ["Tournament axioms"],
            "v2_spans": ["Check"],
            "v1_source_claims": [formula_to_dict(f) for f in t_fms],
            "v2_source_claims": [formula_to_dict(Atom("obs"))],
        })
        self.assertEqual(r_und.final_verdict, "UNDETERMINED")
        self.assertEqual(r_und.solver_receipts["without_bridge"]["witness_kind"], "HORIZON_UNDETERMINED")
        self.assertIsNone(r_und.solver_receipts["without_bridge"]["typed_model"])

    def test_tb4_cli_anchored_v1_with_trusted_rules_and_academic_l0_isolation(self) -> None:
        import contextlib
        import hashlib
        import io
        import json
        import tempfile
        from pathlib import Path
        from logos_engine.cli import main as cli_main
        from logos_engine.json_ast import canonical_formula_sha256

        with tempfile.TemporaryDirectory() as tmp:
            mp, _, txt = TestTracerBullet2AnchoredEvidenceAndCorpusRights()._build_temp_anchored_corpus(tmp)
            q1 = "实验批次A合格率98%"
            st1 = txt.index(q1)
            x = Var("x", "Substance")
            forall_b = ForAll("x", "Substance", Implies(Atom("a", (x,)), Not(Atom("b", (x,)))))
            b_sha = canonical_formula_sha256(forall_b)

            rules_file = Path(tmp) / "rules.json"
            rules_file.write_text(
                json.dumps(
                    {
                        "R1": {
                            "rule_id": "R1",
                            "basis_kind": "host_axiom",
                            "formula": formula_to_dict(forall_b),
                            "formula_sha256": b_sha,
                        }
                    },
                    ensure_ascii=False,
                ),
                encoding="utf-8",
            )
            prop_file = Path(tmp) / "prop.json"
            prop_obj = {
                "sample_id": "cli_anc_1",
                "lang": "zh",
                "text_v1": txt,
                "text_v2": txt,
                "v1_span_offsets": [
                    {
                        "span_id": "s1",
                        "doc_id": "DOC_PRIMARY",
                        "revision_id": "rev-1",
                        "start": st1,
                        "end": st1 + len(q1),
                        "quote": q1,
                        "quote_sha256": hashlib.sha256(q1.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    }
                ],
                "v2_span_offsets": [
                    {
                        "span_id": "s2",
                        "doc_id": "DOC_REPOST_1",
                        "revision_id": "rev-1",
                        "start": st1,
                        "end": st1 + len(q1),
                        "quote": q1,
                        "quote_sha256": hashlib.sha256(q1.encode("utf-8")).hexdigest(),
                        "source_kind": "body",
                        "original_lang": "zh",
                    }
                ],
                "v1_source_claims": [formula_to_dict(Atom("a", (Const("k", "Substance"),)))],
                "v2_source_claims": [formula_to_dict(Atom("b", (Const("k", "Substance"),)))],
                "candidate_bridges": [formula_to_dict(forall_b)],
                "bridge_specs": [
                    {
                        "bridge_ptr": "candidate_bridges[0]",
                        "basis_kind": "host_axiom",
                        "rule_ref": "R1",
                        "formula_sha256": b_sha,
                    }
                ],
                "evidence_bindings": [
                    {"target_ptr": "v1_source_claims[0]", "span_ids": ["s1"]},
                    {"target_ptr": "v2_source_claims[0]", "span_ids": ["s2"]},
                ],
            }
            prop_file.write_text(json.dumps(prop_obj, ensure_ascii=False), encoding="utf-8")

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(
                    [
                        "--mode",
                        "full",
                        "--audit-profile",
                        "anchored-v1",
                        "--corpus-manifest",
                        str(mp),
                        "--trusted-rules",
                        str(rules_file),
                        "--verify-proposal",
                        str(prop_file),
                    ]
                )
            self.assertEqual(rc, 0)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["stratified_verdict"], "SOURCED_RULE_OR_AXIOM_CONFLICT")
            self.assertEqual(out["solver_receipts"]["with_bridge"]["used_rule_refs"], ["R1"])

            # academic-l0 must STILL refuse conservation_ledgers even under anchored-v1!
            prop_l3 = {
                **prop_obj,
                "conservation_ledgers": [
                    {
                        "ledger_id": "l",
                        "ledger_kind": "literal_partition",
                        "unit": "u",
                        "total_bound": 10,
                        "parts": [{"name": "p", "value": 5, "claim_id": "c"}],
                    }
                ],
                "evidence_bindings": [
                    *prop_obj["evidence_bindings"],
                    {"target_ptr": "conservation_ledgers[0].total_bound", "span_ids": ["s1"]},
                    {"target_ptr": "conservation_ledgers[0].parts[0].value", "span_ids": ["s2"]},
                ],
            }
            prop_file.write_text(json.dumps(prop_l3, ensure_ascii=False), encoding="utf-8")
            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                cli_main(
                    [
                        "--mode",
                        "academic-l0",
                        "--audit-profile",
                        "anchored-v1",
                        "--corpus-manifest",
                        str(mp),
                        "--trusted-rules",
                        str(rules_file),
                        "--verify-proposal",
                        str(prop_file),
                    ]
                )
            out2 = json.loads(buf2.getvalue())
            self.assertEqual(out2["gate_status"], "UNSUPPORTED_CONSERVATION_MODE")
            self.assertEqual(out2["final_verdict"], "ABSTAIN_UNSUPPORTED")


if __name__ == "__main__":
    unittest.main()
