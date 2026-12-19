# -*- coding: utf-8 -*-
"""CLI & One-Switch Academic Slice Entrypoint for Logos Modular Engine v0.2.

Supports two execution profiles from the exact same codebase:
- `--mode full` (default): All 5 layers active (`L0` Core Calculus + `L1` Evaporator/Accountability
  + `L2` Fallacy/Bridge Abduction + `L3` SQLite Cross-Turn Ledger + `L4` Multilingual Typology Packs).
- `--mode academic-l0`: Pure academic paper slice — exposes ONLY `L0` recursive attribution/scope
  calculus, multi-reading ambiguity preservation, and conservative purification check `Models(S) ⊆ Models(A)`,
  explicitly disabling `L2–L4` extra modules so paper experiments stay laser-focused!
"""
from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict

from .l0_calculus import (
    Atom,
    Const,
    Exists,
    ForAll,
    Not,
    Says,
    Var,
    check_conservative_purification,
    check_entailment,
)


@dataclass(frozen=True)
class EngineProfile:
    mode: str  # "full" or "academic-l0"
    enable_l1_evaporator: bool
    enable_l2_fallacy: bool
    enable_l3_ledger: bool
    enable_l4_multilingual: bool

    @classmethod
    def from_mode(cls, mode: str) -> "EngineProfile":
        if mode == "academic-l0":
            return cls("academic-l0", False, False, False, False)
        if mode == "full":
            return cls("full", True, True, True, True)
        raise ValueError(f"Unknown mode: {mode}")


def run_self_demo(mode: str) -> Dict[str, object]:
    profile = EngineProfile.from_mode(mode)
    summary: Dict[str, object] = {
        "engine_version": "1.0.0",
        "active_mode": profile.mode,
        "enabled_blades": {
            "L0_core_calculus": True,
            "L1_evaporator_accountability": profile.enable_l1_evaporator,
            "L2_fallacy_abduction": profile.enable_l2_fallacy,
            "L3_stateless_commitment_and_dung": profile.enable_l3_ledger,
            "L4_typology_packs": profile.enable_l4_multilingual,
            "reglint_structural_linter": profile.mode == "full",
            "compare_dual_formalizations": profile.mode == "full",
        },
    }

    # L0 Core Demo (always active in both modes):
    # 1) Scope distinction: ¬∀x Came(x) vs ∀x ¬Came(x)
    x = Var("x", "Person")
    not_all_came = Not(ForAll("x", "Person", Atom("came", (x,))))
    nobody_came = ForAll("x", "Person", Not(Atom("came", (x,))))
    scope_rec = check_entailment([not_all_came], nobody_came)

    # 2) Attribution isolation: Says(甲, Not(Believes_乙_Changed)) does NOT leak Changed into global facts
    leak_rec = check_entailment(
        [Says("甲", Atom("changed_ledger", (Const("丙"),)))],
        Atom("changed_ledger", (Const("丙"),)),
    )

    # 3) Conservative purification gate: `∃x:Swan White(x)` purified to `∀x:Swan White(x)` is caught!
    sx = Var("x", "Swan")
    ok_pur, cm_pur, msg_pur = check_conservative_purification(
        [Exists("x", "Swan", Atom("white", (sx,)))],
        [ForAll("x", "Swan", Atom("white", (sx,)))],
    )

    summary["L0_results"] = {
        "not_all_entails_nobody": scope_rec.verdict.value,
        "says_leaks_to_global_fact": leak_rec.verdict.value,
        "exists_to_forall_overcommitment_blocked": not ok_pur,
        "overcommitment_reason": msg_pur,
        "countermodel_sample": cm_pur.summary() if cm_pur else None,
    }

    if mode == "academic-l0":
        return summary

    # Lazy-import L1–L4 only in full mode
    from .compare import compare_formalizations
    from .invariants import (
        ConservationPart,
        DimensionalConservationLedger,
        TemporalConstraint,
    )
    from .l1_evaporator import (
        EventFrame,
        PredicateValency,
        RoleStatus,
        compile_event_frame,
        evaporate_boilerplate,
    )
    from .l2_fallacy import ProvenanceTag, StepNode, audit_argument_graph
    from .l3_ledger import LedgerClaim, audit_commitments
    from .l4_typology import (
        ClauseNegationPattern,
        compile_east_asian_bare_noun_subject,
        compile_negated_construction,
    )
    from .reglint import ClauseEntry, lint_clause_document

    # Full-Ship Blades Demo (L1 + L2 + Stateless L3 + L4 + Reglint + Compare):
    evap = evaporate_boilerplate("在当前行业快速发展的背景下，针对昨晚机房故障进行全面排查。综上所述，未来可期。")
    _, _, pr_inquiry = compile_event_frame(EventFrame(
        frame_id="pr_1",
        predicate="delete_audit_logs",
        valency=PredicateValency.AGENTIVE_ACTION,
        agent_status=RoleStatus.UNKNOWN_OMITTED,
        patient=Const("audit_logs", "Artifact"),
        source_span="审计日志昨晚已被清空。",
    ))
    _, rain_fm, rain_inquiry = compile_event_frame(EventFrame(
        frame_id="weather_1",
        predicate="rain",
        valency=PredicateValency.ZERO_VALENT_WEATHER,
        agent_status=RoleStatus.NOT_APPLICABLE,
        source_span="昨晚下雨了。",
    ))

    # L2 Moral-blackmail missing bridge synthesis
    you = Const("买方", "Person")
    prod = Const("保健品A", "Product")
    l2_rep = audit_argument_graph({
        "p1": StepNode("p1", Not(Atom("buy", (you, prod))), ProvenanceTag("assumed", "销售员")),
        "c5": StepNode("c5", Not(Atom("filial", (you,))), ProvenanceTag("derived", "销售员"), premise_ids=("p1",)),
    })

    # L3 Stateless multi-turn contradiction & conservation demo (zero SQLite!)
    zhang = Const("张三", "Person")
    l3_rep = audit_commitments(
        claims=[
            LedgerClaim("c1", "张三", 1, Not(Atom("met_lisi", (zhang,), event_id="mon")), "周一我没见李四"),
            LedgerClaim("c2", "张三", 2, Atom("met_lisi", (zhang,), event_id="mon"), "周一我和李四见了面"),
        ],
        temporal_constraints=[TemporalConstraint("t_mon", "<", "t_wed", "cal")],
        conservation_ledgers=[
            DimensionalConservationLedger(
                ledger_id="budget_pct",
                unit="%",
                total_bound=100.0,
                bound_source_id="b0",
                parts=(ConservationPart("A", 101.0, "c1"), ConservationPart("B", 0.0, "c2")),
            )
        ],
    )

    # L4 Turkish NC & Mandarin Bare Noun multi-reading
    tr_res = compile_negated_construction(
        "tr",
        ClauseNegationPattern.LICENSED_NEG_CONCORD,
        Exists("x", "Student", Atom("came", (Var("x", "Student"),))),
    )
    zh_bare = compile_east_asian_bare_noun_subject("b1", "zh", "Senior", "lower_bp", source_span="老年人喝这个降血压")

    # Reglint + Dual-Formalization Compare demo
    rl_rep = lint_clause_document([ClauseEntry("第1条", "参照第99条执行。")])
    cmp_rep = compare_formalizations([Atom("p", ())], [Not(Atom("p", ()))])

    summary["L1_evaporator"] = {
        "removed_chars": evap.removed_chars,
        "dehydrated_text": evap.dehydrated_text,
        "omitted_actor_caught": pr_inquiry.code if pr_inquiry else None,
        "weather_false_alarm": rain_inquiry is not None,
        "weather_formula": str(rain_fm),
    }
    summary["L2_fallacy"] = {
        "verdict": l2_rep.verdict.value,
        "synthesized_bridge": str(l2_rep.diagnostics[0].candidate_bridge) if l2_rep.diagnostics else None,
    }
    summary["L3_sqlite_ledger"] = {
        "verdict": l3_rep.verdict.value,
        "diagnostic_codes": [d.code for d in l3_rep.diagnostics],
        "conservation_minimal_witness": [
            d.minimal_witness_ids for d in l3_rep.diagnostics if d.code == "E05_CONSERVATION_OVERFLOW"
        ],
    }
    summary["L4_typology"] = {
        "turkish_nc_formula": str(tr_res.readings[0]),
        "zh_bare_noun_preserved_readings": [str(r) for r in zh_bare.readings],
    }
    summary["reglint"] = {
        "is_clean": rl_rep.is_clean,
        "diagnostic_codes": [d.code for d in rl_rep.diagnostics],
    }
    summary["compare"] = {
        "verdict": cmp_rep.verdict,
        "scenario_count": len(cmp_rep.difference_scenarios),
    }
    return summary


def _read_json_text(path: str) -> str:
    return Path(path).read_text(encoding="utf-8-sig")


def main(argv: list[str] | None = None) -> int:
    from dataclasses import asdict
    import sys as _sys

    for _stream in (_sys.stdout, _sys.stderr):
        if hasattr(_stream, "reconfigure"):
            try:
                _stream.reconfigure(encoding="utf-8")
            except (AttributeError, ValueError, OSError):
                pass

    raw_argv = list(_sys.argv[1:] if argv is None else argv)
    if raw_argv and raw_argv[0] == "mcp":
        from .mcp_server import serve_stdio
        return serve_stdio()
    if raw_argv and raw_argv[0] == "doctor":
        from .mcp_server import build_doctor_report
        doc_rep = build_doctor_report(allow_subprocess=True)
        print(json.dumps(doc_rep, ensure_ascii=False, indent=2))
        return 0
    if raw_argv and raw_argv[0] == "receipt":
        from .portable_receipts import main as _receipt_main
        return _receipt_main(raw_argv[1:])

    parser = argparse.ArgumentParser(description="Logos Modular Engine v1.0.0 Universal CLI")
    parser.add_argument(
        "--doctor",
        action="store_true",
        default=False,
        help="Print deterministic kernel & external solver capability report as JSON",
    )
    parser.add_argument(
        "--export-formal",
        nargs=2,
        metavar=("FORMAT", "QUERY_JSON"),
        default=None,
        help="Export JSON FOL query into `smtlib2`, `dimacs`, `tptp`, or `lean4`",
    )
    parser.add_argument(
        "--solve-hybrid",
        type=str,
        default=None,
        help="Solve JSON FOL query with Logos L0 first and escalate UNDETERMINED to Z3/cvc5",
    )
    parser.add_argument(
        "--cross-check-smt",
        type=str,
        default=None,
        help="Run Logos L0 and external SMT (`Z3`/`cvc5`) independently and verify agreement",
    )
    parser.add_argument(
        "--mode",
        choices=("full", "academic-l0"),
        default="full",
        help="Full detoxed mothership (`L0–L4` + `reglint` + `compare`) or pure `L0` paper slice",
    )
    parser.add_argument(
        "--corpus-manifest",
        type=str,
        default=None,
        help="Path to a SHA-256 verified corpus manifest JSON for exact offset grounding",
    )
    parser.add_argument(
        "--strict-governance",
        action="store_true",
        default=False,
        help="Enforce mandatory claim spatiotemporal metadata and block unlabeled ad-hoc ground bridges",
    )
    parser.add_argument(
        "--audit-profile",
        choices=("legacy-v04", "anchored-v1"),
        default="legacy-v04",
        help="Verification contract profile (`legacy-v04` default or `anchored-v1` item-anchored dereference)",
    )
    parser.add_argument(
        "--as-of",
        type=str,
        default=None,
        help="Optional ISO-8601 availability cutoff instant for `anchored-v1` corpus manifest loading",
    )
    parser.add_argument(
        "--trusted-rules",
        type=str,
        default=None,
        help="Path to host-controlled versioned rules JSON for `anchored-v1` bridge dereference",
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--verify-proposal",
        type=str,
        default=None,
        help="Path to a single JSON proposal object for deterministic L0/L3 verification",
    )
    group.add_argument(
        "--verify-proposal-jsonl",
        type=str,
        default=None,
        help="Path to a JSONL file of untrusted structured proposals for batch L0/L3 verification",
    )
    group.add_argument(
        "--lint-clauses",
        type=str,
        default=None,
        help="Path to a JSON clause/schedule document for deterministic structural & Decimal linting",
    )
    group.add_argument(
        "--compare-proposals",
        type=str,
        default=None,
        help="Path to a JSON pair of candidate L0 formalizations for symmetric-difference countermodel comparison",
    )
    group.add_argument(
        "--audit-xbrl-json",
        nargs=2,
        metavar=("REPORT_JSON", "RULES_JSON"),
        default=None,
        help="Audit an xBRL-JSON 1.0 report against a versioned Calculations 1.1 rule manifest",
    )
    group.add_argument(
        "--analyze-dmn",
        type=str,
        default=None,
        help="Statically analyze an OMG DMN 1.6/1.5 S-FEEL decision table XML",
    )
    group.add_argument(
        "--lint-akn",
        type=str,
        default=None,
        help="Lint an OASIS Akoma Ntoso (AKN 3.0/3.1/CSD03) legislative XML document",
    )
    group.add_argument(
        "--solve-af",
        type=str,
        default=None,
        help="Compute the Dung grounded extension of an ICCMA 2025/2027 `.af` argumentation file",
    )
    args = parser.parse_args(raw_argv)
    allow_l3 = args.mode == "full"

    if args.doctor:
        from .mcp_server import build_doctor_report
        print(json.dumps(build_doctor_report(allow_subprocess=True), ensure_ascii=False, indent=2))
        return 0

    if args.export_formal:
        from .json_ast import strict_json_loads
        from .mcp_server import dispatch_tool_call
        fmt, q_path = args.export_formal
        q_doc = strict_json_loads(_read_json_text(q_path))
        q_doc = dict(q_doc)
        q_doc["target_format"] = fmt
        res_exp = dispatch_tool_call("logos_export_formal", q_doc)
        sys.stdout.buffer.write(res_exp["artifact"].encode("utf-8"))
        sys.stdout.buffer.flush()
        return 0

    for path, tool, allow_subprocess in (
        (args.solve_hybrid, "logos_solve_hybrid", True),
        (args.cross_check_smt, "logos_cross_check_smt", True),
        (args.lint_clauses, "logos_lint_clauses", False),
        (args.compare_proposals, "logos_compare_formalizations", False),
    ):
        if path is None:
            continue
        from .json_ast import strict_json_loads
        from .mcp_server import dispatch_tool_call

        try:
            query = strict_json_loads(_read_json_text(path))
            report = dispatch_tool_call(tool, query, allow_subprocess=allow_subprocess)
        except (ValueError, OSError) as exc:
            print(f"ERROR [{type(exc).__name__}]: {exc}", file=sys.stderr)
            return 1
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return int(report.get("status") == "SOUNDNESS_MISMATCH")

    if args.audit_xbrl_json:
        from .upstream_core import UpstreamStandardError
        from .upstream_xbrl import audit_xbrl_json_calculations

        rep_path, man_path = args.audit_xbrl_json
        try:
            rep_x = audit_xbrl_json_calculations(
                _read_json_text(rep_path),
                _read_json_text(man_path),
            )
        except (UpstreamStandardError, ValueError, OSError) as exc:
            print(f"ERROR [{type(exc).__name__}]: {exc}", file=sys.stderr)
            return 1
        print(json.dumps(asdict(rep_x), ensure_ascii=False, indent=2))
        return 0

    if args.analyze_dmn:
        from .upstream_core import UpstreamStandardError
        from .upstream_dmn import analyze_dmn_decision_table

        try:
            rep_d = analyze_dmn_decision_table(Path(args.analyze_dmn).read_text(encoding="utf-8"))
        except (UpstreamStandardError, ValueError, OSError) as exc:
            print(f"ERROR [{type(exc).__name__}]: {exc}", file=sys.stderr)
            return 1
        print(json.dumps(asdict(rep_d), ensure_ascii=False, indent=2))
        return 0

    if args.lint_akn:
        from .upstream_core import UpstreamStandardError, lint_akoma_ntoso_xml

        try:
            rep_a = lint_akoma_ntoso_xml(Path(args.lint_akn).read_bytes().decode("utf-8"))
        except (UpstreamStandardError, ValueError, OSError) as exc:
            print(f"ERROR [{type(exc).__name__}]: {exc}", file=sys.stderr)
            return 1
        print(json.dumps(asdict(rep_a), ensure_ascii=False, indent=2))
        return 0

    if args.solve_af:
        from .upstream_core import UpstreamStandardError, solve_iccma_af

        try:
            rep_f = solve_iccma_af(Path(args.solve_af).read_text(encoding="utf-8"))
        except (UpstreamStandardError, ValueError, OSError) as exc:
            print(f"ERROR [{type(exc).__name__}]: {exc}", file=sys.stderr)
            return 1
        print(json.dumps(asdict(rep_f), ensure_ascii=False, indent=2))
        return 0

    if args.verify_proposal:
        from .json_ast import ASTValidationError, strict_json_loads
        from .universal_pipeline import (
            CorpusGovernanceError,
            UniversalVerificationResult,
            load_trusted_corpus_index,
            verify_proposal_record,
        )
        try:
            trusted = (
                load_trusted_corpus_index(
                    args.corpus_manifest, audit_profile=args.audit_profile, as_of=args.as_of
                )
                if args.corpus_manifest
                else None
            )
            tr_rules = (
                strict_json_loads(_read_json_text(args.trusted_rules))
                if args.trusted_rules
                else None
            )
            raw_obj = strict_json_loads(_read_json_text(args.verify_proposal))
            rep = verify_proposal_record(
                raw_obj,
                allow_l3=allow_l3,
                trusted_corpus=trusted,
                strict_governance=args.strict_governance,
                audit_profile=args.audit_profile,
                trusted_rules=tr_rules,
            )
        except CorpusGovernanceError as exc:
            rep = UniversalVerificationResult(
                sample_id="single_proposal",
                lang="unknown",
                gate_status=exc.code,
                purification_blocked=False,
                purification_countermodels=(),
                verdict_without_bridge="UNDETERMINED",
                verdict_with_bridge="UNDETERMINED",
                v1_consistent_with_bridge=None,
                v2_consistent_with_bridge=None,
                conservation_overflow_codes=(),
                final_verdict="ABSTAIN_INVALID_PROPOSAL",
                diagnostic_detail=str(exc),
                stratified_verdict="ABSTAIN_INVALID_PROPOSAL",
            )
        except (ASTValidationError, ValueError, TypeError) as exc:
            rep = UniversalVerificationResult(
                sample_id="single_proposal",
                lang="unknown",
                gate_status="REJECTED_MALFORMED_RECORD",
                purification_blocked=False,
                purification_countermodels=(),
                verdict_without_bridge="UNDETERMINED",
                verdict_with_bridge="UNDETERMINED",
                v1_consistent_with_bridge=None,
                v2_consistent_with_bridge=None,
                conservation_overflow_codes=(),
                final_verdict="ABSTAIN_INVALID_PROPOSAL",
                diagnostic_detail=str(exc),
                stratified_verdict="ABSTAIN_INVALID_PROPOSAL",
            )
        print(json.dumps(asdict(rep), ensure_ascii=False, indent=2))
        return 0

    if args.verify_proposal_jsonl:
        from .json_ast import strict_json_loads
        from .universal_pipeline import verify_proposal_jsonl
        tr_rules = (
            strict_json_loads(_read_json_text(args.trusted_rules))
            if args.trusted_rules
            else None
        )
        rep_batch = verify_proposal_jsonl(
            args.verify_proposal_jsonl,
            allow_l3=allow_l3,
            corpus_manifest=args.corpus_manifest,
            strict_governance=args.strict_governance,
            audit_profile=args.audit_profile,
            as_of=args.as_of,
            trusted_rules=tr_rules,
        )
        print(json.dumps(rep_batch, ensure_ascii=False, indent=2))
        return 0

    out = run_self_demo(args.mode)
    print(json.dumps(out, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
