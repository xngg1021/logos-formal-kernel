# -*- coding: utf-8 -*-
"""Logos Formal Kernel (`v1.0.0`) — L0 Core Calculus with Lazily-Loaded L1–L4, Portable Receipts, Solver Bridge, Upstream Standards & MCP.

Importing `logos_engine` or running `--mode academic-l0` loads ONLY `l0_calculus` (plus `cli`
when invoked as a CLI). Non-L0 exports (`invariants`, `proofcheck`, `l3_ledger`,
`portable_receipts`, `reglint`, `compare`, `solver_bridge`, `upstream_core`, `upstream_xbrl`,
`upstream_dmn`, `mcp_server`) are resolved on demand via PEP 562 `__getattr__`.
"""
from __future__ import annotations

from .l0_calculus import (
    AmbiguousClaim,
    And,
    Atom,
    CondObl,
    Const,
    Countermodel,
    DefeasibleConstraint,
    DefeasibleTheoryReport,
    EvaluationReceipt,
    Exists,
    ForAll,
    Formula,
    Implies,
    InfiniteModelWitness,
    Knows,
    ModalKind,
    ModalOp,
    Not,
    Or,
    ParseStatus,
    ProofAlpha,
    ProofBeta,
    ProofClose,
    ProofDelta,
    ProofGamma,
    ProofSignedFormula,
    QueryVerdict,
    Says,
    TableauClosureProof,
    Term,
    UnsatCoreReport,
    Var,
    check_conservative_purification,
    check_consistency,
    check_entailment,
    check_entailment_ambiguous,
    evaluate_defeasible_theory,
    evaluate_purification_conservativity,
    extract_minimal_unsat_core,
    extract_unsat_core_report,
    verify_countermodel_well_formed,
)

__version__ = "1.0.0"

_LAZY_INVARIANTS = frozenset({
    "ConservationPart",
    "DimensionalConservationLedger",
    "InvariantStatus",
    "LedgerDiagnostic",
    "TemporalConstraint",
    "TemporalCycleStep",
    "TemporalSatCertificate",
    "TemporalUnsatCertificate",
    "certify_temporal_constraints",
    "check_conservation_ledger",
    "exact_decimal_context",
    "extract_all_subset_minimal_temporal_cores",
    "is_temporal_satisfiable",
    "verify_temporal_certificate",
})
_LAZY_PROOFCHECK = frozenset({
    "verify_evaluation_receipt_proof",
    "verify_tableau_closure_proof",
})
_LAZY_L3 = frozenset({
    "LedgerAuditReport",
    "LedgerClaim",
    "audit_commitments",
    "solve_dung_grounded_extension",
})
_LAZY_PORTABLE_RECEIPTS = frozenset({
    "PORTABLE_RECEIPT_PROTOCOL",
    "MAX_RECEIPT_BYTES",
    "proof_to_dict",
    "proof_from_dict",
    "verify_finite_receipt",
    "receipt_to_dict",
    "receipt_from_dict",
    "issue_portable_receipt",
    "verify_portable_receipt",
    "loads_portable_receipt",
    "dumps_portable_receipt",
    "audit_commitments_strict",
})
_LAZY_REGLINT = frozenset({
    "ClauseEntry",
    "ReglintDiagnostic",
    "ReglintReport",
    "ScheduleTable",
    "lint_clause_document",
})
_LAZY_COMPARE = frozenset({
    "DifferenceScenario",
    "ExternalSignatureSpec",
    "FormalizationComparisonReport",
    "compare_formalizations",
    "validate_against_external_signature",
})
_LAZY_SOLVER_BRIDGE = frozenset({
    "UnsupportedBridgeFragmentError",
    "DimacsEncoding",
    "ExternalSMTReceipt",
    "HybridEntailmentReport",
    "CrossCheckReport",
    "to_smtlib2",
    "to_dimacs_cnf",
    "to_tptp_tff",
    "to_lean4_challenge",
    "probe_external_solvers",
    "solve_smtlib2_text",
    "evaluate_entailment_with_smt",
    "check_entailment_hybrid",
    "cross_check_entailment_with_smt",
})
_LAZY_UPSTREAM_CORE = frozenset({
    "AifAssertedClaim",
    "AifProjectionReport",
    "AknLintReport",
    "IccmaAfReport",
    "UpstreamDiagnostic",
    "UpstreamStandardError",
    "lint_akoma_ntoso_xml",
    "project_aif_json",
    "solve_iccma_af",
})
_LAZY_UPSTREAM_XBRL = frozenset({
    "XbrlAuditReport",
    "XbrlBindingResult",
    "audit_xbrl_json_calculations",
})
_LAZY_UPSTREAM_DMN = frozenset({
    "DmnTableReport",
    "analyze_dmn_decision_table",
})
_LAZY_MCP = frozenset({
    "build_doctor_report",
    "serve_stdio",
})


def __getattr__(name: str):
    if name in _LAZY_INVARIANTS:
        from . import invariants as _inv
        return getattr(_inv, name)
    if name in _LAZY_PROOFCHECK:
        from . import proofcheck as _pc
        return getattr(_pc, name)
    if name in _LAZY_L3:
        from . import l3_ledger as _l3
        return getattr(_l3, name)
    if name in _LAZY_PORTABLE_RECEIPTS:
        from . import portable_receipts as _pr
        return getattr(_pr, name)
    if name in _LAZY_REGLINT:
        from . import reglint as _rl
        return getattr(_rl, name)
    if name in _LAZY_COMPARE:
        from . import compare as _cmp
        return getattr(_cmp, name)
    if name in _LAZY_SOLVER_BRIDGE:
        from . import solver_bridge as _sb
        return getattr(_sb, name)
    if name in _LAZY_UPSTREAM_CORE:
        from . import upstream_core as _uc
        return getattr(_uc, name)
    if name in _LAZY_UPSTREAM_XBRL:
        from . import upstream_xbrl as _ux
        return getattr(_ux, name)
    if name in _LAZY_UPSTREAM_DMN:
        from . import upstream_dmn as _ud
        return getattr(_ud, name)
    if name in _LAZY_MCP:
        from . import mcp_server as _mcp
        return getattr(_mcp, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "__version__",
    "Term",
    "Const",
    "Var",
    "Formula",
    "Atom",
    "Not",
    "And",
    "Or",
    "Implies",
    "ForAll",
    "Exists",
    "ModalKind",
    "ModalOp",
    "CondObl",
    "Says",
    "Knows",
    "DefeasibleConstraint",
    "DefeasibleTheoryReport",
    "InfiniteModelWitness",
    "AmbiguousClaim",
    "ParseStatus",
    "QueryVerdict",
    "Countermodel",
    "EvaluationReceipt",
    "check_consistency",
    "check_entailment",
    "check_entailment_ambiguous",
    "check_conservative_purification",
    "evaluate_purification_conservativity",
    "evaluate_defeasible_theory",
    "extract_minimal_unsat_core",
    "verify_countermodel_well_formed",
    "TemporalConstraint",
    "ConservationPart",
    "DimensionalConservationLedger",
    "InvariantStatus",
    "LedgerDiagnostic",
    "is_temporal_satisfiable",
    "extract_all_subset_minimal_temporal_cores",
    "check_conservation_ledger",
    "exact_decimal_context",
    "LedgerClaim",
    "LedgerAuditReport",
    "audit_commitments",
    "solve_dung_grounded_extension",
    "ClauseEntry",
    "ScheduleTable",
    "ReglintDiagnostic",
    "ReglintReport",
    "lint_clause_document",
    "DifferenceScenario",
    "FormalizationComparisonReport",
    "compare_formalizations",
    "UpstreamStandardError",
    "UpstreamDiagnostic",
    "XbrlBindingResult",
    "XbrlAuditReport",
    "audit_xbrl_json_calculations",
    "DmnTableReport",
    "analyze_dmn_decision_table",
    "AknLintReport",
    "lint_akoma_ntoso_xml",
    "IccmaAfReport",
    "AifAssertedClaim",
    "AifProjectionReport",
    "solve_iccma_af",
    "project_aif_json",
    "PORTABLE_RECEIPT_PROTOCOL",
    "MAX_RECEIPT_BYTES",
    "proof_to_dict",
    "proof_from_dict",
    "verify_finite_receipt",
    "receipt_to_dict",
    "receipt_from_dict",
    "issue_portable_receipt",
    "verify_portable_receipt",
    "loads_portable_receipt",
    "dumps_portable_receipt",
    "audit_commitments_strict",
]
