---
name: formal-verify
description: Use when auditing logical entailment, assumption preservation, structural clause consistency, or exporting formal obligations to Z3 / SMT-LIB / TPTP / Lean 4.
license: LicenseRef-Source-Lineage-1.0
metadata:
  version: "1.0.0"
  author: "Junfu Shi (SJF, xngg1021)"
---

# Logos Formal Kernel (`formal-verify`)

Deterministic, zero-dependency formal verification, portable cross-process zero-solver receipts, upstream industry-standard auditing, and solver-interoperability skill powered by `logos-formal-kernel` (`v1.0.0`). See [`README.md`](../../README.md), [`docs/portable-receipts-and-architecture.md`](../../docs/portable-receipts-and-architecture.md), and [`docs/mcp-and-solver-bridges.md`](../../docs/mcp-and-solver-bridges.md) for complete schemas.

## Core Capabilities

1. **Bounded Multi-Sorted First-Order, Epistemic, Attribution & Deontic Verification (`L0`)**
   - Verifies non-vacuous entailment (`ENTAILED`, `REFUTED`, `NOT_ENTAILED`, `INCONSISTENT`, or `UNDETERMINED`) and consistency (`CONSISTENT`, `INCONSISTENT`, or `UNDETERMINED`) with narrow-fragment zero-solver closure proof certificates (`proofcheck.py`) or bounded replay-verified countermodels.
2. **Conservative Purification & Symmetric Formalization Comparison**
   - Blocks antecedent dropping (`(A -> B)` flattened into unconditional `B`) and quantifier strengthening (`∃x` strengthened into `∀x`) across both conjunctive and disjunctive reading lists.
3. **Structural Clause & Exact Decimal Schedule Linting (`reglint`)**
   - Detects blocking `definition_refs` cycles, duplicate clause IDs, dangling cross-references, undefined restricted terms, and exact `Decimal` schedule-sum mismatches.
4. **External Solver & Theorem Prover Bridge (`solver_bridge`)**
   - Exports standard `SMT-LIB v2.6` (`.smt2`), equisatisfiable Tseitin `DIMACS CNF` (`.cnf`), `TPTP TFF` (`.p`), and explicit-hypothesis `Lean 4` challenge modules (`.lean`).
   - Escalates bounded `UNDETERMINED` classical FOL queries to `Z3` / `cvc5` (`logos --solve-hybrid`) and runs differential soundness cross-checks (`logos --cross-check-smt`) under explicit external provenance tags.

## 14 `stdio MCP` Tools (`logos-mcp`)

- `logos_doctor`, `logos_check_entailment`, `logos_check_consistency`, `logos_check_purification`, `logos_compare_formalizations`, `logos_lint_clauses`, `logos_verify_proposal`, `logos_export_formal`, `logos_solve_hybrid`, `logos_cross_check_smt`, `logos_audit_xbrl_json`, `logos_analyze_dmn_table`, `logos_lint_akoma_ntoso`, `logos_audit_argumentation`.

## Portable CLI Entrypoints

```bash
# 1. Inspect kernel & installed external solvers (Z3 / cvc5 / Vampire / Lean 4)
logos doctor

# 2. Launch the hardened stdio MCP server (JSONL + Content-Length dual framing)
logos mcp

# 3. Verify source-anchored structured proposals
logos --audit-profile anchored-v1 --corpus-manifest manifest.json --verify-proposal-jsonl proposals.jsonl

# 4. Issue and verify portable cross-process zero-solver receipts
logos receipt issue query.json > receipt.json
logos receipt verify query.json receipt.json

# 5. Export or cross-check with external SMT solvers
logos --export-formal smtlib2 query.json
logos --solve-hybrid query.json
logos --cross-check-smt query.json
```
