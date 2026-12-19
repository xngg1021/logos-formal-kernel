# MCP Server & External Solver Bridge Reference (`v1.0.0`)

[English](mcp-and-solver-bridges.md) · [简体中文](mcp-and-solver-bridges.zh-CN.md) · [Portable Receipts & Architecture](portable-receipts-and-architecture.md) · [Empirical Case Studies](case-studies.md) · [Interactive Portal](index.html) · [Back to English Homepage](../README.md)

This reference documents the wire protocol, resource caps, tool schemas, upstream industry-standard verifiers, and external solver interoperability contracts implemented in `logos_engine/mcp_server.py`, `logos_engine/upstream_*.py`, and `logos_engine/solver_bridge.py`.

---

## 1. Dual-Framing `stdio MCP` Wire Protocol & Isolation Contract

`logos-mcp` (or `python -m logos_engine.cli mcp`) runs a synchronous, pure-standard-library JSON-RPC 2.0 server over binary `stdin` / `stdout`. Process lifecycle and termination are managed by the host harness.

### 1.1 Supported Protocol Revisions & Framing Modes

- **Negotiated protocol revisions**: `2024-11-05` (default fallback for unknown revisions), `2025-03-26`, `2025-06-18`, and `2025-11-25`, plus read-only `server/discover`.
- **JSON-RPC batch gate**: JSON-RPC 2.0 array batches (`<= 64` items) are accepted **only** after negotiating revision `2025-03-26`; `initialize` itself is never permitted inside a batch.
- **Dual wire framing**:
  1. **Newline-delimited `JSONL`**: Single-line UTF-8 JSON frame terminated by `\n` or `\r\n`, stripping only RFC 8259 whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`).
  2. **Header-block `Content-Length` framing**: One or more RFC 7230 `tchar` header lines (such as `traceparent:` followed by `Content-Length: <bytes>`) terminated by `\r\n\r\n` (or `\n\n`), echoed back in the matching framing mode.
- **Standalone isolation invariants**:
  - `serve_stdio` spawns **zero** subprocesses (`allow_subprocess=False`), loads **zero** dynamic native solver libraries on startup, and reads **zero** caller-supplied host filesystem paths (`corpus_manifest`, `trusted_rules`, and CLI solver backends `z3-cli` / `cvc5-cli` are rejected over MCP).
  - Preloaded in-process `z3` is consulted by `logos_solve_hybrid` and `logos_cross_check_smt` only if the host Python process explicitly imported `z3` before starting the server loop.

### 1.2 Hardened Wire, AST & Numeric Resource Bounds

| Bound Constant | Value | Protected Surface |
| :--- | :--- | :--- |
| `MAX_MCP_FRAME_BYTES` | `10,485,760` (`10 MiB`) | Single incoming request frame and single encoded response frame |
| `MAX_MCP_DRAIN_BYTES` | `67,108,864` (`64 MiB`) | Recoverable drain ceiling for oversized `Content-Length` frames before fatal stream abort |
| `MAX_HEADER_LINES` / `MAX_HEADER_LINE_BYTES` | `32` lines / `4,096` B | Per-frame HTTP-style header block |
| `MAX_BLANK_PREAMBLE_BYTES` / `MAX_RPC_ID_CHARS` | `64` B / `128` chars | Leading blank bytes before a frame and echoed JSON-RPC request `id` length |
| `MAX_MCP_BATCH_ITEMS` | `64` | Maximum requests inside a `2025-03-26` JSON-RPC batch (aborts with a single `-32603` error if encoded batch output exceeds `MAX_MCP_FRAME_BYTES`) |
| `MAX_AST_DEPTH` / `MAX_TOTAL_AST_NODES` | `32` / `512` | Per-request JSON AST depth and total node count (folded-list implicit connectives are included on purification and comparison JSON/MCP entrypoints) |
| `MAX_AST_IDENT_CHARS` | `256` (`288` reserved witness) | Predicate, sort, constant, variable, event, `Says` speaker, and `Knows` agent names |
| `MAX_MODEL_EVAL_STEPS` | `200,000` | Recursive `eval_in_model` finite-model truth replay budget (`EvalBudgetExceededError`; callers omit unverified witnesses or degrade conservatively rather than emitting partial countermodels) |
| `MAX_EXACT_DECIMAL_LIT_CHARS` | `512` (`4,096` prec/exp) | Exact `Decimal` literal length, precision, and exponent span in partition & schedule ledgers |
| `MAX_MCP_LINT_CLAUSES` / `MAX_MCP_TOTAL_LINT_REFS` | `256` / `512` | Clause count and total reference/term edges per `logos_lint_clauses` call |

---

## 2. Complete 14-Tool MCP Catalog

Every tool enforces strict `additionalProperties: false` envelope validation before touching the solver or linter:

| Tool Name | Required Arguments | Optional Arguments | Returned Payload Summary |
| :--- | :--- | :--- | :--- |
| `logos_doctor` | None | None | Kernel version, Python/platform metadata, `supported_mcp_protocols`, and in-memory solver availability (`allow_subprocess=False`) |
| `logos_check_entailment` | `premises`, `conclusion` | `domain_mode`, `epistemic_system`, `allow_infinite_model` | `verdict` (`ENTAILED`, `REFUTED` when consistent premises entail `¬conclusion`, `NOT_ENTAILED` when neither `conclusion` nor `¬conclusion` is entailed, `INCONSISTENT`, or `UNDETERMINED`), `proof_certificate_present`, `proof_certificate_verified`, nullable `countermodel`, and `notes` |
| `logos_check_consistency` | `premises` | `domain_mode`, `epistemic_system`, `allow_infinite_model` | `CONSISTENT`, `INCONSISTENT`, or `UNDETERMINED` with verified proof flag or nullable `model_witness` |
| `logos_check_purification` | `source_formulas`, `purified_formulas` | `list_semantics` (`conjunction` or `disjunction_readings`) | `conservative`, `list_semantics`, `reason`, nullable `countermodel`. For overcommitted disjunctive readings, `source_reading_index` identifies the offending zero-based position and `satisfied_source_reading_indices` lists all positions true on replay (empty without a witness). Otherwise the fields are `null` and `[]` |
| `logos_compare_formalizations` | `candidate_a`, `candidate_b` | `shared_background`, `domain_mode`, `epistemic_system`, `require_shared_vocabulary` | Equivalence or divergence `verdict`, directional statuses, `unshared_predicates`, and `difference_scenarios` |
| `logos_lint_clauses` | `clauses` | `required_terms`, `schedules` | Blocking `definition_refs` cycles, duplicate clause IDs, dangling cross-references, missing defined terms, and exact `Decimal` schedule discrepancies |
| `logos_verify_proposal` | `proposal` | `mode` (`full` or `academic-l0`), `audit_profile` (`legacy-v04` only), `strict_governance` | In-memory `legacy-v04` structured proposal verification report (file-backed `anchored-v1` runs via `logos --verify-proposal*` CLI or Python `verify_proposal_record`) |
| `logos_export_formal` | `target_format`, `premises` | `conclusion` (required when `target_format="lean4"`), `temporal_constraints` (`smtlib2` only), `namespace`, `theorem_name` | Deterministic `smtlib2`, `dimacs` (with variable map and SHA-256), `tptp`, or `lean4` artifact text |
| `logos_solve_hybrid` | `premises`, `conclusion` | `temporal_constraints`, `backend`, `timeout_ms` | Runs Logos L0 + temporal invariants first; escalates `UNDETERMINED` classical FOL obligations to preloaded `z3-python` with explicit `resolved_by` tag |
| `logos_cross_check_smt` | `premises`, `conclusion` | `backend`, `timeout_ms` | Runs Logos L0 and preloaded `z3-python` independently and reports `AGREEMENT`, `EXTERNAL_REFINED_UNDETERMINED`, `EXTERNAL_UNAVAILABLE_OR_UNKNOWN`, or `SOUNDNESS_MISMATCH` |
| `logos_audit_xbrl_json` | `report_doc`, `rule_manifest` | None | `xBRL-JSON 1.0` and `Calculations 1.1` interval bindings, duplicate-fact diagnostics, `is_consistent` and `binding_status` (`VERIFIED_BINDINGS`, `INCONSISTENT`, or `NO_APPLICABLE_BINDINGS` when consistent with zero checks) |
| `logos_analyze_dmn_table` | `dmn_xml` | `decision_id`, `external_domains`, `require_total_coverage` | `DMN 1.6 / 1.5` atomic partition summary, overlap/conflict witnesses, coverage gap or default-fallback notices, and shadowing diagnostics |
| `logos_lint_akoma_ntoso` | `akn_xml` | `required_terms`, `explicit_definition_refs` | `AKN 3.0 / 3.1 / CSD03` dialect metadata, FRBR URIs, external references, and nested `reglint` report |
| `logos_audit_argumentation` | `format`, `payload` | None | Grounded extension integers for `iccma_af`, or loss-aware projection status and asserted speaker claims for `aif_json` |

### Minimal In-Memory `serve_stdio` Handshake & Tool Call Example

```python
import io
import json
from logos_engine.mcp_server import serve_stdio

requests = "\n".join([
    json.dumps({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {
            "protocolVersion": "2025-11-25",
            "capabilities": {},
            "clientInfo": {"name": "doc-smoke", "version": "1.0.0"},
        },
    }),
    json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}),
    json.dumps({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "tools/call",
        "params": {
            "name": "logos_check_entailment",
            "arguments": {
                "premises": [
                    {"op": "atom", "predicate": "p"},
                    {"op": "implies", "antecedent": {"op": "atom", "predicate": "p"}, "consequent": {"op": "atom", "predicate": "q"}},
                ],
                "conclusion": {"op": "atom", "predicate": "q"},
            },
        },
    }),
]) + "\n"

out_buf = io.BytesIO()
rc = serve_stdio(io.BytesIO(requests.encode("utf-8")), out_buf)
assert rc == 0
lines = [json.loads(line) for line in out_buf.getvalue().decode("utf-8").splitlines()]
tool_payload = lines[1]["result"]["structuredContent"]
assert tool_payload["verdict"] == "ENTAILED"
assert tool_payload["proof_certificate_verified"] is True
```

---

## 3. External Formal Verification & Solver Bridges (`solver_bridge.py`)

`logos_engine.solver_bridge` translates classical first-order and propositional obligations into four standard external formats while refusing soundless flattening of non-classical modal, deontic (`CondObl`), attribution (`Says`), or epistemic (`Knows`) operators (`UnsupportedBridgeFragmentError`).

### 3.1 Four Target Formats & Collision-Free Symbol Allocation

| Target Format | API Function | Supported Logical Fragment | Key Soundness & Naming Guarantees |
| :--- | :--- | :--- | :--- |
| **SMT-LIB v2.6** (`.smt2`) | `to_smtlib2` | Multi-sorted FOL (`QF_UF`, `UF`, `QF_UFLIA`, `UFLIA`) + `< / ==` integer event-time constraints | Emits `(set-option ...)` before `(set-logic ...)`, explicit sort inhabitants so multi-sorted empty-domain mismatches cannot arise, and optional `:named` assertions without hardcoded `(get-unsat-core)` |
| **DIMACS CNF** (`.cnf`) | `to_dimacs_cnf` | Quantifier-free propositional logic (`Atom`, `Not`, `And`, `Or`, `Implies`) | Linear-size equisatisfiable Tseitin transformation keyed by exact `Atom` AST, returning `DimacsEncoding` with bidirectional variable tables and SHA-256 |
| **TPTP TFF** (`.p`) | `to_tptp_tff` | Multi-sorted typed first-order logic (`$tType`, `$o`, `!`, `?`) | Bijective ASCII `s_*`, `inh_*`, `c_*`, `p_*`, and `V_*` symbol allocation for `Vampire` and `E` theorem provers |
| **Lean 4** (`.lean`) | `to_lean4_challenge` | Multi-sorted typed first-order logic (`Type`, `Nonempty`, `Prop`, `∀`, `∃`) | Wraps declarations inside `namespace LogosExport.Ns_<Name>` using pairwise-disjoint prefixes (`Ns_`, `thm_`, `Sort_`, `instNonempty_`, `c_`, `P_`, `h_`, `x_`) and rejects reserved keywords or `*_by` tactic suffixes |

### 3.2 Single-Query SMT-LIB Gate & Provenance Separation

- **Single-query SMT-LIB lexer (`_is_valid_single_query_smt2`)**: Before invoking `z3-python` (`Solver.from_string`), `z3-cli`, or `cvc5-cli`, the lexer rejects ASCII control bytes, bare `\r` inside comments or literals, quoted or escaped top-level command heads such as `(|check-sat|)`, multi-query `(push)` / `(pop)` / `(reset)` / `(echo)` / `(get-value)` commands, and any script lacking exactly one bare `(check-sat)` optionally followed by one bare `(exit)`.
- **Non-vacuous external entailment & provenance tags**:
  - `evaluate_entailment_with_smt` checks premise satisfiability before testing `premises ∧ ¬conclusion`, preventing contradictory premises from being misreported as valid entailments.
  - External solver outcomes record explicit `resolved_by` provenance tags (`z3-python`, `z3-cli`, `cvc5-cli`, or `hybrid:logos_witness+z3-python` when Logos supplies a `(Q, <)` dense-order premise consistency witness), keeping external prover outputs distinct from native `logos-proof/v1` closure certificates.
