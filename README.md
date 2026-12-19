# Logos Formal Kernel (`v1.0.0`)

[English](README.md) · [简体中文](README.zh-CN.md) · [Interactive Portal](docs/index.html) · [Empirical Case Studies](docs/case-studies.md) · [Portable Receipts & Architecture](docs/portable-receipts-and-architecture.md) · [MCP & Solver Bridges](docs/mcp-and-solver-bridges.md) · [v0.7.1 Charter Archive](CHARTER-v0.7-OCCAM.zh-CN.md)

**Zero-dependency, pure-stdlib Python `3.11+` formal verification kernel for bounded multi-sorted first-order and epistemic reasoning, portable cross-process zero-solver receipts (`logos-receipt/pilot-1`), structural clause linting, upstream industry-standard verification (`xBRL-JSON 1.0`, `OMG DMN 1.6`, `OASIS Akoma Ntoso`, `ICCMA .af / AIF`), `SMT-LIB` / `DIMACS` / `TPTP` / `Lean 4` theorem-prover bridges, and dual-framing `stdio MCP` agent integration.**

Large language models summarize contracts, regulatory filings, and multi-turn statements fluently yet fail predictably on formal invariants: they upgrade existential or group-average observations into universal rules (`∃x` to `∀x`), collapse speaker-attributed claims `Says(a, φ)` into uncontested facts `φ`, flatten disjoint validity dates into false contradictions, and miss circular clause definitions or high-precision schedule sum discrepancies.

`logos-formal-kernel` (`1.0.0`) separates natural-language extraction from deterministic formal verification. Over explicit premises, host-controlled rule tables, `SHA-256`-pinned source quotes, and structured upstream compliance payloads, the kernel computes non-vacuous entailment (`ENTAILED`, `REFUTED`, `NOT_ENTAILED`, `INCONSISTENT`, or `UNDETERMINED`) and premise satisfiability (`CONSISTENT`, `INCONSISTENT`, or `UNDETERMINED`), constructs full-vocabulary replay-verified finite Kripke countermodels, issues and verifies cross-process portable receipts (`logos-receipt/pilot-1`) with zero solver search on the receiving side, exports classical obligations to four theorem-proving formats with optional `Z3` / `cvc5` differential cross-checking, and serves `14` in-memory tools over synchronous `stdio MCP`.

### Shortest Runnable Example

```python
import logos_engine as lg
from logos_engine import json_ast, portable_receipts as receipts

x, c1 = lg.Var("x", "Swan"), lg.Const("c1", "Swan")
some_white = lg.Exists("x", "Swan", lg.Atom("white", (x,)))
all_white = lg.ForAll("x", "Swan", lg.Atom("white", (x,)))

# 1. Conservative purification (`Models(Source) ⊆ Models(Purified)`) blocks ∃x -> ∀x strengthening
ok, countermodel, _ = lg.check_conservative_purification([some_white], [all_white])
assert ok is False and countermodel is not None

# 2. Portable cross-process receipt (`logos-receipt/pilot-1`) verified with zero solver calls
premises = [all_white, lg.Atom("observed", (c1,))]
query = {
    "premises": [json_ast.formula_to_dict(f) for f in premises],
    "conclusion": json_ast.formula_to_dict(some_white),
}
wire_bytes = receipts.dumps(receipts.issue(query))
checked = receipts.verify(query, receipts.loads(wire_bytes))
assert checked["verified"] is True and checked["verdict"] == "ENTAILED"

# 3. Deterministic SMT-LIB v2.6 export for external provers
smt2_text = lg.to_smtlib2(premises, some_white)
assert "(check-sat)" in smt2_text
```

### Deterministic Verification Workflow & Documentation Hub

![Logos v1.0.0 Deterministic Verification Workflow](docs/assets/workflow.svg)

> **Core runtime invariants**: `dependencies = []` (pure Python `>= 3.11` standard library) · strict `19 × 19` AST-verified lower-triangular module order · wheel-shipped `portable_receipts` verifies `ENTAILED`, `REFUTED`, `INCONSISTENT`, and dual-model `NOT_ENTAILED` packets with zero solver calls and zero filesystem reads · standalone `logos-mcp` spawns zero subprocesses and reads zero caller-supplied host paths.

| Documentation Guide | Scope |
| :--- | :--- |
| **[Interactive Bilingual Portal](docs/index.html)** | Offline, zero-dependency monochrome bilingual (`English / 简体中文`) portal with interactive portable-receipt explorer |
| **[Empirical Case Studies & Receipts](docs/case-studies.md)** | `60` audited public-record events (`BLS`, `SEC`, `BoE`, `ECB`, `UKSC`, `WHO`), `7`-language `UDHR`, German `V8/V12` scarcity held-out, Japanese `shazai` apologies, `4` industrial standards, and `4`-arm LLM ablation |
| **[19-Module Architecture & Portable Receipts](docs/portable-receipts-and-architecture.md)** | `logos-receipt/pilot-1` wire envelope, receiver-owned query binding, `audit_commitments_strict`, and `19 × 19` lower-triangular matrix |
| **[MCP Server & External Solver Bridges](docs/mcp-and-solver-bridges.md)** | Dual-framing `JSONL` + `Content-Length` wire caps, `14` MCP tool schemas, and `SMT-LIB` / `DIMACS` / `TPTP` / `Lean 4` export guarantees |
| **[Temporal & Receipt Replay Vectors](reviews/v1.0/README.md)** | `262` normalized temporal-governance vectors and `330 × 4` hash-seed portable receipt determinism harness (`reviews/v1.0/replay.py`) |

---

## 1. Empirical Case Studies & Reproducible Benchmarks at a Glance

Raw text corpora and private discourse harnesses stay outside both this clean-room public repository and the `wheel` / `sdist` packages. Primary-source URLs, short verbatim quotes, and runnable reproductions are documented in **[Empirical Case Studies & Reproducible Verification Receipts](docs/case-studies.md)**.

### 1.1 Selected Primary-Source & Cross-Linguistic Case Cards

| Case | Primary Source & Domain | Verified Base Claim vs. Stronger Claim Tested | Logos `v1.0.0` Verdict |
| :--- | :--- | :--- | :--- |
| **`A01`** | U.S. BLS Nonfarm Payrolls (`2024-09` / `10` / `11`) | Three dated vintages (`+142k → +159k → +78k`) coexist (`CONSISTENT`) vs. equating the initial release to unobserved true job growth | `NOT_ENTAILED` (dual-model portable receipt) |
| **`D01`** | SEC EDGAR `Form 10-K` vs. `Form 10-K/A` | FY2025 net loss restated by `+$308,657` (`$14,241,975 → $14,550,632`, original 10-K non-reliance `ENTAILED`) vs. open Q1 2026 assessment | `ENTAILED` / `NOT_ENTAILED` |
| **`D02 / D03`** | Bank of England (`5–4` hold) & ECB (`+25bp`) | Policy-rate decisions on meeting dates vs. future Feb 2027 hike or universal commercial-bank retail deposit pass-through `∀b:EuroBank` | `NOT_ENTAILED` |
| **`E03`** | UK Supreme Court `UKSC 2025/0144` (*Optis v Apple*) | Court of Appeal `$0.15/unit` FRAND rate set aside (`ENTAILED`, `logos-proof/v1`) vs. future High Court remanded rate `< $0.15/unit` | `ENTAILED` / `NOT_ENTAILED` |
| **`E04`** | WHO Global Health Financing (`2026`) | HIC vs. LIC group-average spending ratio (`$2,814 / $9 = 312.67x > 300:1`) upgraded to pairwise `∀h:HIC ∀l:LIC` | Blocked (`OVERCOMMITTED` finite countermodel) |
| **`UDHR-7`** | UN Universal Declaration of Human Rights (`7` langs) | Cross-linguistic negative concord (`zh, en, es, ru, de, tr, ja`) across `45` parallel pairs + `2` divergence controls | **`47 / 47`** (`12` naive parity false clashes prevented) |
| **`DE-6`** | German Automaker `V8/V12 "Final Edition"` Held-Out | Generation-scoped farewell edition (`TRIM_OR_SERIES_SCOPED_FAREWELL`) vs. permanent cross-series powertrain termination | **`6 / 6`** pre-frozen blind held-out |

### 1.2 Layered Quantitative Scorecards (`outputs/` & `reviews/v1.0/`)

| Evaluation Layer | Suite | Denominator | Recorded Result & Receipt |
| :--- | :--- | :--- | :--- |
| **Layer 1: Core Calculus & Exhaustive Oracles** | Formal philosophy taxonomy & exhaustive `< / ==` + Dung + truth-table sweeps | `32` philosophy problems; `4,096` temporal graphs; `512` Dung graphs; `560` portable-receipt pairs | **`31 / 32`** ([`philosophy_32_taxonomy_v060.json`](outputs/philosophy_32_taxonomy_v060.json)); **`100%`** oracle parity across `4,096 + 512 + 560` cases |
| **Layer 2: Temporal Governance & Multi-Seed Replay** | Focus-selector, bridge-window & `PYTHONHASHSEED` replay | `262` temporal-governance proposals; `330` receipt queries × `4` hash seeds | **`262 / 262`** (`mismatches = 0`); **`330 × 4`** byte-identical packets ([`reviews/v1.0/README.md`](reviews/v1.0/README.md)) |
| **Layer 2: Cross-Linguistic & Frozen Extractors** | `7`-language parallel clauses & German scarcity blind held-out | `47` cross-linguistic checks; `6` blind held-out automotive pledges | **`47 / 47`** ([`multilingual_parallel_7lang_receipt.json`](outputs/multilingual_parallel_7lang_receipt.json)); **`6 / 6`** ([`de_scarcity_blind_heldout_6_scorecard.json`](outputs/de_scarcity_blind_heldout_6_scorecard.json)) |
| **Layer 3: 4-Arm LLM Ablation & Bookkeeping** | `24`-item 5-class blind ablation & `24`-turn world bookkeeping | Human gold AST vs. LLM AST + Logos (`24`); `16` paired + `24`-turn state stream | Gold + Logos **`24 / 24`**, LLM AST + Logos **`14 / 24`** (`0` false conflict alarms, [`blind_e2e_ablation_24_scorecard.json`](outputs/blind_e2e_ablation_24_scorecard.json)); bookkeeping **`16 / 16`** & **`8 / 8`** ([`world_bookkeeping_loss_scorecard_v060.json`](outputs/world_bookkeeping_loss_scorecard_v060.json)) |

Repository checkout replay: run `python -IBS reviews/v1.0/replay.py` and `python scripts/verify_receipt_oracle.py` from the repository root to verify all deterministic replay vectors and truth-table oracles.

---

## 2. Installation, CLI, Portable Receipts & `stdio MCP` Integration

Requires Python `>= 3.11` (verified across Ubuntu, Windows, and macOS on Python `3.11`, `3.12`, and `3.13` in a `9`-job CI matrix). Both the `25`-member `wheel` and the `sdist` install `logos_engine` (including `logos_engine.portable_receipts`) alongside the `logos` and `logos-mcp` console commands with zero third-party dependencies.

### 2.1 Install & Run Verification Gates

```bash
# Pure-stdlib runtime install from PyPI or local source checkout (registers `logos` and `logos-mcp`; 0 third-party packages)
python -m pip install logos-formal-kernel
# Or from a local checkout:
python -m pip install .

# Issue and verify a portable cross-process zero-solver receipt from any directory
logos receipt issue examples/entailed.json > /tmp/entailed.receipt.json
logos receipt verify examples/entailed.json /tmp/entailed.receipt.json

# Repository checkout only: development install and full verification gates
python -m pip install -e ".[dev]"
python scripts/check_architecture.py
python scripts/check_privacy_and_hygiene.py
python scripts/package_acceptance.py
python -IBS reviews/v1.0/replay.py
python -m pytest -q
```

### 2.2 Register `logos-mcp` in Agent Harnesses

`logos-mcp` speaks synchronous JSON-RPC 2.0 over `stdio` with dual `JSONL` and multi-header `Content-Length` framing across MCP protocol revisions `2024-11-05`, `2025-03-26`, `2025-06-18`, and `2025-11-25`. Agent Plugins `1.0.0` hosts also discover [`plugin.json`](plugin.json), [`mcp.json`](mcp.json), and [`skills/formal-verify/SKILL.md`](skills/formal-verify/SKILL.md).

```bash
claude mcp add logos-formal-kernel -- logos-mcp
codex mcp add logos-formal-kernel -- logos-mcp
```

For `mcp.json` / Hermes Agent / desktop MCP hosts:

```json
{
  "mcpServers": {
    "logos-formal-kernel": {
      "command": "logos-mcp",
      "args": []
    }
  }
}
```

### 2.3 Command-Line Modes (`logos`)

```bash
# Environment probe, stdio MCP server & portable zero-solver receipt CLI
logos doctor
logos mcp
logos receipt issue ./query.json > ./receipt.json
logos receipt verify ./query.json ./receipt.json

# Built-in self-demonstrations (`full` showcase vs narrow `academic-l0` slice)
logos --mode full
logos --mode academic-l0

# Source-anchored batch proposal verification on synthetic policy spans
logos --verify-proposal-jsonl examples/anchored_audit/proposals.jsonl \
  --corpus-manifest examples/anchored_audit/corpus_manifest.json \
  --trusted-rules examples/anchored_audit/trusted_rules.json \
  --audit-profile anchored-v1

# Caller-supplied clause linting, comparison, upstream standards & external solver bridges
logos --lint-clauses ./clauses.json
logos --compare-proposals ./candidate_pair.json
logos --audit-xbrl-json ./report.xbrl.json ./calc_rules.json
logos --analyze-dmn ./underwriting.dmn.xml
logos --lint-akn ./statute.akn.xml
logos --solve-af ./benchmark.af
logos --export-formal smtlib2 ./query.json
logos --solve-hybrid ./query.json
logos --cross-check-smt ./query.json
```

---

## 3. 14 `stdio MCP` Tools & 4 Theorem-Prover Exports

Full wire bounds, JSON-RPC batch rules, and symbol-mangling guarantees are documented in **[MCP Server & External Solver Bridge Reference](docs/mcp-and-solver-bridges.md)**.

| Tool Name | Purpose | Key Output & Provenance Contract |
| :--- | :--- | :--- |
| `logos_doctor` | Runtime & in-memory solver probe | Reports kernel `1.0.0`, `supported_mcp_protocols`, and preloaded `z3` state (`allow_subprocess=False`) |
| `logos_check_entailment` | Bounded multi-sorted FOL + `Says` / `Knows` entailment | `ENTAILED`, `REFUTED`, `NOT_ENTAILED`, `INCONSISTENT`, or `UNDETERMINED` with `proof_certificate_verified` or nullable `countermodel` |
| `logos_check_consistency` | Joint premise satisfiability check | `CONSISTENT`, `INCONSISTENT`, or `UNDETERMINED` with verified proof flag or nullable `model_witness` |
| `logos_check_purification` | Conservative rewrite gate (`Models(S) ⊆ Models(A)`) | Blocks claim strengthening under `conjunction` or `disjunction_readings` with full-vocabulary replay `countermodel` |
| `logos_compare_formalizations` | Symmetric-difference check across two candidate ASTs | `SEMANTICALLY_EQUIVALENT_UNDER_GAMMA`, directional implication, or replay-verified `difference_scenarios` |
| `logos_lint_clauses` | Structural contract & regulatory clause linter | Separates fatal `definition_refs` cycles from mutual `refs`; verifies exact `Decimal` schedule sums |
| `logos_verify_proposal` | In-memory `legacy-v04` proposal verifier | Separates formal unsatisfiability from `attribution_status` and `attribution_blockers` |
| `logos_export_formal` | Export to `smtlib2`, `dimacs`, `tptp`, or `lean4` | Deterministic artifact text (`conclusion` required for `lean4`; `temporal_constraints` on `smtlib2`); rejects modal/deontic flattening |
| `logos_solve_hybrid` | L0 + temporal check with opt-in `z3-python` escalation | Escalates `UNDETERMINED` classical FOL queries to preloaded `z3` under explicit `resolved_by` provenance |
| `logos_cross_check_smt` | Differential soundness check against preloaded `z3` | Compares native L0 and `z3-python` (`AGREEMENT`, `EXTERNAL_REFINED_UNDETERMINED`, etc.) |
| `logos_audit_xbrl_json` | `xBRL-JSON 1.0` + `Calculations 1.1` interval auditor | Expands QNames, enforces duplicate-fact consistency, and checks rounding/truncation interval intersection |
| `logos_analyze_dmn_table` | `OMG DMN 1.6 / 1.5` S-FEEL decision-table verifier | Blocks DTD/entities; partitions columns across up to `65,536` cells to detect overlaps, conflicts, gaps, and shadowing |
| `logos_lint_akoma_ntoso` | `OASIS Akoma Ntoso` (`AKN 3.0 / 3.1 / CSD03`) linter | Extracts FRBR identifiers, child anchors, definitional vs. ordinary refs, and runs `reglint` |
| `logos_audit_argumentation` | `ICCMA .af` Dung solver & `AIF` projector | Solves `p af <n>` grounded extensions and rejects conflicting locution speakers or lossy `CA -> RA` / `PA` flattenings |

---

## 4. Lower-Triangular 19-Module Architecture & Layer Responsibilities

Every module inside `logos_engine/` obeys a strict lower-triangular import order (`0` through `18`) verified statically via Python AST by [`scripts/check_architecture.py`](scripts/check_architecture.py). Cold `import logos_engine` loads only `l0_calculus`, resolving layers `0` and `3–16` lazily via PEP 562 `__getattr__`, while `sqlite3` is imported solely inside `LogosSQLiteLedger.__init__`. Full wire schemas and dependency tables appear in **[19-Module Architecture & Portable Zero-Solver Receipts](docs/portable-receipts-and-architecture.md)**.

```text
0 invariants -> 1 l0_calculus -> 2 json_ast -> 3 proofcheck -> 4 l1_evaporator
-> 5 l4_typology -> 6 l2_fallacy -> 7 l3_ledger -> 8 portable_receipts -> 9 reglint
-> 10 compare -> 11 solver_bridge -> 12 universal_pipeline -> 13 upstream_core
-> 14 upstream_xbrl -> 15 upstream_dmn -> 16 mcp_server -> 17 cli -> 18 __init__
```

### Explicit Layer Responsibilities

- **Quote grounding vs. formal translation**: `EXACT_SPAN_VERIFIED` checks that each quoted substring appears verbatim inside its `SHA-256`-pinned source document; the host harness or human reviewer audits whether the formal predicates faithfully encode the sentence's intended meaning.
- **Receiver-owned portable verification**: `portable_receipts.verify(expected_query, packet)` checks a `logos-proof/v1` closure tree or dual finite Kripke models (`NOT_ENTAILED`) against the receiver's own query and semantic settings (`domain_mode`, `epistemic_system`, `allow_infinite_model`) with zero solver search.
- **Per-speaker commitment audit vs. cross-speaker joint satisfiability**: `l3_ledger.audit_commitments` evaluates internal consistency per speaker (`consistency_scope = "per_speaker"`), flagging intra-speaker contradictions (`E06_SPEAKER_SELF_CONTRADICTION`) and computing Dung extensions across interpersonal attacks. To test whether claims selected from multiple speakers can hold simultaneously, pass their formulas together to `check_consistency`.
- **Temporal validity slicing & bounded `UNDETERMINED`**: `universal_pipeline.verify_proposal_record` under `strict_governance=True` evaluates obligations and evidence on overlapping validity windows (up to `64` distinct anchors), rejecting cross-date conflation with `REJECTED_TEMPORAL_FLATTENING`. Whenever finite domain or evaluation budgets are exhausted without a closed proof or verified countermodel, Logos returns `UNDETERMINED` and keeps external solver outputs (`z3-python`, `z3-cli`, `cvc5-cli`) under separate `resolved_by` tags.

---

## 5. Author, Governance & License

- **Author**: Junfu Shi (`SJF`, [`@xngg1021`](https://github.com/xngg1021))
- **Release & tag integrity**: `main` enforces linear history and blocks force-pushes; semantic version tags `v*` (starting with the clean-room public release `v1.0.0`) are immutable annotated tags backed by `SHA256SUMS` and `release-manifest.json` on GitHub Releases. [`CHARTER-v0.7-OCCAM.zh-CN.md`](CHARTER-v0.7-OCCAM.zh-CN.md) preserves the `v0.7.1` `13`-module design charter, while [`scripts/check_architecture.py`](scripts/check_architecture.py) enforces the `v1.0.0` `19 × 19` lower-triangular matrix.
- **License**: Covered Material in this repository is licensed under the **Source Lineage License Version 1.0 (`LicenseRef-Source-Lineage-1.0`)**; see [LICENSE](LICENSE) for the canonical license text. Brief official public-record quotes cited in [`docs/case-studies.md`](docs/case-studies.md) remain governed by their respective upstream official source terms (SLL 1.0 Sections 3.3 and 7.3); runnable demonstration fixtures under `examples/` are synthetic.
