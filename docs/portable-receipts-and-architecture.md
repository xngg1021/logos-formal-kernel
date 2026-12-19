# 19-Module Lower-Triangular Architecture & Portable Zero-Solver Receipts (`v1.0.0`)

[English](portable-receipts-and-architecture.md) · [简体中文](portable-receipts-and-architecture.zh-CN.md) · [Empirical Case Studies](case-studies.md) · [MCP & Solver Bridges](mcp-and-solver-bridges.md) · [Interactive Portal](index.html) · [Back to English Homepage](../README.md)

This manual specifies the `19 × 19` lower-triangular kernel architecture of `logos-formal-kernel` (`v1.0.0`), the cross-process zero-solver portable receipt wire contract (`logos-receipt/pilot-1`) implemented in `logos_engine/portable_receipts.py`, and the claim-bound commitment-ledger priority rule (`audit_commitments_strict`).

---

## 1. Portable Cross-Process Zero-Solver Receipts (`portable_receipts.py`)

In multi-agent pipelines, a downstream auditor or counterparty needs to verify a formal verdict across process or machine boundaries without trusting the sender's label and without re-running bounded tableau search. `logos_engine/portable_receipts.py` ships inside the standard `wheel` (`dependencies = []`) and enforces three structural invariants:

1. **Receiver-owned query & semantic options**: `verify(expected_query, packet)` always takes the receiver's own `premises`, `conclusion`, `domain_mode`, `epistemic_system`, and `allow_infinite_model`. Substituting a valid receipt issued for a different conclusion, premise list, or epistemic system fails immediately with code `wrong-query`.
2. **Zero-solver verification across all four decisive verdicts**:
   - `ENTAILED` and `REFUTED`: verifies a non-vacuous premise satisfiability witness (`premise_sat_witness`) together with an explicit narrow-fragment tableau closure tree (`logos-proof/v1`) replayed by `proofcheck.py`.
   - `INCONSISTENT`: verifies a tableau closure tree (`logos-proof/v1`) over the premises alone and requires `premise_sat_witness` and `countermodel` to be `null`.
   - `NOT_ENTAILED`: verifies **two** full-vocabulary finite Kripke models (`evidence.countermodel` satisfying `premises ∧ ¬conclusion`, and `positive_model` satisfying `premises ∧ conclusion`), establishing contingent independence without running solver search.
3. **AST-verified zero-solver & zero-I/O library boundary**: [`scripts/check_architecture.py`](../scripts/check_architecture.py) parses the Python AST of `portable_receipts.py` and rejects any call to solver routines outside `issue()` as well as any file or stream I/O outside the CLI entry helpers (`_read`, `main`).

### 1.1 Python API & CLI Pipe Quickstart

```python
import logos_engine as lg
from logos_engine import json_ast, portable_receipts as receipts

p, q = lg.Atom("paid"), lg.Atom("shipped")
query = {
    "premises": [
        json_ast.formula_to_dict(p),
        json_ast.formula_to_dict(lg.Implies(p, q)),
    ],
    "conclusion": json_ast.formula_to_dict(q),
}

# Producer: solve once and emit canonical UTF-8 bytes (<= 1 MiB)
packet = receipts.issue(query)
wire_bytes = receipts.dumps(packet)

# Receiver: decode and verify against its own expected query (zero solver calls)
checked = receipts.verify(query, receipts.loads(wire_bytes))
assert checked["verified"] is True and checked["verdict"] == "ENTAILED"
```

From any directory where the `wheel` is installed:

```bash
# Issue over binary stdout and verify over binary stdin (at most one path may be `-`)
logos receipt issue examples/entailed.json > /tmp/entailed.receipt.json
logos receipt verify examples/entailed.json /tmp/entailed.receipt.json

# Or invoke the module directly in isolated Python mode (-IB)
python -IB -m logos_engine.portable_receipts verify examples/independent.json receipts/independent.json
```

### 1.2 Wire Envelope & Deterministic Rejection Codes

| Envelope Field / Exit Code | Contract |
| :--- | :--- |
| `protocol` | Fixed wire identifier `"logos-receipt/pilot-1"` |
| `query` | Canonicalized `{premises, conclusion, domain_mode, epistemic_system, allow_infinite_model}` |
| `evidence` | Canonical serialized `EvaluationReceipt` containing `logos-proof/v1` tree or countermodel |
| `positive_model` | Second finite Kripke witness (`premises ∧ conclusion`) required when `verdict == "NOT_ENTAILED"`; `null` otherwise |
| `sha256` | Hex SHA-256 over canonical UTF-8 JSON of `{protocol, query, evidence, positive_model}` |
| CLI exit `2`: `input-format` | Malformed JSON, duplicate keys, `NaN`, > `1 MiB` (`MAX_RECEIPT_BYTES`), AST depth > `32` or nodes > `512`, or broken envelope |
| CLI exit `2`: `wrong-query` | Intact receipt envelope whose canonical `query` or semantic settings differ from the receiver's expected query |
| CLI exit `2`: `portable-evidence-unavailable` | `UNDETERMINED` search horizon, infinite-domain `(Q, <)` witness, or non-narrow modal/epistemic proof outside `logos-proof/v1` |
| CLI exit `2`: `replay-budget` | Finite-model truth evaluation exceeded `MAX_MODEL_EVAL_STEPS = 200,000` (`EvalBudgetExceededError`) |

---

## 2. Claim-Bound Receipt Priority in Commitment Ledgers (`audit_commitments_strict`)

When two speakers assert contradictory claims (`A: P`, `B: ¬P`) under `defeat_policy="verified_receipt_priority"`, the host supplies a local `trusted_registry` authenticated outside the untrusted claim payload. `audit_commitments_strict` grants asymmetric defeat priority to a claim only when:

1. `claim.verified_receipt_id` is a non-empty string present in the host's `trusted_registry`;
2. `trusted_registry[rid]["status"] == "verified"` (exact case-sensitive string); and
3. `trusted_registry[rid]["claim_id"] == claim.claim_id` (preventing a second claim from reusing another claim's verified receipt ID).

```python
import logos_engine as lg

p = lg.Atom("delivery_completed")
claims = [
    lg.LedgerClaim("claim-A", "vendor", 1, p, verified_receipt_id="rcpt-01"),
    lg.LedgerClaim("claim-B", "auditor", 2, lg.Not(p), verified_receipt_id="rcpt-01"),
]
host_registry = {"rcpt-01": {"status": "verified", "claim_id": "claim-B"}}

report = lg.audit_commitments_strict(
    claims,
    trusted_registry=host_registry,
    defeat_policy="verified_receipt_priority",
)
assert report.dung_grounded_ids == ("claim-B",)
assert report.externally_verified_ids == ("claim-B",)
```

---

## 3. Strict `19 × 19` Lower-Triangular Dependency Matrix

`logos_engine/` comprises `19` single-responsibility modules ordered `0` through `18`. [`scripts/check_architecture.py`](../scripts/check_architecture.py) inspects every static and literal `importlib` import site via Python AST without executing module code, enforcing `target_index < caller_index`, zero external dependencies (`z3` permitted solely inside `solver_bridge.py` as an optional import), and `sqlite3` confined lazily inside `LogosSQLiteLedger.__init__` in `l3_ledger.py`. Cold `import logos_engine` loads only `l0_calculus`, resolving layers `0` and `3–16` on demand via PEP 562 `__getattr__`.

| Layer | Module | Primary Responsibility | Allowed Internal Targets |
| :--- | :--- | :--- | :--- |
| `0` | `invariants.py` | Isolated `Decimal` partition conservation & `< / ==` temporal solver with integer-rank SAT and cycle UNSAT certificates | None |
| `1` | `l0_calculus.py` | Multi-sorted bounded FOL, modal/deontic `CondObl`, `Says` / `Knows` (`T`/`S4`/`S5`), stratified defaults, `(Q, <)` witnesses, narrow closure trees, strict MUS | None |
| `2` | `json_ast.py` | Strict JSON AST codec (`Decimal` floats, duplicate-key rejection), depth `<= 32` & node `<= 512` caps, canonical SHA-256 digests | `0, 1` |
| `3` | `proofcheck.py` | Zero-solver checker for propositional & constant-domain FOL tableau closure trees (`logos-proof/v1`) and temporal certificates | `0, 1` |
| `4` | `l1_evaporator.py` | Boilerplate evaporation preserving embedded factual clauses; predicate-valency omitted-agent accountability compiler | `1` |
| `5` | `l4_typology.py` | `7`-language negation concord, bare-noun multi-reading `AmbiguousClaim`, counterfactuals, corporate apology & scarcity frames | `1` |
| `6` | `l2_fallacy.py` | Circular-reasoning detection, transitive joint-root premise checks, provenance-fabrication blocks, missing-bridge abduction | `1` |
| `7` | `l3_ledger.py` | Per-speaker commitment retraction, proven vs reduced MUS minimality labels, Dung (`1995`) extensions, lazy `LogosSQLiteLedger` | `0, 1, 2` |
| `8` | `portable_receipts.py` | Cross-process `logos-receipt/pilot-1` wire codec, zero-solver proof & dual-model verification, `audit_commitments_strict`, pipe CLI | `1, 2, 3, 7` |
| `9` | `reglint.py` | Explicit heap-stack clause linter separating `definition_refs` cycles from mutual `refs` & exact `Decimal` schedule sums | `0` |
| `10` | `compare.py` | Dual-formalization symmetric-difference comparator with frozen `ExternalSignatureSpec` and replay-verified `DifferenceScenario` | `1, 2` |
| `11` | `solver_bridge.py` | `SMT-LIB v2.6`, `DIMACS CNF`, `TPTP TFF`, and `Lean 4` export; opt-in `Z3` / `cvc5` escalation and differential cross-checking | `0, 1, 2` |
| `12` | `universal_pipeline.py` | `legacy-v04` & `anchored-v1` proposal verifier with per-date validity-window slicing (`<= 64` anchors) and host focus/identity binding | `0, 1, 2, 3` |
| `13` | `upstream_core.py` | Exact 1-D `Decimal` intervals, DTD/entity-blocked `Expat` XML reader, `Akoma Ntoso` adapter, and `ICCMA .af` / `AIF` adapters | `2, 7, 9` |
| `14` | `upstream_xbrl.py` | `xBRL-JSON 1.0` fact loader, QName expansion, duplicate-fact gates, and `Calculations 1.1` interval intersection auditor | `0, 2, 13` |
| `15` | `upstream_dmn.py` | `OMG DMN 1.6 / 1.5` S-FEEL decision-table exact atomic partition verifier with bounded `65,536`-cell Cartesian budget | `0, 13` |
| `16` | `mcp_server.py` | Synchronous dual-framing `stdio MCP` server (`4` protocol revisions, `14` in-memory tools, `10 MiB` frame cap, zero subprocesses) | `0, 1, 2, 3, 9–15` |
| `17` | `cli.py` | Cross-platform UTF-8 CLI (`doctor`, `mcp`, `receipt`, `--mode`, `--verify-proposal*`, `--lint-*`, `--audit-*`, `--export-formal`, `--solve-hybrid`) | `0–2, 4–10, 12–16` |
| `18` | `__init__.py` | Top-level public Python API (`80` exports) with PEP 562 lazy loading for all non-`L0` modules | `0, 1, 3, 7–11, 13–16` |
