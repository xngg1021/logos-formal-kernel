# Empirical Case Studies & Reproducible Verification Receipts (`v1.0.0`)

[English](case-studies.md) · [简体中文](case-studies.zh-CN.md) · [Portable Receipts & Architecture](portable-receipts-and-architecture.md) · [MCP & Solver Bridges](mcp-and-solver-bridges.md) · [Interactive Portal](index.html) · [Back to English Homepage](../README.md)

`logos-formal-kernel` (`v1.0.0`) has been stress-tested across official statistical revisions, securities restatements, central-bank decisions, supreme-court judgments, cross-linguistic legal parallel clauses, corporate scarcity pledges, industrial compliance formats, and formal calculus sweeps. All raw text corpora and internal discourse harnesses remain physically excluded from this clean-room public repository and from `wheel` and `sdist` distributions; this report documents the primary-source locators, short factual quotes, formal encodings, and reproducible verification receipts.

---

## 1. Official Public-Record Audit: 60 Events, 80 Primary Sources & 262 Temporal Vectors

Across `60` public-record events (`80` dated official releases spanning labor statistics, aerospace, transport safety, central banking, securities filings, and judicial records, source-audited on `2026-12-17` UTC), Logos separates **what an official release establishes at its publication timestamp** from **stronger universal, future, or unattributed conclusions** that language models routinely conflate. Full third-party webpage snapshots remain outside the repository and release archives; each public card below cites only the canonical official URL and a brief factual quote (`<= 20` words). In `v1.0.0`, [`reviews/v1.0/replay.py`](../reviews/v1.0/replay.py) replays `262` normalized temporal-governance vectors (`0` mismatches) plus `330` parameterized portable-receipt queries (`31` logical templates instantiated across the `60` event schemas × `4` `PYTHONHASHSEED` subprocesses), and `tests/test_v100_primary_case_receipts.py` executes live `v1.0.0` kernel and zero-solver portable-receipt checks across all `8` showcased cases (`A01`, `D01`, `D02`, `D03`, `D06`, `E02`, `E03`, `E04`).

### Selected Primary-Source Case Cards

| Case ID | Domain & Official Source | Verbatim Short Quote & Publication Date | Verified Base Claim vs. Unentailed Stronger Claim | Logos `v1.0.0` Verdict & Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| **`A01`** | **U.S. Labor Statistics**<br>[BLS Sep 6](https://www.bls.gov/news.release/archives/empsit_09062024.htm) · [Oct 4](https://www.bls.gov/news.release/archives/empsit_10042024.htm) · [Nov 1, 2024](https://www.bls.gov/news.release/archives/empsit_11012024.htm) | `"Total nonfarm payroll employment increased by 142,000 in August"` → `"the change for August was revised up by 17,000, from +142,000 to +159,000"` → `"revised down by 81,000, from +159,000 to +78,000"` | **Base**: BLS published `+142k` on Sep 6, `+159k` on Oct 4, and `+78k` on Nov 1.<br>**Stronger**: The initial `+142k` figure equals the unobserved true August employment gain. | Dated `Says` / vintage claims are jointly `CONSISTENT`; equating any single vintage to unobserved truth is `NOT_ENTAILED` (dual-model portable receipt). |
| **`D01`** | **SEC Financial Restatement**<br>[Form 10-K (2026-03-26)](https://www.sec.gov/Archives/edgar/data/1505497/000149315226012925/form10-k.htm) · [Form 10-K/A (2026-12-15)](https://www.sec.gov/Archives/edgar/data/1505497/000121390026130193/ea0315520-10ka1_biorestor.htm) | `"net loss of $14,241,975"` (10-K) vs. `"increased the Company’s net loss for 2025 by $308,657, from $14,241,975 to $14,550,632"` (10-K/A) | **Base**: FY2025 net loss was restated by `+$308,657` and reliance on the original 10-K was withdrawn.<br>**Stronger**: Q1 2026 financial statements (`2026-03-31`) are also confirmed for restatement. | Exact `Decimal` delta reconciles; non-reliance on original 10-K is `ENTAILED`; Q1 2026 restatement (still under assessment) is `NOT_ENTAILED`. |
| **`D02 / D03`** | **Central-Bank Policy Transmission**<br>[Bank of England (2026-12-17)](https://www.bankofengland.co.uk/-/media/boe/files/monetary-policy-summary-and-minutes/2026/monetary-policy-summary-and-minutes-december-2026.pdf#page=3) · [ECB (2026-12-17)](https://www.ecb.europa.eu/press/press_conference/monetary-policy-statement/shared/pdf/ecb.ds261217~7bd3260d91.en.pdf#page=1) | BoE: `"voted by a majority of 5-4 to maintain Bank Rate at 4%"`<br>ECB: `"three key ECB interest rates by 25 basis points … effect from 23 December 2026"` | **Base**: BoE held Bank Rate at `4%` (`5–4`); ECB raised three policy rates by `25bp` effective Dec 23.<br>**Stronger**: BoE will hike in Feb 2027; every euro-area commercial bank raises all retail deposit rates by `25bp` on Dec 23. | Policy-rate decisions leave future meeting votes and commercial-bank retail product pricing `∀b:EuroBank` open (`NOT_ENTAILED`). |
| **`D06`** | **Multi-Metric Cash-Flow Coexistence**<br>[Oracle Q2 FY27 Release (2026-12-14)](https://investor.oracle.com/investor-news/news-details/2026/Oracle-announces-Strong-Q2-Results-beating-revenue-guidance-by-nearly-1-billion/default.aspx) | `"operating cash flow of $6.4 billion … Free cash flow … was negative $24.4 billion"` | **Base**: Same-quarter operating cash flow (`+$6.4B`) and free cash flow (`-$24.4B`) coexist under distinct accounting definitions.<br>**Stronger**: Second-half FY27 actual free cash flow is guaranteed to reach `>= -$5.0B`. | Distinct accounting predicates coexist (`CONSISTENT`); forward guidance remains unverified for realized H2 outcomes (`NOT_ENTAILED`). |
| **`E02`** | **EU Accession Cumulative Chapters**<br>[Council of the EU Dec 15](https://www.consilium.europa.eu/en/press/press-releases/2026/12/15/enlargement-eu-and-montenegro-provisionally-close-accession-negotiations-on-financial-services-and-transport-policy/) · [Nov 19, 2026](https://www.consilium.europa.eu/en/press/press-releases/2026/11/19/enlargement-eu-and-montenegro-close-accession-negotiations-on-taxation-and-regional-policy/) | `"a total of twenty-five of these chapters have now been provisionally closed"` (Nov 19) → `"a total of twenty-seven of these chapters have now been provisionally closed"` (Dec 15) | **Base**: Cumulative provisionally closed chapters rose from `25` to `27` across two intergovernmental conferences.<br>**Stronger**: All `33` chapters will be closed by `2026-12-31`. | Disjoint validity windows block false temporal flattening (`REJECTED_TEMPORAL_FLATTENING` when flattened); year-end completion is `NOT_ENTAILED`. |
| **`E03`** | **Judicial Revocation & Open Remand**<br>[UK Supreme Court `UKSC 2025/0144`](https://www.supremecourt.uk/cases/judgments/uksc-2025-0144) · [Court of Appeal `EWCA Civ 552`](https://caselaw.nationalarchives.gov.uk/ewca/civ/2025/552) | EWCA: `"a FRAND rate of $0.15 DPU"`<br>UKSC: `"We would therefore allow the appeal and set aside the Court of Appeal’s determination."` | **Base**: UKSC set aside the `$0.15/unit` determination and remanded valuation to the High Court.<br>**Stronger**: The High Court's future reassessed rate is strictly below `$0.15/unit`. | Revocation of binding force is `ENTAILED` (`logos-proof/v1`); specific remanded rate direction is `NOT_ENTAILED`. |
| **`E04`** | **Ecological Group-Mean Gap**<br>[WHO Global Health Financing (2026-12-11)](https://www.who.int/news/item/11-12-2026-high-income-countries-spend-over-300-times-more-on-health-per-person-than-low-income-countries-new-who-report) | `"The difference in public spending on health per capita now exceeds 300 to 1"` (`$2,814` vs. `$9`, `312.67x`) | **Base**: Group-average public health spending per person exceeds `300:1` across HIC vs. LIC aggregates.<br>**Stronger**: Every individual high-income country exceeds `300x` every low-income country (`∀h ∀l`). | `check_conservative_purification` blocks upgrading a group-mean ratio into pairwise `∀h ∀l` (`OVERCOMMITTED`, finite countermodel). |

### Runnable Primary-Source Receipt Reproduction

```python
import logos_engine as lg
from logos_engine import json_ast, portable_receipts as receipts

# E04 (WHO 2026): Group-average ratio (> 300:1) vs. pairwise universal claim ∀h ∀l
h, l = lg.Var("h", "HighIncomeCountry"), lg.Var("l", "LowIncomeCountry")
group_ratio = lg.Atom("group_mean_public_health_ratio_gt_300_to_1")
hic_c = lg.Atom("in_who_report", (lg.Const("hic_1", "HighIncomeCountry"),))
lic_c = lg.Atom("in_who_report_lic", (lg.Const("lic_1", "LowIncomeCountry"),))
pairwise_all = lg.ForAll("h", "HighIncomeCountry", lg.ForAll("l", "LowIncomeCountry", lg.Atom("pair_gt_300x", (h, l))))

ok_purify, cm, _ = lg.check_conservative_purification([group_ratio, hic_c, lic_c], [pairwise_all])
assert ok_purify is False and cm is not None

query = {
    "premises": [json_ast.formula_to_dict(f) for f in (group_ratio, hic_c, lic_c)],
    "conclusion": json_ast.formula_to_dict(pairwise_all),
}
packet = receipts.issue(query)
verified = receipts.verify(query, receipts.loads(receipts.dumps(packet)))
assert verified["verified"] is True and verified["verdict"] == "NOT_ENTAILED"
```

---

## 2. Cross-Linguistic Negation, Scarcity Pledges & Attribution Isolation

Natural-language compliance failures often stem from surface syntax: negative concord in Romance, Slavic, and Turkic languages, epistemic litotes in Japanese corporate apologies, or trim-scoped vs. platform-scoped German automotive pledges. `l4_typology.py`, `l1_evaporator.py`, and `universal_pipeline.py` formalize these constructions explicitly:

| Case Family | Languages & Source Scope | Formal Target & Failure Prevented | Recorded Result & Receipt |
| :--- | :--- | :--- | :--- |
| **UN Universal Declaration of Human Rights Parallel Clauses** | `7` official languages (`zh, en, es, ru, de, tr, ja`), `45` parallel pairs + `2` divergence controls | Prevents naive negation-parity counters from misclassifying Spanish/Russian/Turkish negative concord (`nadie`, `никто не`, `hiç kimse ... -madı`) as double-negation affirmatives | **`47 / 47`** checks passed; `12` naive parity false clashes prevented ([`multilingual_parallel_7lang_receipt.json`](../outputs/multilingual_parallel_7lang_receipt.json)) |
| **German Automaker V8/V12 `"Final Edition"` Scarcity Pledges** | `de / en` official press releases (`TRIM_OR_SERIES_SCOPED_FAREWELL` vs. `UNCONDITIONAL_ENGINE_TERMINATION`) | Distinguishes a generation-scoped farewell edition from an unconditional powertrain ban across future model series; tested on a pre-frozen blind held-out set | **`6 / 6`** blind held-out cases matched without rule tuning ([`de_scarcity_blind_heldout_6_scorecard.json`](../outputs/de_scarcity_blind_heldout_6_scorecard.json)) |
| **Japanese Corporate Shazai Apologies vs. MLIT Inspections** | `ja` press-conference safety declarations vs. Ministry of Land, Infrastructure, Transport and Tourism inspection orders | Separates `EPISTEMIC_LITOTES_POSSIBLE` (`"cannot deny the possibility"`) from categorical clearance claims that clash directly with regulator defect findings | Exact `EXACT_SPAN_VERIFIED` quote grounding and `Says` vs. regulator-fact conflict separation |
| **Keynote Brand Endorsement vs. Legal-Entity Ring-Fencing** | Executive product-launch commitments vs. post-incident subsidiary terms of service | Isolates `Says(exec_keynote, BackedByGroup(product))` from `Says(legal_filings, LiableOnly(shell_entity))` and surfaces omitted-agent passive voice (`L1_OMITTED_AGENT_INQUIRY`) | Preserves per-speaker `Says` channels and flags missing cross-entity bridge axioms |
| **Longitudinal Corporate Charters & Deontic Climate Pledges** | `2004–2026` public governance charters / AI principles diffs & public `O(¬private_jet)` advocacy vs. observed flight logs | Separates direct literal contradiction (`P ∧ ¬P`) from deontic non-compliance (`O(φ) ∧ ¬φ`), which is satisfiable in `KD` deontic logic unless bridged by a compliance norm | Zero false literal-contradiction labels; `COMPLIANCE_VIOLATION` emitted only on concurrent validity windows |

---

## 3. Upstream Industrial Standards Verification (`v0.9` -> `v1.0` Kernel)

`logos_engine/upstream_core.py`, `upstream_xbrl.py`, and `upstream_dmn.py` verify four structured compliance and argumentation standards directly in pure Python standard library:

1. **`xBRL-JSON 1.0` & `Calculations 1.1` (`logos_audit_xbrl_json`)**: Expands QNames, enforces duplicate-fact consistency across identical dimensional coordinates, and checks parent-child summation against exact `Decimal` rounding (`round_to_nearest`) or truncation intervals, returning `VERIFIED_BINDINGS`, `INCONSISTENT`, or `NO_APPLICABLE_BINDINGS`.
2. **`OMG DMN 1.6 / 1.5` S-FEEL Decision Tables (`logos_analyze_dmn_table`)**: Parses XML with DTD/entity expansion blocked, computes exact 1-D atomic interval partitions with integer lattice tightening across up to `65,536` Cartesian cells, and pinpoints rule overlaps, conflicting outputs, coverage gaps, and priority shadowing.
3. **`OASIS Akoma Ntoso` Legislative XML (`logos_lint_akoma_ntoso`)**: Supports `AKN 3.0 / 3.1 / CSD03` namespaces, extracts `FRBR` work/expression URIs and section anchors, separates `definition_refs` cycles from ordinary cross-references, and runs `reglint` schedule checks.
4. **`ICCMA .af` & `AIFdb / OVA3` Argumentation (`logos_audit_argumentation`)**: Solves `p af <n>` grounded extensions via least-fixed-point iteration and projects `AIF` JSON graphs while rejecting conflicting multi-speaker locution bindings (`AIF_CONFLICTING_LOCUTION_SPEAKER`) and lossy `CA -> RA` / `PA` flattenings.

---

## 4. Formal Calculus Sweeps, End-to-End LLM Ablation & State Bookkeeping

| Evaluation Tier | Benchmark Suite | Scope & Denominator | Recorded Outcome & Artifact |
| :--- | :--- | :--- | :--- |
| **Tier 1: Calculus & Exhaustive Oracles** | Formal philosophy & non-classical logic taxonomy | `32` classic problems (Chisholm `CondObl`, `S5` epistemic, Reiter defaults, lottery paradox, `(Q, <)` Zeno dense order) | **`31 / 32`** solved (`1` documented semantic boundary retained) · [`philosophy_32_taxonomy_v060.json`](../outputs/philosophy_32_taxonomy_v060.json) |
| **Tier 1: Calculus & Exhaustive Oracles** | Exhaustive temporal, Dung & portable-receipt truth-table sweeps | All `4,096` 3-event `< / ==` graphs, all `512` 3-node Dung graphs, and all `560` 2-variable propositional entailment pairs | **`100%`** oracle agreement across `4,096 + 512 + 560` cases; zero solver calls during `portable_receipts.verify` ([`scripts/verify_receipt_oracle.py`](../scripts/verify_receipt_oracle.py)) |
| **Tier 2: Temporal Governance Replay** | Normalized focus-selector & multi-date validity matrix | `262` temporal-governance proposals (`52` focus/bridge + `192` 2-date boolean matrix + `18` interval layouts) & `330 × 4`-seed receipts | **`262 / 262`** (`mismatches = 0`, outcome SHA-256 `420181b5...`); **`330 × 4`** hash-seed byte parity (`fbbcc9b4...`) · [`reviews/v1.0/`](../reviews/v1.0/README.md) |
| **Tier 3: 4-Arm LLM Ablation** | `24`-item 5-class blind end-to-end ablation | Direct LLM vs. ungated LLM AST vs. LLM AST + Logos vs. human gold AST + Logos | Human gold AST + Logos: **`24 / 24`**; ungated LLM AST: `10 / 24` (`2` false conflict alarms); LLM AST + Logos: **`14 / 24`** (`0` false conflict alarms, isolating NL-to-AST translation as the frontend bottleneck) · [`blind_e2e_ablation_24_scorecard.json`](../outputs/blind_e2e_ablation_24_scorecard.json) |
| **Tier 3: Multi-Turn Bookkeeping** | Long-horizon world state & calendar/ledger invariants | `16` paired probes + `24`-turn dialogue stream with `1` validator-guided rewrite pass | **`16 / 16`** paired invariants (catching leap-day weekday clash `WM_04`); `24`-turn stream rose from `6 / 8` to **`8 / 8`** (`5 / 5` rewrites verified) · [`world_bookkeeping_loss_scorecard_v060.json`](../outputs/world_bookkeeping_loss_scorecard_v060.json) |
