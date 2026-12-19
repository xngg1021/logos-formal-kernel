# Logos 形式推演与原文锚定核验内核 `v1.0.0`

[English](README.md) · [简体中文](README.zh-CN.md) · [离线交互门户](docs/index.html) · [实测案例与基准收据](docs/case-studies.zh-CN.md) · [可携带回执与架构手册](docs/portable-receipts-and-architecture.zh-CN.md) · [MCP 与外部求解桥接](docs/mcp-and-solver-bridges.zh-CN.md) · [v0.7.1 架构定稿历史档案](CHARTER-v0.7-OCCAM.zh-CN.md)

**零第三方运行时依赖、纯 Python `3.11+` 标准库实现的确定性形式核验内核，提供多类有界一阶与言据知情推演，内置跨进程零求解可携带回执 `logos-receipt/pilot-1` 与制度条款结构静检，并支持四类上游行业标准窄核验、四类定理证明器导出桥接及双帧 `stdio MCP` 智能体工具服务。**

大语言模型擅长顺畅概括合同、财报公告与多轮发言，遇到严格逻辑与数值约束时却常出现四类可预测的形式失真：将存在观察或分组均值擅自拔高为全称规则 `∀x`，把单方发言 `Says(a, φ)` 直接当作既成事实 `φ`，抹平互不交叠的有效期窗口制造假矛盾，或漏掉跨条款循环定义与高精度附表加总差错。

`logos-formal-kernel` 版本 `1.0.0` 将自然语言提取与确定性形式核验分置两层。内核接收显式提交的前提公式与宿主受控规则表，同时核对 `SHA-256` 锁定的原文引文及 `xBRL-JSON 1.0`、`OMG DMN 1.6`、`OASIS Akoma Ntoso` 与 `ICCMA .af / AIF` 四类行业标准载荷，计算非空真逻辑蕴含 `ENTAILED / REFUTED / NOT_ENTAILED / INCONSISTENT / UNDETERMINED` 与前提相容性 `CONSISTENT / INCONSISTENT / UNDETERMINED`，在求值预算内构造完整词表回放验真的有限 Kripke 反模型，签发并在接收端以零求解器调用独立复核跨进程可携带回执 `logos-receipt/pilot-1`，按需导出四种标准定理证明格式并支持本机 `Z3` 差分对拍，同时通过同步 `stdio MCP` 协议向智能体提供 `14` 项纯内存工具。

### 最短可运行示例

```python
import logos_engine as lg
from logos_engine import json_ast, portable_receipts as receipts

x, c1 = lg.Var("x", "Swan"), lg.Const("c1", "Swan")
some_white = lg.Exists("x", "Swan", lg.Atom("white", (x,)))
all_white = lg.ForAll("x", "Swan", lg.Atom("white", (x,)))

# 1. 保守提纯门禁 Models(Source) ⊆ Models(Purified) 拦截从 ∃x 到 ∀x 的过度承诺
ok, countermodel, _ = lg.check_conservative_purification([some_white], [all_white])
assert ok is False and countermodel is not None

# 2. 跨进程可携带回执 logos-receipt/pilot-1：发送端单次求解，接收端零求解独立复核
premises = [all_white, lg.Atom("observed", (c1,))]
query = {
    "premises": [json_ast.formula_to_dict(f) for f in premises],
    "conclusion": json_ast.formula_to_dict(some_white),
}
wire_bytes = receipts.dumps(receipts.issue(query))
checked = receipts.verify(query, receipts.loads(wire_bytes))
assert checked["verified"] is True and checked["verdict"] == "ENTAILED"

# 3. 确定性导出标准 SMT-LIB v2.6 验证脚本供外部定理证明器复核
smt2_text = lg.to_smtlib2(premises, some_white)
assert "(check-sat)" in smt2_text
```

### 确定性形式核验工作流与专题文档导航

![Logos v1.0.0 确定性形式核验工作流](docs/assets/workflow.zh-CN.svg)

> **核心运行不变量**：主包 `dependencies = []` 仅使用 Python `3.11+` 标准库 · `19 × 19` 模块严格遵守语法树静态锁定的单向下三角导入 · 随 `wheel` 分发的 `portable_receipts` 在零求解搜索与零文件读写下复核闭合证明树与正反双模型 · 独立 `logos-mcp` 服务启动零子进程且零调用方宿主路径读取。

| 专题文档入口 | 内容范围 |
| :--- | :--- |
| **[离线双语交互门户 `docs/index.html`](docs/index.html)** | 零外部依赖的黑白双语离线交互门户，内置可携带回执零求解复核要件推演台 |
| **[实测案例与可复核收据深度报告](docs/case-studies.zh-CN.md)** | `60` 起国际公开档案二审实测，外加七语种《世界人权宣言》与德国车企 `V8/V12` 盲测，以及日本企业谢罪会、四类行业标准和四臂消融 |
| **[十九模块下三角架构与可携带回执手册](docs/portable-receipts-and-architecture.zh-CN.md)** | `logos-receipt/pilot-1` 线级信封、接收方自持原题校验、`audit_commitments_strict` 声明级回执绑定与 `19 × 19` 导入顺序 |
| **[MCP 服务端与外部求解桥接手册](docs/mcp-and-solver-bridges.zh-CN.md)** | `JSONL` 与 `Content-Length` 双帧配额、`14` 项 `MCP` 工具参数契约及 `SMT-LIB / DIMACS / TPTP / Lean 4` 导出规范 |
| **[时序治理与回执确定性回放向量](reviews/v1.0/README.zh-CN.md)** | `262` 道归一化时序治理向量与 `330 × 4` 哈希种子可携带回执字节一致性回放套件 `reviews/v1.0/replay.py` |

---

## 1. 实测案例与分层基准收据速览

原始长篇语料与内部评测脚本均不纳入本净室公开仓库及 `wheel` / `sdist` 发行包。各案例的官方原始网址、锁定短引文与完整复跑代码见 **[实测案例与可复核收据深度报告](docs/case-studies.zh-CN.md)**。

### 1.1 公开权威档案与跨语种实测代表案例

| 案例代号 | 权威出处与领域 | 原件确证的基础命题 vs. 待检强推论 | Logos `v1.0.0` 核验判定 |
| :--- | :--- | :--- | :--- |
| **`A01`** | 美国劳工统计局 `BLS` 非农就业三版档案 | `+14.2` 万→`+15.9` 万→`+7.8` 万三期发布记录联合相容 vs. 将初报值等同于不可直接观测的真实就业增量 | `NOT_ENTAILED`，附双模型可携带回执 |
| **`D01`** | 美国证监会 `SEC EDGAR` `10-K` 与 `10-K/A` | 2025 财年合并净亏损上调 `308,657` 美元且原年报失效 `ENTAILED` vs. 尚在评估中的 2026 年一季报重述 | `ENTAILED` / `NOT_ENTAILED` |
| **`D02 / D03`** | 英格兰银行 `5:4` 议息纪要与欧洲央行加息决议 | 当期政策利率决定与生效日安排 vs. 次年 2 月必加息或欧元区每家商业银行同步上调全部零售存款利率 `∀b:EuroBank` | `NOT_ENTAILED` |
| **`E03`** | 英国最高法院 `UKSC 2025/0144` *Optis v Apple* | 撤销上诉法院每部 `0.15` 美元费率裁定并签发 `logos-proof/v1` vs. 发回高等法院重估费率必低于 `0.15` 美元 | `ENTAILED` / `NOT_ENTAILED` |
| **`E04`** | 世界卫生组织 `WHO` 全球卫生筹资报告 | 高低收入组人均公共卫生支出组均值比 `2,814 / 9 = 312.67` 倍 vs. 逐国两两比较全称拔高 `∀h:HIC ∀l:LIC` | `OVERCOMMITTED` 提纯拦截并输出有限反例 |
| **`UDHR-7`** | 联合国《世界人权宣言》七语种平行条款 | 覆盖 `zh / en / es / ru / de / tr / ja` 的否定呼应构式，含 `45` 组等价对与 `2` 组分歧负对照 | **`47 / 47`** 通过，消除 `12` 例朴素否定奇偶误报 |
| **`DE-6`** | 德国车企 `V8/V12 "Final Edition"` 留出盲测 | 特定底盘代际告别版承诺 `TRIM_OR_SERIES_SCOPED_FAREWELL` vs. 跨代际永久停用某排量发动机 | 预冻结盲测 **`6 / 6`** 命中 |

### 1.2 分层定量基准回执总表

| 评测层级 | 基准套件 | 样本与分母 | 实测结果与回执路径 |
| :--- | :--- | :--- | :--- |
| **第一层：形式演算与真值穷举** | 形式哲学分类基准及 `< / ==`、Dung 与回执真值表全量穷举 | `32` 道哲学逻辑题、`4,096` 种时序图、`512` 种攻防图与 `560` 组命题回执 | **`31 / 32`** 解出见 [`philosophy_32_taxonomy_v060.json`](outputs/philosophy_32_taxonomy_v060.json)；`4,096 + 512 + 560` 全量真值对拍 **`100%`** 吻合 |
| **第二层：时序治理与多种子回放** | 焦点选择器、桥接有效期与 `PYTHONHASHSEED` 回放 | `262` 道时序治理向量；`330` 道回执查询 × `4` 组哈希种子 | **`262 / 262`** 零偏差；**`330 × 4`** 回执字节完全一致，见 [`reviews/v1.0/README.zh-CN.md`](reviews/v1.0/README.zh-CN.md) |
| **第二层：跨语种与冻结提取器** | 七语种官方平行条款与德语稀缺承诺盲测 | `47` 项跨语种等价与分歧核查；`6` 例预冻结留出样本 | **`47 / 47`** 见 [`multilingual_parallel_7lang_receipt.json`](outputs/multilingual_parallel_7lang_receipt.json)；**`6 / 6`** 见 [`de_scarcity_blind_heldout_6_scorecard.json`](outputs/de_scarcity_blind_heldout_6_scorecard.json) |
| **第三层：四臂消融与状态记账** | `24` 题五分类端到端盲测与 `24` 轮世界状态记账 | 人工金标对比模型转写加 Logos；`16` 对探针加 `24` 轮长对话流 | 金标加 Logos **`24 / 24`**，模型语法树加 Logos **`14 / 24`** 且误报降至 `0` 见 [`blind_e2e_ablation_24_scorecard.json`](outputs/blind_e2e_ablation_24_scorecard.json)；状态记账 **`16 / 16`** 与 **`8 / 8`** 见 [`world_bookkeeping_loss_scorecard_v060.json`](outputs/world_bookkeeping_loss_scorecard_v060.json) |

仓库根目录确定性回放：运行 `python -IBS reviews/v1.0/replay.py` 与 `python scripts/verify_receipt_oracle.py` 复验全部时序回放向量与真值表穷举。

---

## 2. 安装方式、`logos receipt` 命令行与 `stdio MCP` 接入

运行环境要求 Python `3.11` 及以上版本，已在 Ubuntu、Windows 与 macOS 三大操作系统及 Python `3.11`、`3.12` 与 `3.13` 组成的 `9` 作业持续集成环境中实测。`25` 成员标准 `wheel` 与 `sdist` 源码包均直接安装含 `portable_receipts` 在内的完整 `logos_engine` 内核，并注册 `logos` 与 `logos-mcp` 两个控制台命令。

### 2.1 安装与全套门禁复验

```bash
# 从 PyPI 或本地检出安装纯标准库运行时，注册 logos 与 logos-mcp 命令，零第三方依赖包
python -m pip install logos-formal-kernel
# 或在本地源码目录安装：
python -m pip install .

# 在任意工作目录跨进程签发并以零求解方式独立复核可携带回执
logos receipt issue examples/entailed.json > /tmp/entailed.receipt.json
logos receipt verify examples/entailed.json /tmp/entailed.receipt.json

# 仅限仓库根目录：安装开发依赖并执行架构与隐私检查、打包验收与回放回归门禁
python -m pip install -e ".[dev]"
python scripts/check_architecture.py
python scripts/check_privacy_and_hygiene.py
python scripts/package_acceptance.py
python -IBS reviews/v1.0/replay.py
python -m pytest -q
```

### 2.2 智能体宿主注册 `logos-mcp`

`logos-mcp` 通过标准输入输出流提供同步 `JSON-RPC 2.0` 服务，兼容按行分隔 `JSONL` 与多头部 `Content-Length` 双帧传输，支持 `2024-11-05`、`2025-03-26`、`2025-06-18` 与 `2025-11-25` 四版 `MCP` 协议。支持 Agent Plugins `1.0.0` 规范的宿主也可读取 [`plugin.json`](plugin.json)、[`mcp.json`](mcp.json) 与 [`skills/formal-verify/SKILL.md`](skills/formal-verify/SKILL.md)。

```bash
claude mcp add logos-formal-kernel -- logos-mcp
codex mcp add logos-formal-kernel -- logos-mcp
```

在 `mcp.json` 或 Hermes Agent 等桌面 `MCP` 客户端中配置：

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

### 2.3 命令行工作模式 `logos`

```bash
# 环境探针、stdio MCP 服务与跨进程零求解可携带回执命令
logos doctor
logos mcp
logos receipt issue ./query.json > ./receipt.json
logos receipt verify ./query.json ./receipt.json

# 内置双轨自检演示，含完整展示模式与纯 L0 窄核模式
logos --mode full
logos --mode academic-l0

# 基于合成制度样例清单与受信规则表的结构化提议批量核验
logos --verify-proposal-jsonl examples/anchored_audit/proposals.jsonl \
  --corpus-manifest examples/anchored_audit/corpus_manifest.json \
  --trusted-rules examples/anchored_audit/trusted_rules.json \
  --audit-profile anchored-v1

# 调用方自备文件的条款静检与形式化比较，外加上游标准核验与外部求解桥接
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

## 3. 十四项纯内存 `stdio MCP` 工具与外部求解桥接

完整的线级报文配额、`JSON-RPC` 批量门禁与无碰撞符号分配规则见 **[MCP 服务端与外部求解桥接参考手册](docs/mcp-and-solver-bridges.zh-CN.md)**。

| 工具名称 | 核心用途 | 返回载荷与溯源契约 |
| :--- | :--- | :--- |
| `logos_doctor` | 运行环境与内存求解器探针 | 返回内核版本 `1.0.0`、`supported_mcp_protocols` 与预加载 `z3` 状态，零子进程调用 |
| `logos_check_entailment` | 多类一阶与 `Says / Knows` 蕴含核验 | 返回五态 `verdict`，附窄片段 `proof_certificate_verified` 或可空 `countermodel` |
| `logos_check_consistency` | 前提集合联合可满足性核验 | 返回 `CONSISTENT`、`INCONSISTENT` 或 `UNDETERMINED`，附证明核验状态或可空 `model_witness` |
| `logos_check_purification` | 保守提纯核验 `Models(S) ⊆ Models(A)` | 合取与析取读法均拦截拔高承诺的改写，输出完整词表回放验真的 `countermodel` |
| `logos_compare_formalizations` | 双候选形式化方案对称差比较 | 区分语义等价、单向蕴含或双向分歧，输出回放验真的 `difference_scenarios` |
| `logos_lint_clauses` | 合同与制度条款结构静态检查 | 拆开阻断性 `definition_refs` 循环定义与普通互引，并用 `Decimal` 核对附表加总 |
| `logos_verify_proposal` | 纯内存 `legacy-v04` 提议核验 | 将已证形式矛盾同 `attribution_status` 及 `attribution_blockers` 分离输出 |
| `logos_export_formal` | 导出 `smtlib2`、`dimacs`、`tptp` 或 `lean4` | 输出确定性验证工件，其中 `lean4` 必填 `conclusion` 且拒绝失真拍平模态道义算子 |
| `logos_solve_hybrid` | `L0` 与时序求解加可选 `z3-python` 升级 | 先跑原生 `L0`，仅对未决经典一阶查询调用预加载 `z3` 并记录 `resolved_by` |
| `logos_cross_check_smt` | 原生 `L0` 与预加载 `z3` 独立差分对拍 | 两侧独立求解后输出 `AGREEMENT` 或 `EXTERNAL_REFINED_UNDETERMINED` 等对拍结论 |
| `logos_audit_xbrl_json` | `xBRL-JSON 1.0` 与 `Calculations 1.1` 区间核验 | 展开 `QName` 并执行同坐标重复事实门禁与舍入或截断区间相交核验 |
| `logos_analyze_dmn_table` | `OMG DMN 1.6 / 1.5` 决策表完备划分核验 | 禁 `DTD / ENTITY`，在 `65,536` 单元预算内检测重叠冲突、漏判缺口及并集遮蔽 |
| `logos_lint_akoma_ntoso` | `OASIS Akoma Ntoso` 立法 `XML` 结构静检 | 兼容三版命名空间，抽取 `FRBR` 版本标识与引用图并执行 `reglint` 静检 |
| `logos_audit_argumentation` | `ICCMA .af` 论辩求解与 `AIF` 投影核验 | 求解 `p af <n>` 基础扩展，拦截 `AIF` 多说话人冲突及 `CA -> RA / PA` 有损拍平 |

---

## 4. 单向下三角十九模块架构与各层职责分工

`logos_engine/` 内的十九个模块严格按 `0` 至 `18` 单向下三角顺序排列，由 [`scripts/check_architecture.py`](scripts/check_architecture.py) 通过 Python 抽象语法树静态核验。冷启动 `import logos_engine` 仅加载 `l0_calculus`，其余模块经 `PEP 562` `__getattr__` 按需加载，标准库 `sqlite3` 仅在实例化 `LogosSQLiteLedger` 时惰性导入。完整依赖表与线级回执规范见 **[单向下三角十九模块架构与跨进程零求解可携带回执手册](docs/portable-receipts-and-architecture.zh-CN.md)**。

```text
0 invariants -> 1 l0_calculus -> 2 json_ast -> 3 proofcheck -> 4 l1_evaporator
-> 5 l4_typology -> 6 l2_fallacy -> 7 l3_ledger -> 8 portable_receipts -> 9 reglint
-> 10 compare -> 11 solver_bridge -> 12 universal_pipeline -> 13 upstream_core
-> 14 upstream_xbrl -> 15 upstream_dmn -> 16 mcp_server -> 17 cli -> 18 __init__
```

### 各层输入与核验职责分工

- **引文逐字定位与形式转写分工**：`EXACT_SPAN_VERIFIED` 校验引述子串逐字出现在 `SHA-256` 锁定的源文档内；公式谓词是否贴合原文句意由宿主工作流或审阅人复核。
- **接收方自持原题的跨进程零求解复核**：`portable_receipts.verify(expected_query, packet)` 以接收方本地传入的原题及 `domain_mode`、`epistemic_system` 与 `allow_infinite_model` 三项语义设置为准，在不调用求解器的前提下复核 `logos-proof/v1` 闭合证明树或 `NOT_ENTAILED` 正反双模型见证。
- **发言人内部自洽与跨主体联合相容分工**：`l3_ledger.audit_commitments` 按 `consistency_scope = "per_speaker"` 独立核查每位发言人的内部一致性，标记同一发言人前后自相矛盾 `E06_SPEAKER_SELF_CONTRADICTION` 并计算跨主体 Dung 攻防扩展；如需检验多名发言人的选定命题能否同时成立，宿主可将相应公式合并传入 `check_consistency`。
- **有效期时间片切分与有界 `UNDETERMINED` 汇报**：`universal_pipeline.verify_proposal_record` 在 `strict_governance=True` 下按最多 `64` 个不同起点切分交叠有效期时间片以核对义务与事实，拒绝跨日期拼接并标记 `REJECTED_TEMPORAL_FLATTENING`。每当有限域规模或求值步数耗尽仍未得闭合证明或验真反例时，内核返回 `UNDETERMINED`，并将 `z3-python`、`z3-cli` 与 `cvc5-cli` 等可选外部求解输出单独记入 `resolved_by` 字段。

---

## 5. 作者署名、版本治理与许可协议

- **作者**：Junfu Shi，署名 `SJF` / [`@xngg1021`](https://github.com/xngg1021)。
- **分支与标签完整性保护**：远端默认分支 `main` 强制线性提交链并禁止强制推送，本净室公开仓自 `v1.0.0` 起的语义化版本标签 `v*` 锁定为不可变附注标签，正式构建制品附带 `SHA256SUMS` 与 `release-manifest.json` 清单。[`CHARTER-v0.7-OCCAM.zh-CN.md`](CHARTER-v0.7-OCCAM.zh-CN.md) 保留 `v0.7.1` 阶段 `13` 模块设计说明，`v1.0.0` 现行 `19 × 19` 单向下三角导入顺序以 [`scripts/check_architecture.py`](scripts/check_architecture.py) 为准。
- **许可协议**：本仓库受保护内容适用 **Source Lineage License Version 1.0**，机器可读标识为 `LicenseRef-Source-Lineage-1.0`，英文标准原文见 [LICENSE](LICENSE)。[`docs/case-studies.zh-CN.md`](docs/case-studies.zh-CN.md) 引用的官方公开档案短引片段按 `SLL 1.0` 第 `3.3` 条与第 `7.3` 条受各自原始来源条款约束；`examples/` 下的可运行演示样本均为合成数据。
