# 单向下三角十九模块架构与跨进程零求解可携带回执手册 `v1.0.0`

[English](portable-receipts-and-architecture.md) · [简体中文](portable-receipts-and-architecture.zh-CN.md) · [实测案例与基准报告](case-studies.zh-CN.md) · [MCP 与求解桥接手册](mcp-and-solver-bridges.zh-CN.md) · [离线交互门户](index.html) · [返回中文首页](../README.zh-CN.md)

本手册说明 `logos-formal-kernel` 版本 `1.0.0` 的 `19 × 19` 单向下三角模块导入顺序、`logos_engine/portable_receipts.py` 实现的跨进程零求解可携带回执协议 `logos-receipt/pilot-1`，以及多轮承诺账本的声明级回执优先级绑定规则 `audit_commitments_strict`。

---

## 1. 跨进程零求解可携带回执 `portable_receipts.py`

在多智能体协作与异地复核场景中，接收方需要跨进程或跨机器核对一条形式推演结论，既不能轻信发送方附带的文本结论标签，也无需在本机重跑有界表列搜索。`logos_engine/portable_receipts.py` 随标准 `wheel` 一并分发，零第三方运行时依赖，落实三项核心契约：

1. **接收方自持原题与语义参数**：`verify(expected_query, packet)` 始终以接收方本地传入的 `premises`、`conclusion`、`domain_mode`、`epistemic_system` 与 `allow_infinite_model` 为准。即使发送方回执本身的校验和完好，只要所绑定的原题或模态公理系统与接收方预期不符，校验即以 `wrong-query` 拒收。
2. **四类确定性判定全程零求解复核**：
   - `ENTAILED` 与 `REFUTED`：同时核验前提非空可满足见证 `premise_sat_witness` 与窄片段表列闭合证明树 `logos-proof/v1`，交由 `proofcheck.py` 逐节点核对规则应用与分支闭合。
   - `INCONSISTENT`：核验仅针对前提集合构造的表列闭合证明树 `logos-proof/v1`，并要求 `premise_sat_witness` 与 `countermodel` 均为空。
   - `NOT_ENTAILED`：同时对两份完整词表有限 Kripke 模型执行严格求值回放，其中 `evidence.countermodel` 满足 `前提 ∧ ¬结论`，`positive_model` 满足 `前提 ∧ 结论`，无需重新搜索即可证实结论及其否定均不被前提蕴含。
3. **抽象语法树静态锁定的零求解与零文件读写接口**：[`scripts/check_architecture.py`](../scripts/check_architecture.py) 直接解析 `portable_receipts.py` 语法树，除签发函数 `issue` 外禁止任何函数触碰求解器入口，除命令行入口辅助函数 `_read` 与 `main` 外禁止任何库函数触碰文件或标准流读写。

### 1.1 Python 接口与命令行管道快速上手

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

# 发送方：单次求解并序列化为不超过 1 MiB 的规范 UTF-8 字节流
packet = receipts.issue(query)
wire_bytes = receipts.dumps(packet)

# 接收方：以自持原题执行零求解独立复核
checked = receipts.verify(query, receipts.loads(wire_bytes))
assert checked["verified"] is True and checked["verdict"] == "ENTAILED"
```

安装 `wheel` 后，可在任意工作目录通过 `logos receipt` 或 Python 模块入口完成二进制流签发与复核：

```bash
# 通过标准输入输出管道签发并复核，查询与回执两个路径参数至多一处使用 `-`
logos receipt issue examples/entailed.json > /tmp/entailed.receipt.json
logos receipt verify examples/entailed.json /tmp/entailed.receipt.json

# 或在隔离模式 (-IB) 下直接调用内核模块复核双模型独立回执
python -IB -m logos_engine.portable_receipts verify examples/independent.json receipts/independent.json
```

### 1.2 线级信封字段与确定性拒绝码

| 信封字段或退出码 | 契约说明 |
| :--- | :--- |
| `protocol` | 固定线级协议标识 `"logos-receipt/pilot-1"` |
| `query` | 规范化原题对象，含 `premises`、`conclusion`、`domain_mode`、`epistemic_system` 与 `allow_infinite_model` |
| `evidence` | 规范化 `EvaluationReceipt` 字典，承载 `logos-proof/v1` 闭合树或有限反模型 |
| `positive_model` | 当 `verdict == "NOT_ENTAILED"` 时必填的正向有限 Kripke 见证，其余判定固定为 `null` |
| `sha256` | 对 `{protocol, query, evidence, positive_model}` 规范 UTF-8 JSON 计算的十六进制 `SHA-256` |
| 退出码 `2`：`input-format` | 非法 JSON、重复键、`NaN`、超出 `1 MiB` 上限、语法树深度超 `32` 或节点超 `512`，以及损坏信封 |
| 退出码 `2`：`wrong-query` | 回执信封自身完整，但其中绑定的原题或语义选项与接收方预期不一致 |
| 退出码 `2`：`portable-evidence-unavailable` | 求解触及有界搜索上限 `UNDETERMINED`、依赖无限稠密序见证，或超出窄片段证明树覆盖范围 |
| 退出码 `2`：`replay-budget` | 有限模型递归真值回放超出 `MAX_MODEL_EVAL_STEPS = 200,000` 步预算 |

---

## 2. 承诺账本的声明级回执优先级绑定 `audit_commitments_strict`

当两名发言人提出互斥主张，例如甲主张 `P` 而乙主张 `¬P`，并启用 `defeat_policy="verified_receipt_priority"` 时，宿主在未授信报文之外维护本地 `trusted_registry`。`audit_commitments_strict` 仅在同时满足以下三项条件时授予单向击败优先级：

1. `claim.verified_receipt_id` 为非空字符串且存在于宿主传入的 `trusted_registry`；
2. `trusted_registry[rid]["status"] == "verified"`，精确区分大小写与前后空白；
3. `trusted_registry[rid]["claim_id"] == claim.claim_id`，防止其他声明借用同一回执编号冒领优先级。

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

## 3. `19 × 19` 单向下三角模块导入顺序

`logos_engine/` 由层序 `0` 至 `18` 的十九个单一职责模块组成。[`scripts/check_architecture.py`](../scripts/check_architecture.py) 在不导入运行模块的前提下扫描全部静态导入与字面量动态加载位点，锁定 `目标层序 < 调用方层序` 与零第三方运行时依赖，仅 `solver_bridge.py` 允许按需可选导入 `z3`，并将标准库 `sqlite3` 限制在 `l3_ledger.py` 的 `LogosSQLiteLedger.__init__` 内部按需加载。冷启动 `import logos_engine` 仅加载 `l0_calculus`，其余模块均通过 `PEP 562` `__getattr__` 惰性解析。

| 层序 | 模块文件 | 核心职责 | 允许导入的前置层序 |
| :--- | :--- | :--- | :--- |
| `0` | `invariants.py` | 独立 `decimal.Context` 精确分项配平与附整数秩或有向环证书的 `< / ==` 时序求解 | 无内部依赖 |
| `1` | `l0_calculus.py` | 多类有界一阶逻辑与二元条件义务 `CondObl`，支持 `Says / Knows`、分层默认推理与 `(Q, <)` 稠密序见证，输出窄片段闭合树及严格极小冲突核 | 无内部依赖 |
| `2` | `json_ast.py` | 严格 JSON 语法树编解码，浮点统一转 `Decimal` 并拒收重复键，执行深度 `<= 32` 与节点 `<= 512` 准入限额及规范 `SHA-256` 摘要 | `0, 1` |
| `3` | `proofcheck.py` | 零求解器调用的命题与常域一阶表列闭合证明树 `logos-proof/v1` 检查器及时序证书复核器 | `0, 1` |
| `4` | `l1_evaporator.py` | 保留内嵌事实条件的套话脱水器与区分零价天气谓词和施事省略的动词配价编译器 | `1` |
| `5` | `l4_typology.py` | 七语种否定呼应与东亚光杆名词多读法 `AmbiguousClaim`，兼顾虚拟条件句及企业道歉与稀缺承诺构式 | `1` |
| `6` | `l2_fallacy.py` | 循环论证检测与传递根前提联合一致性核查，同时执行伪造溯源标签拦截与缺失桥接前提反推 | `1` |
| `7` | `l3_ledger.py` | 按发言人隔离的多轮撤回核查与已证极小核标注，配合 Dung 论辩扩展求解及惰性 `LogosSQLiteLedger` | `0, 1, 2` |
| `8` | `portable_receipts.py` | 跨进程 `logos-receipt/pilot-1` 线级编解码与零求解证明双模型复核，提供 `audit_commitments_strict` 及二进制管道入口 | `1, 2, 3, 7` |
| `9` | `reglint.py` | 显式堆内存栈条款扫描器，区分阻断性 `definition_refs` 定义环与普通互引并核对 `Decimal` 附表加总 | `0` |
| `10` | `compare.py` | 支持冻结外部签名 `ExternalSignatureSpec` 的双候选形式化对称差比较器与回放验真反例生成 | `1, 2` |
| `11` | `solver_bridge.py` | 导出 `SMT-LIB v2.6`、`DIMACS CNF`、`TPTP TFF` 与 `Lean 4` 工件，配可选 `Z3 / cvc5` 混合升级与双向差分对拍 | `0, 1, 2` |
| `12` | `universal_pipeline.py` | `legacy-v04` 与 `anchored-v1` 提议核验管线，按最多 `64` 个起点切分有效期时间片并核对宿主焦点与共指绑定 | `0, 1, 2, 3` |
| `13` | `upstream_core.py` | 一维精确 `Decimal` 开闭区间与禁 `DTD / ENTITY` 的 `Expat XML` 读取器，配 `Akoma Ntoso` 及 `ICCMA .af / AIF` 适配器 | `2, 7, 9` |
| `14` | `upstream_xbrl.py` | `xBRL-JSON 1.0` 事实加载与 `QName` 展开，执行重复事实门禁及 `Calculations 1.1` 舍入或截断区间相交核验 | `0, 2, 13` |
| `15` | `upstream_dmn.py` | `OMG DMN 1.6 / 1.5` `S-FEEL` 决策表完备原子划分静态核验器，内置 `65,536` 单元笛卡儿积预算上限 | `0, 13` |
| `16` | `mcp_server.py` | 同步双帧 `stdio MCP` 服务端，支持四版协议与十四项纯内存工具，`10 MiB` 单帧限额且零子进程调用 | `0, 1, 2, 3, 9–15` |
| `17` | `cli.py` | 跨平台 `UTF-8` 命令行入口，涵盖 `doctor`、`mcp`、`receipt`、`--mode` 以及提议核验与行业标准静检 | `0–2, 4–10, 12–16` |
| `18` | `__init__.py` | 顶层公开接口共导出 `80` 项符号，对非 `L0` 模块统一按 `PEP 562` 按需惰性加载 | `0, 1, 3, 7–11, 13–16` |
