# MCP 服务端与外部求解桥接参考手册 `v1.0.0`

[English](mcp-and-solver-bridges.md) · [简体中文](mcp-and-solver-bridges.zh-CN.md) · [可携带回执与架构手册](portable-receipts-and-architecture.zh-CN.md) · [实测案例与基准报告](case-studies.zh-CN.md) · [离线交互门户](index.html) · [返回中文首页](../README.zh-CN.md)

本手册说明 `logos_engine/mcp_server.py`、`logos_engine/upstream_*.py` 与 `logos_engine/solver_bridge.py` 的传输协议和资源限额，并列出工具参数契约与外部形式化求解器互通规范。

---

## 1. 双帧 `stdio MCP` 传输协议与隔离契约

`logos-mcp` 与 `python -m logos_engine.cli mcp` 通过二进制标准输入输出流运行纯标准库同步 `JSON-RPC 2.0` 服务，进程生命周期与退出由宿主客户端接管。

### 1.1 协议版本协商与双帧编码

- **支持协商的协议修订版**：支持 `2024-11-05`、`2025-03-26`、`2025-06-18` 与 `2025-11-25` 四个版本，遇到未知版本号时按规范回退至 `2024-11-05`，同时支持只读 `server/discover` 自描述查询。
- **批量请求门禁**：仅在会话协商为 `2025-03-26` 时允许发送不超过 `64` 项的 `JSON-RPC 2.0` 数组批请求，且 `initialize` 握手请求严禁混入批数组。
- **双帧线级兼容**：
  1. **按行分隔 `JSONL`**：以 `\n` 或 `\r\n` 结尾的单行 `UTF-8` JSON 帧，仅剥离 `RFC 8259` 规定的四种标准空白字节 `0x20`、`0x09`、`0x0A` 与 `0x0D`。
  2. **多头部 `Content-Length` 帧**：支持由 `traceparent:` 等合法 `RFC 7230 tchar` 扩展头与 `Content-Length: <字节数>` 组成的头部块，以 `\r\n\r\n` 或 `\n\n` 结束，响应自动按当前帧格式原样回传。
- **独立服务隔离不变量**：
  - `serve_stdio` 全程固定 `allow_subprocess=False`，零子进程启动，零动态原生求解库加载，且零调用方宿主路径读取；凡通过 `MCP` 传入的 `corpus_manifest`、`trusted_rules` 或命令行后端 `z3-cli` 与 `cvc5-cli` 均直接拒收。
  - `logos_solve_hybrid` 与 `logos_cross_check_smt` 仅在宿主 Python 进程启动服务循环前已显式预加载 `z3` 模块时调用进程内 `z3-python`。

### 1.2 线级报文、语法树与高精度数值限额表

| 常量名称 | 设定上限 | 防护对象 |
| :--- | :--- | :--- |
| `MAX_MCP_FRAME_BYTES` | `10,485,760` 即 `10 MiB` | 单帧请求报文上限与单次序列化响应上限 |
| `MAX_MCP_DRAIN_BYTES` | `67,108,864` 即 `64 MiB` | 超限 `Content-Length` 报文可恢复排空上限，超出后直接安全终止连接 |
| `MAX_HEADER_LINES` / `MAX_HEADER_LINE_BYTES` | `32` 行 / `4,096` 字节 | 单帧头部行数与单行头部字节数 |
| `MAX_BLANK_PREAMBLE_BYTES` / `MAX_RPC_ID_CHARS` | `64` 字节 / `128` 字符 | 帧前空白容忍字节数与回显请求 `id` 最大字符数 |
| `MAX_MCP_BATCH_ITEMS` | `64` | `2025-03-26` 批量数组最大请求条数；批量响应超出单帧上限时停止处理并返回单个 `-32603` 错误 |
| `MAX_AST_DEPTH` / `MAX_TOTAL_AST_NODES` | `32` 层 / `512` 节点 | 单次请求 JSON 语法树深度与总节点配额，提纯与双路比较 JSON 入口同时计入列表隐含连接节点 |
| `MAX_AST_IDENT_CHARS` | `256` 字符，保留见证 `288` | 谓词与类型名、常量与变量名，以及事件名、`Says` 说话人和 `Knows` 主体名称长度 |
| `MAX_MODEL_EVAL_STEPS` | `200,000` 步 | `eval_in_model` 递归真值求值回放预算，耗尽时抛出 `EvalBudgetExceededError`，由调用方省略未核验见证或保守降级 |
| `MAX_EXACT_DECIMAL_LIT_CHARS` | `512` 字符，精度与指数 `4,096` | 分项账本与附表核对中的 `Decimal` 字面量长度、有效位数及指数跨度 |
| `MAX_MCP_LINT_CLAUSES` / `MAX_MCP_TOTAL_LINT_REFS` | `256` 条 / `512` 边 | 单次 `logos_lint_clauses` 最大条款数与引用及受控术语扫描边数 |

---

## 2. 十四项确定性 `MCP` 工具清单

每项工具在进入内核前均强制校验 `additionalProperties: false` 参数信封：

| 工具名称 | 必填参数 | 可选参数 | 返回载荷核心字段 |
| :--- | :--- | :--- | :--- |
| `logos_doctor` | 无 | 无 | 内核版本、Python 与平台信息、`supported_mcp_protocols` 列表及纯内存求解器就绪状态 |
| `logos_check_entailment` | `premises`, `conclusion` | `domain_mode`, `epistemic_system`, `allow_infinite_model` | 五态 `verdict` 即 `ENTAILED`、相容前提推出结论否定的 `REFUTED`、结论与否定均不必然的 `NOT_ENTAILED`、`INCONSISTENT` 或 `UNDETERMINED`，附 `proof_certificate_verified` 及可空 `countermodel` |
| `logos_check_consistency` | `premises` | `domain_mode`, `epistemic_system`, `allow_infinite_model` | `CONSISTENT`、`INCONSISTENT` 或 `UNDETERMINED` 判定，附证明核验标志及可空 `model_witness` |
| `logos_check_purification` | `source_formulas`, `purified_formulas` | `list_semantics`，支持合取或析取读法 | `conservative`、`list_semantics`、`reason`、可空的 `countermodel`。析取读法下发生过度承诺时，`source_reading_index` 从 0 起标识出错读法，`satisfied_source_reading_indices` 列出回放为真的全部下标。无见证时列表为空，其余情形两字段为 `null` 和 `[]` |
| `logos_compare_formalizations` | `candidate_a`, `candidate_b` | `shared_background`, `domain_mode`, `epistemic_system`, `require_shared_vocabulary` | 等价或分歧 `verdict` 与双向蕴含状态，以及未共享谓词列表和双向分歧反例 `difference_scenarios` |
| `logos_lint_clauses` | `clauses` | `required_terms`, `schedules` | 阻断性 `definition_refs` 循环定义、重复条款编号与悬空引用，以及未定义受控专名与 `Decimal` 附表差错 |
| `logos_verify_proposal` | `proposal` | `mode` 即 `full` 或 `academic-l0`，`audit_profile` 固定 `legacy-v04`，`strict_governance` | 纯内存 `legacy-v04` 结构化提议核验回执；依赖文件语料清单的 `anchored-v1` 由命令行 `logos --verify-proposal*` 或 Python 接口执行 |
| `logos_export_formal` | `target_format`, `premises` | `conclusion` 在导出 `lean4` 时必填，`temporal_constraints` 仅限 `smtlib2`，另支持 `namespace` 与 `theorem_name` | 确定性编译生成的 `smtlib2`、`dimacs`、`tptp` 或 `lean4` 标准工件文本 |
| `logos_solve_hybrid` | `premises`, `conclusion` | `temporal_constraints`, `backend`, `timeout_ms` | 先跑 Logos `L0` 与时序不变量，对未决经典一阶查询升级调用预加载 `z3-python` 并标注 `resolved_by` |
| `logos_cross_check_smt` | `premises`, `conclusion` | `backend`, `timeout_ms` | 令 Logos `L0` 与预加载 `z3-python` 完全独立求解并比对一致性或未决细化状态 |
| `logos_audit_xbrl_json` | `report_doc`, `rule_manifest` | 无 | `xBRL-JSON 1.0` 与 `Calculations 1.1` 区间绑定、重复事实诊断、`is_consistent` 与 `binding_status`。状态为 `VERIFIED_BINDINGS`、`INCONSISTENT` 或 `NO_APPLICABLE_BINDINGS`，最后一种表示未核验任何绑定 |
| `logos_analyze_dmn_table` | `dmn_xml` | `decision_id`, `external_domains`, `require_total_coverage` | `DMN 1.6 / 1.5` 决策表原子划分结果与重叠冲突见证，附漏判缺口或默认兜底提示及遮蔽诊断 |
| `logos_lint_akoma_ntoso` | `akn_xml` | `required_terms`, `explicit_definition_refs` | `AKN 3.0 / 3.1 / CSD03` 方言标识与 `FRBR` 版本元数据，附外部引文列表与 `reglint` 结构报告 |
| `logos_audit_argumentation` | `format`, `payload` | 无 | `iccma_af` 返回 `p af <n>` 基础扩展列表；`aif_json` 返回有损或无损投影状态与断言归属清单 |

### 纯内存 `serve_stdio` 握手与工具调用最小示例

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

## 3. 外部形式化验证与求解桥接契约 `solver_bridge.py`

`logos_engine.solver_bridge` 将经典一阶与命题逻辑义务编译为四种国际通用验证格式；遇到模态、二元条件义务 `CondObl`、言据 `Says` 或多人知情 `Knows` 等非经典算子时立即抛出 `UnsupportedBridgeFragmentError`，拒绝拍平为经典一阶公式。

### 3.1 四类标准导出格式与无碰撞命名保证

| 目标格式 | 调用函数 | 支持的逻辑片段 | 健全性与标识符隔离保证 |
| :--- | :--- | :--- | :--- |
| **SMT-LIB v2.6** `.smt2` | `to_smtlib2` | 多类一阶逻辑 `QF_UF / UF / QF_UFLIA / UFLIA` 加 `< / ==` 整数事件时序约束 | 在 `set-logic` 前输出 `set-option`，为每个类型显式声明非空见证元素，按需附加 `:named` 标签且不硬编码 `get-unsat-core` |
| **DIMACS CNF** `.cnf` | `to_dimacs_cnf` | 无量词命题逻辑，含 `Atom`、`Not`、`And`、`Or` 与 `Implies` | 按精确 `Atom` 语法树节点执行线性规模等可满足 Tseitin 变换，返回双向变量映射表与文本 `SHA-256` |
| **TPTP TFF** `.p` | `to_tptp_tff` | 带类型多类一阶逻辑 `$tType`、`$o`、`!` 与 `?` | 双射分配 `s_*`、`inh_*`、`c_*`、`p_*` 与 `V_*` 纯 ASCII 标识符，可直接交由 `Vampire` 或 `E` 证明器检验 |
| **Lean 4** `.lean` | `to_lean4_challenge` | 带类型多类一阶逻辑 `Type`、`Nonempty`、`Prop`、`∀` 与 `∃` | 封装于 `namespace LogosExport.Ns_<名称>` 命名空间，采用两两不交的前缀族 `Ns_ / thm_ / Sort_ / instNonempty_ / c_ / P_ / h_ / x_` 并拦截保留字与 `*_by` 后缀 |

### 3.2 单查询 `SMT-LIB` 词法门禁与外部证据溯源分离

- **单查询词法校验器 `_is_valid_single_query_smt2`**：在送入 `z3-python` 的 `Solver.from_string` 或命令行求解器前，词法扫描器会拦截控制字符、注释或字符串内的裸回车 `\r`、`(|check-sat|)` 等带竖线引用或转义的顶层命令头，同时拒绝 `push`、`pop`、`reset`、`echo`、`get-value` 等多查询或交互指令，仅放行恰好包含一条裸 `(check-sat)` 且末尾至多紧跟一条裸 `(exit)` 的合法单查询脚本。
- **非空真蕴含校验与溯源隔离**：
  - `evaluate_entailment_with_smt` 先独立检验前提集合本身的可满足性，再检验 `前提 ∧ ¬结论`，防止前提自身矛盾时误报空真蕴含。
  - 外部求解回执统一记录 `resolved_by` 后端溯源标签，涵盖 `z3-python`、`z3-cli` 与 `cvc5-cli`，以及由 Logos 提供 `(Q, <)` 稠密线序前提相容见证时的 `hybrid:logos_witness+z3-python`，与原生 `logos-proof/v1` 闭合证明证书分栏存放。
