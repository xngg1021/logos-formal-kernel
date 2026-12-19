# Logos v0.7.1 定稿说明：排毒不自宫——单向下三角解耦、无损冲突归因与窄片段证明证书

- **定稿日期**：`2026-11-28`
- **当前引擎版本**：`logos_engine/` `v0.7.1` 共 `13` 个标准库模块，通过 Python AST 门禁验证单向静态导入顺序
- **全量回归状态**：`25` 套测试文件共 `171` 项测试全部通过，覆盖 `v0.1` 至 `v0.7.1` 全部既有基准与代码审查回归用例

---

## 一、核心原则：排毒但不自宫，恢复“完整母舰 + 论文窄切片”双轨制

`v0.7.1` 区分完整工程内核与轻量核心切片两类运行目标：工程模式保留 `CondObl` 二元条件义务与 `Knows` 多人知情范围，同时保留分层可废止默认推理与 Dung 论辩攻防图，避免形式推演内核退化为单纯的文本检索壳。

各模块遵循单向前置导入顺序：消除反向耦合、数据库强绑定与已证矛盾遮蔽；日常核查使用 `--mode full` 启用全套模块，单测核心算子时使用 `--mode academic-l0` 仅加载 `L0` 演算模块。

---

## 二、已落地的核心改造

1. **拔除核心层的 SQLite 耦合与按声明配平修复**：新建零内部依赖的纯标准库基础模块 `invariants.py`，采用独立显式 `decimal.Context` 隔绝外部上下文干扰，按 `source_claim_id` 聚合真实净额并校验子集极小性，同时为三事件 `12` 位有向 `< / ==` 约束图共 `4,096` 种组合验证过的时序求解器补齐整数秩与严格闭合环证书。
2. **统一全仓唯一 AST 编解码器并新增窄片段独立证明验证器**：删除 `l3_ledger.py` 内重复维护的旧版公式序列化代码，统一委托给 `json_ast.py`；新增零求解器调用的 `proofcheck.py`，独立核验命题与常域一阶完整双分支闭合树 `logos-proof/v1`。
3. **无损分离已证联合矛盾与未决层级归因**：取消 `universal_pipeline.py` 桥自身未决时的提前退出，新增 `FORMAL_UNSAT_ATTRIBUTION_UNDETERMINED`、`attribution_status` 与 `attribution_blockers`，既保留表列闭合已证矛盾，又严守“仅当无桥基线已证相容才标 `CONFLICT_ONLY_WITH_BRIDGE`”的归因契约。
4. **静态条款扫描与双路比较器加固**：`reglint.py` 改为显式栈深度优先搜索，拆开阻断性定义展开环 `definition_refs` 与普通双向引用提示；`compare.py` 支持冻结外部词表签名 `ExternalSignatureSpec` 与直接 Python 对象闭式校验。
5. **修复合规查询下标错位并支持二元条件义务**：`comparison.kind="compliance"` 支持稳定 `focus_claim_id` 定位与 `CondObl` 违约触发判定。
6. **统一 SAT 出口模型校验与严格极小核默认契约**：`verify_countermodel_well_formed` 强制校验 `expected_domain_mode`、谓词元数与参数类型及全量通道；`extract_minimal_unsat_core` 默认启用 `strict_semantic_minimal=True`。

---

## 三、完整保留并升级的十三模块下三角母舰版图

经 `test_slice3_mit_axiomatic_lower_triangular_import_matrix_and_full_essence_inventory` 静态语法树门禁实测，以下 `13` 个模块按序排列后右上三角耦合项恒为零：

| 模块序号 | 模块文件 | 保留与新增的功能定位 | 仅允许导入的前置序号 |
| :--- | :--- | :--- | :--- |
| `0` | `invariants.py` | 独立 `Decimal` 上下文按声明配平见证，配 `< / ==` 时序极小冲突核与独立秩及环证书 | 无内部依赖 |
| `1` | `l0_calculus.py` | 一阶多类项表列求解与窄片段双分支闭合树生成，含 `Says`、`CondObl`、`Knows`、分层默认与 `(Q,<)` 无穷见证 | 无内部依赖 |
| `2` | `json_ast.py` | 严禁重复键与非有限数的闭式 AST 编解码，配签名一致性门禁与规范哈希 | `1` |
| `3` | `proofcheck.py` | 零求解器调用的命题与常域一阶闭合证明树检查器及 `< / ==` 时序证书核验入口 | `0, 1` |
| `4` | `l1_evaporator.py` | 动词配价追责编译器，区分零价天气与隐去人为施事者的公关甩锅追问 | `1` |
| `5` | `l4_typology.py` | 负词呼应与“差点没”双读、东亚光杆名词三读法，以及虚拟条件句、日企谢罪四构式与德系车稀缺营销四构式 | `1` |
| `6` | `l2_fallacy.py` | 循环论证检测与跨步概念作用域偷换拦截，配道德绑架隐含桥反推 | `1` |
| `7` | `l3_ledger.py` | 无状态多轮发言撤回权限核查与说话人自打脸极小核，含 `512` 穷举验证的 Dung 论辩不动点 | `0, 1, 2` |
| `8` | `reglint.py` | 显式栈制度与合同静态扫描器，区分定义死锁与普通互指，抓条款重号与悬空引用，同时拦截未定义受控词与附表错账 | `0` |
| `9` | `compare.py` | 支持外部冻结签名 `ExternalSignatureSpec` 的双路形式化对称差比较器，输出经严格回放验真的分歧反例 | `1, 2` |
| `10` | `universal_pipeline.py` | 支持 `anchored-v1` 原文跨度锚定，无损拆开已证形式矛盾与归因阻塞项并接入 `proofcheck` 独立验真 | `0, 1, 2, 3` |
| `11` | `cli.py` | 统一 `UTF-8` 跨平台命令行入口，支持 `--mode full`、`--mode academic-l0`、`--lint-clauses` 与 `--compare-proposals` | `0–10` |
| `12` | `__init__.py` | 顶层稳定符号导出，对非 `L0` 扩展采用按需惰性加载，确保 `academic-l0` 仅加载 `l0_calculus` 与 `cli` | `0, 1, 3, 7, 8, 9` |
