# 实测案例与可复核收据深度报告 `v1.0.0`

[English](case-studies.md) · [简体中文](case-studies.zh-CN.md) · [可携带回执与架构手册](portable-receipts-and-architecture.zh-CN.md) · [MCP 与求解桥接手册](mcp-and-solver-bridges.zh-CN.md) · [离线交互门户](index.html) · [返回中文首页](../README.zh-CN.md)

`logos-formal-kernel` 版本 `1.0.0` 已在官方统计修订与证券财报重述上完成核验，并覆盖央行利率决议与最高法院判词，同时通过多语种平行公约、车企限量承诺及四类上游行业标准的系统实测。原始长篇语料文本与内部评测脚本均不纳入本净室公开仓及 `wheel` / `sdist` 发行包；本报告汇总公开权威出处、逐字短引文、形式化编码方式与可复现验证收据。

---

## 1. 六十起国际公开档案二审实测与 `262` 道时序向量回放

围绕 `2026-12-17` UTC 完成原文二审的 `60` 起公开档案事件及 `80` 条带时间戳的官方来源记录，覆盖劳动统计与航天安全、中央银行与证券披露及司法裁判，Logos 将**原始公文在发布时点确证的基础命题**同大模型常混为一谈的**全称外推与跨期预测**严格拆开。第三方网页全文快照保留在仓库与发行包之外；下方公开案例卡仅引用官方规范网址与不超二十词的逐字事实短引。在 `v1.0.0` 中，[`reviews/v1.0/replay.py`](../reviews/v1.0/replay.py) 确定性回放 `262` 道零偏差时序治理向量及 `330` 道可携带回执查询，后者由 `60` 起事件提炼的 `31` 类逻辑模板在 `4` 组 `PYTHONHASHSEED` 子进程中展开复核；`tests/test_v100_primary_case_receipts.py` 则对下方全部 `8` 起代表案例执行当前候选内核与零求解可携带回执实测。

### 代表性官方档案案例卡

| 案例编号 | 领域与官方出处 | 逐字短引文与发布日期 | 原件确证的基础命题 vs. 未被蕴含的强推论 | Logos `v1.0.0` 判定与核验机制 |
| :--- | :--- | :--- | :--- | :--- |
| **`A01`** | **美国非农就业三轮修订**<br>[BLS 初报 09-06](https://www.bls.gov/news.release/archives/empsit_09062024.htm) · [一修 10-04](https://www.bls.gov/news.release/archives/empsit_10042024.htm) · [二修 11-01](https://www.bls.gov/news.release/archives/empsit_11012024.htm) | `"Total nonfarm payroll employment increased by 142,000 in August"` → `"the change for August was revised up by 17,000, from +142,000 to +159,000"` → `"revised down by 81,000, from +159,000 to +78,000"` | **基础命题**：BLS 于三期档案先后公布 `+14.2` 万、`+15.9` 万与 `+7.8` 万。<br>**强推论**：初报 `+14.2` 万恰等于不可直接观测的真实就业增量。 | 带发布时点的三版报告联合相容 `CONSISTENT`；将任一版本直接等同于真实增量的推论判为 `NOT_ENTAILED`，附正反双模型可携带回执。 |
| **`D01`** | **SEC 年报净亏损重述**<br>[Form 10-K 2026-03-26](https://www.sec.gov/Archives/edgar/data/1505497/000149315226012925/form10-k.htm) · [Form 10-K/A 2026-12-15](https://www.sec.gov/Archives/edgar/data/1505497/000121390026130193/ea0315520-10ka1_biorestor.htm) | 原年报 `"net loss of $14,241,975"`；修订年报 `"increased the Company’s net loss for 2025 by $308,657, from $14,241,975 to $14,550,632"` | **基础命题**：2025 财年合并净亏损上调 `308,657` 美元且原年报不再作为依赖依据。<br>**强推论**：截至 `2026-03-31` 的一季报已确认必须重述。 | `Decimal` 精确复算差额吻合，原年报失效结论判为 `ENTAILED`；尚在评估中的一季报重述结论判为 `NOT_ENTAILED`。 |
| **`D02 / D03`** | **央行利率决议与零售传导**<br>[英格兰银行 2026-12-17](https://www.bankofengland.co.uk/-/media/boe/files/monetary-policy-summary-and-minutes/2026/monetary-policy-summary-and-minutes-december-2026.pdf#page=3) · [欧洲央行 2026-12-17](https://www.ecb.europa.eu/press/press_conference/monetary-policy-statement/shared/pdf/ecb.ds261217~7bd3260d91.en.pdf#page=1) | 英央行 `"voted by a majority of 5-4 to maintain Bank Rate at 4%"`；欧央行 `"three key ECB interest rates by 25 basis points … effect from 23 December 2026"` | **基础命题**：英央行以 `5:4` 维持 `4%` 政策利率；欧央行将三项关键利率上调 `25` 基点并于 12 月 23 日生效。<br>**强推论**：英央行次年 2 月必加息；欧元区每家商业银行在生效日对全部零售存款同步加息 `25` 基点。 | 当期议息决议未锁定下期投票结果，政策工具利率调整亦未规定商业银行全称存款定价 `∀b:EuroBank`，两项外推均判为 `NOT_ENTAILED`。 |
| **`D06`** | **企业双口径现金流并存**<br>[Oracle 2027 财年二季报 2026-12-14](https://investor.oracle.com/investor-news/news-details/2026/Oracle-announces-Strong-Q2-Results-beating-revenue-guidance-by-nearly-1-billion/default.aspx) | `"operating cash flow of $6.4 billion … Free cash flow … was negative $24.4 billion"` | **基础命题**：同季经营现金流 `+$6.4B` 与自由现金流 `-$24.4B` 按各自会计定义同时成立。<br>**强推论**：下半财年实际自由现金流必定达到或高于 `-$5.0B` 预测值。 | 不同会计科目谓词同季并存判为 `CONSISTENT`；前瞻指引在未取得下半财年实绩前判为 `NOT_ENTAILED`。 |
| **`E02`** | **欧盟入盟谈判累计暂结章节**<br>[欧盟理事会 12-15](https://www.consilium.europa.eu/en/press/press-releases/2026/12/15/enlargement-eu-and-montenegro-provisionally-close-accession-negotiations-on-financial-services-and-transport-policy/) · [11-19 通报](https://www.consilium.europa.eu/en/press/press-releases/2026/11/19/enlargement-eu-and-montenegro-close-accession-negotiations-on-taxation-and-regional-policy/) | 11 月 `"a total of twenty-five of these chapters have now been provisionally closed"` → 12 月 `"a total of twenty-seven of these chapters have now been provisionally closed"` | **基础命题**：累计暂结章节数由 11 月的 `25` 章增至 12 月的 `27` 章。<br>**强推论**：年底 `2026-12-31` 前必将暂结全部 `33` 章。 | 强行抹平两个观测日期会触发 `REJECTED_TEMPORAL_FLATTENING`；年底全部暂结的目标预期判为 `NOT_ENTAILED`。 |
| **`E03`** | **最高法院撤销原判与发回重估**<br>[英国最高法院 `UKSC 2025/0144`](https://www.supremecourt.uk/cases/judgments/uksc-2025-0144) · [上诉法院 `EWCA Civ 552`](https://caselaw.nationalarchives.gov.uk/ewca/civ/2025/552) | 上诉法院 `"a FRAND rate of $0.15 DPU"`；最高法院 `"We would therefore allow the appeal and set aside the Court of Appeal’s determination."` | **基础命题**：最高法院撤销每部 `0.15` 美元的原费率裁定并发回高等法院重估。<br>**强推论**：高等法院重估后的费率必定低于每部 `0.15` 美元。 | 原裁定不再具约束力判为 `ENTAILED` 并签发 `logos-proof/v1`；发回重估的具体数值走向判为 `NOT_ENTAILED`。 |
| **`E04`** | **世卫组织分组均值生态谬误拦截**<br>[WHO 全球卫生筹资报告 2026-12-11](https://www.who.int/news/item/11-12-2026-high-income-countries-spend-over-300-times-more-on-health-per-person-than-low-income-countries-new-who-report) | `"The difference in public spending on health per capita now exceeds 300 to 1"`，两组均值约 `2,814` 与 `9` 美元，比值 `312.67` 倍 | **基础命题**：高低收入组人均公共卫生支出的组均值之比超过 `300:1`。<br>**强推论**：任一高收入国家的人均公共卫生支出均超过任一低收入国家的 `300` 倍 `∀h ∀l`。 | `check_conservative_purification` 现场拦截将分组均值比拔高为逐国两两全称比较的改写，输出有限反例模型。 |

### 官方档案案例最小复现代码

```python
import logos_engine as lg
from logos_engine import json_ast, portable_receipts as receipts

# E04 世卫组织卫生筹资案例：高低收入组均值比 (> 300:1) vs. 逐国两两全称量化 ∀h ∀l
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

## 2. 跨语种否定呼应、车企稀缺承诺与发言主体归属隔离

制度与公关文本中的大量逻辑误判源于表层句法：罗曼语、斯拉夫语与突厥语的否定呼应，日语企业谢罪会中的双重否定缓和，以及德国车企按车系代际限定的告别版措辞。`l4_typology.py`、`l1_evaporator.py` 与 `universal_pipeline.py` 对上述构式作了专门形式化建模：

| 实测专题 | 语种与文本范围 | 形式化目标与拦截的常见误判 | 实测记录与回执文件 |
| :--- | :--- | :--- | :--- |
| **联合国《世界人权宣言》七语种官方平行条款** | `zh / en / es / ru / de / tr / ja` 七语种，`45` 组平行对加 `2` 组分歧负对照 | 防止朴素否定词计数将西语 `nadie`、俄语 `никто не` 与土耳其语 `hiç kimse ... -madı` 误判成负负得正 | **`47 / 47`** 全数通过，消除 `12` 例朴素否定奇偶误报，见 [`multilingual_parallel_7lang_receipt.json`](../outputs/multilingual_parallel_7lang_receipt.json) |
| **德国车企 V8/V12 `"Final Edition"` 稀缺停产承诺** | `de / en` 官方新闻稿，区分 `TRIM_OR_SERIES_SCOPED_FAREWELL` 与 `UNCONDITIONAL_ENGINE_TERMINATION` | 拆开特定底盘代际收官纪念版与全品牌永久停用某排量发动机的无条件承诺，在预冻结留出集上执行盲测 | 预冻结盲测集 **`6 / 6`** 准确命中，零事后调参，见 [`de_scarcity_blind_heldout_6_scorecard.json`](../outputs/de_scarcity_blind_heldout_6_scorecard.json) |
| **日本车企与药企谢罪会声明对比监管部门实查** | `ja` 发布会安全合规表态对比日本国土交通省通报的新增违规事实 | 区分 `EPISTEMIC_LITOTES_POSSIBLE` 可能性缓和表述与同监管实查结果正面冲突的全称合格断言 | 逐字通过 `EXACT_SPAN_VERIFIED` 锚点校验，保持企业 `Says` 声称与监管事实分栏 |
| **高管发布会品牌背书与事后法务主体切割** | 产品发布会集团背书承诺对比事故后壳公司免责条款 | 隔离 `Says(高管发布会, 集团兜底)` 与 `Says(法务条款, 仅独立主体担责)`，并由配价编译器标记隐去施事者的被动卸责句 `L1_OMITTED_AGENT_INQUIRY` | 保持各发言人 `Says` 可达通道独立，显式定位缺失的跨主体责任桥接公理 |
| **企业公开准则纵向删改与环保倡议道义逻辑** | `2004–2026` 招股书公开信与 AI 准则版本对比，以及公开减排倡议 `O(¬专机)` 对比实际飞行记录 | 区分字面事实矛盾 `P ∧ ¬P` 与道义违规 `O(φ) ∧ ¬φ`；后者在标准道义逻辑 `KD` 中可满足，唯有在同一有效期窗口接入合规桥接规则才触发违规判定 | 零字面矛盾误报，仅在有效期交叠时签发 `COMPLIANCE_VIOLATION` |

---

## 3. 四大上游工业标准协议窄核验

`logos_engine/upstream_core.py`、`upstream_xbrl.py` 与 `upstream_dmn.py` 仅凭 Python 标准库直接核验四类结构化行业与论辩标准载荷：

1. **`xBRL-JSON 1.0` 与 `Calculations 1.1` 财报区间核验 `logos_audit_xbrl_json`**：展开 `QName` 命名空间，核查同维度坐标重复事实的一致性，并在最近舍入或朝零截断规则下检验母子科目精确 `Decimal` 区间是否相交，明确区分 `VERIFIED_BINDINGS`、`INCONSISTENT` 与零适用规则的 `NO_APPLICABLE_BINDINGS`。
2. **`OMG DMN 1.6 / 1.5` 决策表完备划分静检 `logos_analyze_dmn_table`**：在禁用 `DTD / ENTITY` 的前提下解析 XML，对各输入列执行一维原子区间划分与整数格点收缩，上限为 `65,536` 个笛卡儿积单元，精确定位规则重叠与输出冲突，以及漏判缺口与优先级遮蔽。
3. **`OASIS Akoma Ntoso` 立法 XML 结构静检 `logos_lint_akoma_ntoso`**：支持 `AKN 3.0 / 3.1 / CSD03` 三版命名空间，抽取 `FRBR` 版本标识与条款锚点，拆开阻断性 `definition_refs` 循环定义与普通互引并核对附表金额。
4. **`ICCMA .af` 与 `AIFdb / OVA3` 论辩图核验 `logos_audit_argumentation`**：以最小不动点迭代求解 `p af <n>` 基础扩展；处理 `AIF` 论辩图时拦截同一发话节点绑定多名说话人的冲突 `AIF_CONFLICTING_LOCUTION_SPEAKER`，并拒绝对 `CA -> RA` 或 `PA` 偏好节点作有损拍平。

---

## 4. 形式演算穷举、四臂端到端消融与多轮状态记账总表

| 评测层级 | 基准测试集 | 样本范围与分母 | 实测结果与复核入口 |
| :--- | :--- | :--- | :--- |
| **第一层：形式演算与真值表穷举** | `32` 题形式哲学与非经典逻辑分类基准 | `32` 道经典模态、Chisholm 条件义务、`S5` 知情、Reiter 默认规则、彩票悖论与 `(Q, <)` 芝诺稠密序问题 | **`31 / 32`** 解出，明确保留 `1` 项语义适用范围说明 · [`philosophy_32_taxonomy_v060.json`](../outputs/philosophy_32_taxonomy_v060.json) |
| **第一层：形式演算与真值表穷举** | 时序图、Dung 攻防图与可携带回执真值掩码全量穷举 | 全部 `4,096` 种三事件 `< / ==` 图、全部 `512` 种三节点攻防图及全部 `560` 组双变量命题蕴含对 | `4,096 + 512 + 560` 全量真值对拍 **`100%`** 吻合，`portable_receipts.verify` 全程零求解器调用 · [`scripts/verify_receipt_oracle.py`](../scripts/verify_receipt_oracle.py) |
| **第二层：时序治理确定性回放** | 焦点选择器与跨日期有效期回放 | `262` 道时序治理向量，含 `52` 道焦点桥接、`192` 道双日真值表与 `18` 道区间拓扑，加 `330 × 4` 哈希种子回执 | **`262 / 262`** 零偏差且结果摘要为 `420181b5...`；**`330 × 4`** 种子回执逐字节一致且摘要为 `fbbcc9b4...` · [`reviews/v1.0/`](../reviews/v1.0/README.zh-CN.md) |
| **第三层：端到端四臂模型消融** | `24` 题五分类盲测 `blind_e2e_ablation_24_v040` | 直接模型判定与未门禁模型语法树，对比模型语法树加 Logos 门禁及人工金标语法树加 Logos | 人工金标加 Logos 达 **`24 / 24`**；未门禁模型语法树 `10 / 24` 且含 `2` 例误报；接入 Logos 后升至 **`14 / 24`** 且误报降至 `0`，如实定位自然语言到语法树转写为前端瓶颈 · [`blind_e2e_ablation_24_scorecard.json`](../outputs/blind_e2e_ablation_24_scorecard.json) |
| **第三层：多轮世界状态记账** | 长程世界状态、日历与守恒账本基准 | `16` 对数学不变量探针加 `24` 轮长对话流及 `1` 轮验证器报错引导重写 | 配对集 **`16 / 16`** 命中并抓出闰日星期冲突 `WM_04`；`24` 轮长流经 `1` 轮反馈后由 `6 / 8` 升至 **`8 / 8`**，`5 / 5` 处重写复验通过 · [`world_bookkeeping_loss_scorecard_v060.json`](../outputs/world_bookkeeping_loss_scorecard_v060.json) |
