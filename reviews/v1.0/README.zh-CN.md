# Logos `v1.0.0` 时序治理与可携带回执确定性回放向量

[English](README.md) · [简体中文](README.zh-CN.md) · [实测案例与基准深度报告](../../docs/case-studies.zh-CN.md) · [返回中文首页](../../README.zh-CN.md)

本目录收录 [`vectors.json`](vectors.json) 中的 `262` 道归一化时序治理测试向量与 `330` 道可携带回执参数化题库模板，并附带纯标准库确定性回放脚本 [`replay.py`](replay.py)。

## 运行确定性回放

```bash
python -IBS reviews/v1.0/replay.py
```

`replay.py` 在隔离进程与多组哈希种子下检验两项不变量：

1. **时序窗口与焦点选择器回放，共 `262` 道形式向量**：
   - `52` 道焦点选择器与桥接规则有效期探针，分别覆盖 `anchored-v1` 下的 `PL-A01..A26` 与 `legacy-v04` 下的 `PL-L01..L26`；
   - `192` 道双日期布尔真值穷举轨迹 `PL-M000..M191`；
   - `18` 道时间区间并列与交叠拓扑 `V0..V2`；
   - 锁定输入摘要 `b9d0880a...` 与判定摘要 `420181b5...`，全量 `mismatches = 0`。
2. **跨哈希种子可携带回执字节稳定性，共 `330` 题乘 `4` 组 `PYTHONHASHSEED` 子进程**：
   - 由 `60` 起公开档案事件提炼的 `31` 类逻辑骨架展开为 `330` 道形式查询，锁定题库摘要 `c7a52035...`；
   - 签发规范 `logos-receipt/pilot-1` 回执包并锁定摘要 `fbbcc9b4...`，在 `PYTHONHASHSEED` 取 `0`、`17`、`43` 与 `99991` 四个独立子进程中完成零求解复核，稳定输出 `141 ENTAILED`、`127 NOT_ENTAILED` 与 `62 REFUTED`。
