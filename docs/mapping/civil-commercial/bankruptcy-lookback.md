## 从破产受理日倒推，与从行为日正推是否一致？

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.AvoidanceExactPeriod`，命名空间 `CnLaw.Semantics.Bankruptcy`。沿用《中华人民共和国企业破产法》（2006 年通过，2007 年 6 月 1 日施行）第 31、32 条的 `art31Model` 和 `art32Model` 法源，不新增覆盖。

普通直接受理时，向 `art31Lookback.expected` 或 `art32Lookback.expected` 依次传入行为日和法院受理日。以受理日为锚减一年或六个月，无对应日取月末，不顺延。按 `withinAvoidanceWindow` 包含两端，受理日当天仅表示日期重合，不能据此判断行为在受理之前。转入破产、其他实体要件和日内先后不在本入口内。原模型及转入案件接口保持不变。

| 核对内容 | 证明 |
|---|---|
| 行为日非法、受理日非法或回溯超出公历范围返回未知 | `calendarWindow_none` |
| 有效日期与有序上下界下，日序差判定等价于闭区间判定 | `calendarWindow_bounds` |
| 第 31 条，2024-02-29 回溯至 2023-02-28 | `art31_leap_lookback_divergence` |
| 第 32 条，2023-08-31 回溯至 2023-02-28 | `art32_month_end_lookback_divergence` |

两例中 2 月 27 日在回溯窗外，28 日在窗内。从 28 日正推分别只到 2024-02-28 和 2023-08-28。原模型使用全工作日日历时均判窗外。差异来自计算方向，哪种口径适用仍需法学复核。
