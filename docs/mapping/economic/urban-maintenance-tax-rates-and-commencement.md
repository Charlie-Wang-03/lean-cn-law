---

## 城市维护建设税法 · 计税依据、进口不征收、三档税率与施行废止（第 2 至 5、11 条）

[《中华人民共和国城市维护建设税法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193055/content.html)（`cn_05_057`，2020-08-11 通过，2021-09-01 施行）。模块 [`CnLaw.Semantics.Economic.Taxation.UrbanMaintenanceTaxRates`](../../../CnLaw/Semantics/Economic/Taxation/UrbanMaintenanceTaxRates.lean)，命名空间 `CnLaw.Semantics.UrbanMaintenanceTaxRates`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第 2 条第 1、2 款 | `domesticTaxBaseFen` · `art2_tax_base_conservation`、`art2_excess_refund_zeroes_base`、`art2_missing_main_tax_returns_none` | 计税依据为依法实际缴纳的增值税与消费税税额之和扣除期末留抵退税退还的增值税税额；退税额不超过两税合计额时守恒，达到或超过时归零；主税实缴额缺失时返回未定（`none`）而不静默归零。 |
| 第 3 条 | `isSubjectToUmct` · `art3_import_and_crossborder_exempt` | 进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，城市维护建设税应纳税额恒为 0，不受所在地税率档次影响。 |
| 第 4 条第 1 款 | `statutoryRatePct` · `art4_three_rate_tiers`、`art4_rate_tier_monotonicity`、`art4_art5_tier_ratio_cross_multiply` | 纳税人所在地在市区适用 7%、县城或镇适用 5%、其他地区适用 1%，三档严格递增且整元计税依据满足精确交叉相乘比例。 |
| 第 5 条 | `computeTaxFen` · `art5_division_remainder_conservation`、`art5_exact_cross_multiply_whole_yuan`、`art5_tax_payable_monotonic_in_tier`、`art5_tax_payable_monotonic_in_base` | 应纳税额按计税依据乘以适用税率（分母 100）计算，对任意自然数分值满足商余守恒，对整元计税依据无余数且随档次与计税依据单调不减。 |
| 第 11 条 | `art11CommencementAndRepeal` · `art11_commencement_and_repeal_iff` | 校验公历日期合法性并互斥划分 1985 年 2 月 8 日至 2021 年 8 月 31 日的原暂行条例窗口与 2021 年 9 月 1 日起的本法施行及暂行条例同时废止窗口，非法公历日期如 2021 年 2 月 29 日一律拒绝。 |

**逐条原文机器核验注记**　第 2 条第 1 款、第 3 条、第 5 条与第 11 条两句均已完成逐条原文—规则机器核验（NormVerify）投影；第 2 条第 2 款因上游抽取将“应当按照规定扣除”误改写为“按照计税依据扣除”，第 4 条第 1 款因上游抽取合并换行、截断分项并简写税率，二者均保留完整逐字词义映射而不声明投影（相应保持诚实部分核验）。外置附征费率测算接口（`externalSurchargePct`）与控制台演示输出属辅助工具，不计入城建税法正文模型。
