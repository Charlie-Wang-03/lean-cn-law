---

## 渔业法 · 捕捞禁令、幼鱼比例与分档处罚

[《中华人民共和国渔业法》](https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml)（2025-12-27 修订，2026-05-01 施行）。全国目录 `cn_07_004` 按施行日定位。本次引文及补登记所据第76条第1款与 `lexifina/china-law@8cfb75cf` 正文、标点一致。新模块 `CnLaw.Semantics.Ecology.Fisheries.Catch`，定理前缀 `CnLaw.Semantics.Fisheries`。

| 条款 | 同一次捕捞的判断 | 定理 |
| --- | --- | --- |
| 第44条第2款第一句捕捞部分 | 违反禁渔区或禁渔期规定任一成立即可。须核对当时当地的作业限制，不能只看位置或日期。 | `closure_iff` |
| 第45条第2、3款 | 使用禁用渔具独立触发。网目低于适用下限才触发尺寸禁令。目录和标准从外部核定。未用网排除网目过小，缺少比较资料则待核。 | `gear_iff`、`mesh_boundary`、`undersized_status` |
| 第45条第4款 | 幼鱼占比严格超过上限才触发。比例按正分母交叉相乘，等值不超限，缺测或标准未明保留未定。 | `juvenile_iff`、`juvenile_equal` |
| 第78条第1款第1至3项 | 任一项成立即没收渔获物、违法所得和渔具并处罚款。严重时另吊销捕捞许可证，可以没收船舶。 | `confiscation_iff`、`outside_iff`、`aggravated_iff` |
| 第78条第1款罚额 | 普通档为正额至20万元，严重档为20万至200万元，含端点。严重性未定时，仅20万元在两档均合格。 | `fine_iff`、`unresolved_band` |
| 第84条 | 逐项转致行政处罚法上的从轻、减轻、不予处罚情形。以外部核定为准。 | `referral_iff`、`noPenalty_pending` |

明列映射覆盖第78条第1款三项事由、共同没收的三类客体及第84条三种转致情形。网目测量状态属于外部输入。分母、罚额和捕捞组合回归均保留为匿名算例。

合成算例中，网目39、40刻度对照下限40，幼鱼20/100、21/100对照上限1/5。罚款以分计，0表示未罚，1分仅为计算粒度。20万元上下各1分分别排除严重档、普通档。未判定具体裁量、最终处罚、数行为合并或第78条其他款的航行、停泊、垂钓等行为。

**待法学复核**　[全国审计第46项](../../../reports/national_300_semantic_audit/07_ecological_environment.md#L573)（`10ebf933f47e`）涉及幼鱼比例的制定依据。第45条第3款未列明幼鱼比例。[福建省权责清单](https://bb.fujian.gov.cn/xxgk/wjgk/202108/W020210825571046661231.pdf#page=5)引述当地实施办法第35条第2款，提供按同品种重量核算的地方线索。固定幼鱼15千克、假设上限1/4，分母100千克时未超，50千克时超。须另核适用水域、物种、计量口径和配套规定的时效，不将地方标准推广至全国，不据此认定立法缺陷。

| 条款 | 原有证明范围 | 定理 |
| --- | --- | --- |
| [第76条(1)](https://github.com/lean-cn-law/lean-cn-law/pull/1771) | 未经批准捕捞指定对象或在保护区内捕捞，普通档1万至20万元、严重档20万至200万元。 | `CnLaw.Semantics.FixedFine.Fishery.admissible_iff`、`CnLaw.Semantics.FixedFine.Fishery.edges1`、`CnLaw.Semantics.FixedFine.Fishery.edges2`、`CnLaw.Semantics.FixedFine.Fishery.common_positive_iff` |
