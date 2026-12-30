## 领馆物品免税后，能否直接使用无线电设备或携枪弹通关？

模块 `CnLaw.Semantics.Constitutional.ConsularPrivileges.BorderClearance`，命名空间 `CnLaw.Semantics.Constitutional.ConsularPrivileges.BorderClearance`。见[模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/BorderClearance.lean)和[覆盖登记](../../../data/semantic_coverage/cn_02_019.json)。

[《中华人民共和国领事特权与豁免条例》外交部原文](https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495614.shtml)（`cn_02_019`）于1990年10月30日通过并由主席令第三十五号公布，依第29条当日施行。[截至2026年8月28日的现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列1990年通过版本。第9、19、20条与[固定版](../../../corpus/national/cn_02_019/source.json)一致。

设领馆为公务运进无线电收发信机，第19条第1款的政府规定要件已经核实，所问费用是关税。即使第9条的运进手续也办妥，若中国政府未同意设置和使用，两阶段手续仍未齐备。若只知运进手续办妥，设置使用的同意情况待核。

| 条款 | 要核实的条件和结论 | 定理 |
| --- | --- | --- |
| 第9条两句 | 单查运进只看按规定办理。还要设置使用时另查政府同意。 | `radio_entry_complete`、`radio_entry_alone`、`radio_both_iff`、`radio_tax_without_consent` |
| 第19条第1款 | 领馆公务用品、官员自用物品无半年限制。行政技术人员的自用物品含安家物品，按到任时点之后、半年届满时点以内读取。届满时点须另核，不折算固定天数。缺失、倒置或首尾重合的期间待核。关税和其他捐税按规定免纳，保管、运输和类似服务费除外。 | `tax_basis_complete`、`staff_window_iff`、`staff_cutoffs`、`invalid_window_pending`、`charge_exclusion` |
| 第19条第2款 | 只查自用物品，实际量等于直接需要量未超量，多一单位即超过。若行政技术人员在期外运进4件、需要3件，连同期间转引时第二款的超量命题不成立，只转引物品类别时成立。期间待核时前者待核。两种读法均不推定全批征税。 | `quantity_readings_complete`、`personal_excess_iff`、`officer_quantity_boundary`、`staff_readings_diverge_iff`、`staff_period_pending` |
| 第19条第3款两句 | 官员私人行李原则免查。中国有关机关对第一款自用范围外物品、禁入、禁出或管制物品有任一重大理由，才进入例外。当场查验还须官员或获授权者在场。条件满足时可查，保留是否查验的选择。 | `inspection_iff`、`no_grounds`、`no_attendee` |
| 第20条 | 领馆或领馆成员携带自用枪支或子弹入境、出境均需中国政府批准并按规定办理。即使官员行李免查，单有批准仍不足。 | `arms_compliance_iff`、`approval_without_formalities` |

模型只回答各条所问条件。未查明的分类用空值。未定事实能改变结论时保留待核。例如，重大理由待核，但已确认本人和授权人均未到场，则是否免查仍待核，当场查验条件已确定不满足。私人行李、无线电设备或枪弹的适用范围未明或已排除时，相应检查不作评价。单独运进检查在范围已确认时返回运进手续的三态事实；范围待核或否定时，无论手续事实为何均返回待核，不等于认定手续不合规。重大理由由外部认定，不能仅由物品名称或批准情况推出。第21、22、26、27条涉及的家属、身份限制、对等和条约另核。模型不判断税额、处罚、救济或最终放行。

两种转引口径是为比较而保留的待核假设；目前未发现足以证明任何一种已获权威采纳的解释依据，不能据此选择口径。

在仓库根目录运行 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_02_019 --articles 9,19,20`，核对第9条两句、第19条三款四条记录和第20条一条记录。运行 `lake env lean CnLaw/Semantics/Constitutional/ConsularPrivileges/BorderClearance.lean` 复现证明与正反例。第9条和第19条第3款按逐句原文区分同款记录。抽取事项有简写，须回查第19条第1款的政府规定、第2款的前款转引和第20条办理所依规定的制定主体。
