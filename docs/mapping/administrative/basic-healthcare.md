---

## 基本医疗卫生与健康促进法 · 医疗卫生机构经营禁令与罚款

[《中华人民共和国基本医疗卫生与健康促进法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_284ca04787a946ecbb4161718dfd04f2.html)（2019-12-28 通过，2020-06-01 施行）。市场监管总局正文与 `lexifina/china-law@8cfb75cf` 第39条第4款、第40条第3款、第99条第2款和第100条文字及标点一致。模块 `CnLaw.Semantics.Administrative.BasicHealthcare.InstitutionFines`，定理前缀 `CnLaw.Semantics.BasicHealthcare`。

| 条款 | 核验场景 | 定理 |
| --- | --- | --- |
| 第39条第4款 | 医疗卫生机构对外出租、承包医疗科室任一即可。收益分配另要求非营利性机构、同笔给付的收款人为出资人或举办者、直接或变相分配收益。 | `department_iff`、`distribution_iff` |
| 第40条第3款 | 政府举办的医疗卫生机构与其他组织投资设立医疗卫生机构时，看新机构是否具有独立法人资格。另行判断与社会资本合作举办营利性医疗卫生机构。 | `cooperation_iff`、`cooperation_ban_status` |
| 第100条第（一）至（三）项 | 任一项成立即触发，全部否定才排除。仅改变第40条后项事实不改变入口。例如新机构有独立法人资格且无科室交易或收益分配时，合作营利仍可触及禁令，却不满足这三项。 | `trigger_iff`、`excluded_iff`、`cooperation_invariant` |
| 第100条罚款 | 触发未确定成立或违法所得未核定时不报金额。基数取实际所得与一万元的较大值，闭区间为二至十倍。下限为正，两端均不随所得增加而降低。 | `withheld_iff`、`floor_band`、`proportional_band`、`ordered_bands` |

**金额回归（分）**　已核定所得为 0、1、999999、1000000 时均为 [2000000, 10000000]，1000001 时为 [2000002, 10000010]。一万元只用于罚款基数。按同一医疗卫生机构、同一事项核验，未建模责令改正、没收、人员处分、数行为并罚及一般减免。

**补登记**　[PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `CnLaw.Findings.NationalAudit.Administrative.healthLaw_art99_forger_without_license_cannot_revoke` 仅登记第99条第2款。旧模型中严重伪造触发吊销，但无证时没有可执行的吊销对象。全国审计第81项（`1d59a067e0c5`）仍待复核。

**待法学复核**　[《医疗机构管理条例》2022年修订第45条](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202308/t20230810_3219669.html)对出卖、转让、出借执业许可证转致本法，未直接回答无证伪造情形。请核对该情形的执行处理，以及仅触及第40条后项时另有何种责任依据。不能从本模型推出免责或立法缺陷。
