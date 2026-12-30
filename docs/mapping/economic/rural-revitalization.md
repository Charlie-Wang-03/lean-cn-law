---

## 乡村振兴促进法 · 政府报告与监督检查

[《中华人民共和国乡村振兴促进法》第九章第70、71条](https://wb.flk.npc.gov.cn/flfg/PDF/52371e4997b84dfb8cc8deb27a5c40a9.pdf#page=9)（2021-04-29 通过并公布，2021-06-01 施行）。本专题三段引文与固定镜像 `lexifina/china-law@8cfb75cf` 一致。模块 `CnLaw.Semantics.Economic.RuralRevitalization.Reporting`，定理前缀 `CnLaw.Semantics.RuralRevitalization`。

| 条款 | 核验场景及边界 | 公开定理 |
| --- | --- | --- |
| 第70条 | 已向本级人大报告即可。仅向本级人大常委会报告，县级以上满足，乡镇不满足，层级未知则待定。兼报不排除。 | `local_iff`、`unknown_tier_iff`、`check_local_status` |
| 第71条第1款 | 地方各级政府每年至少有一份向直接上一级政府的报告。查全且逐份排除才认定漏报，缺卷空表待定。 | `year_iff`、`unreported_iff` |
| 第71条第1款 | 2023 年向直接上级报告两次仍不能抵补 2024 年漏报。任一受查年度确认未报，整段不满足。 | `annual_iff`、`missed_year` |
| 第71条第2款 | 县级以上政府定期检查下一级政府。越级不符合本款对象要求，定期性未查明时仅凭层级相邻不足以确认。 | `inspection_iff`、`inspection_status` |

各项均限乡村振兴促进工作情况。本级报告不能替代年度上报。地方政府身份、适用年度（至少一年）、报告归属及相邻层级由外部核定。第71条第1款的年度要求不移用于第70条或第71条第2款。检查周期及施行首年的报告年度如何核定待法学复核。未推定违法、追责或立法缺陷。
