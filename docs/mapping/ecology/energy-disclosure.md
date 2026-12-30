---

## 能源法 · 信息义务与拒不改正罚款

[《中华人民共和国能源法》](https://www.nea.gov.cn/2024-11/09/c_1310787187.htm)（国家能源局转载中国人大网，2024-11-08 通过，第80条规定自 2025-01-01 起施行）。`cn_07_024`，模块 `CnLaw.Semantics.Ecology.Energy.Disclosure`，定理前缀 `CnLaw.Semantics.Energy`。对照 `lexifina/china-law@8cfb75cf` 第36、43、45、65、71、72、73、80条，逐段正文及标点一致。

| 条款 | 单项核对 | 定理 |
| --- | --- | --- |
| 第36条第1、2款 → 第72条第（一）项 | 供能企业即使已完整公示，未提供公共查询仍触发处理。公示完整性由外部核定，保留“等”。已完整公示但公共查询服务不明时，违反待核。 | `supply_iff`、`supply_status` |
| 第43条第2款 → 第72条第（二）项 | 管网运营企业须按规定公开接入和输送能力、运行情况两组信息。漏一组即可，不要求发生经济损失。 | `network_iff` |
| 第45条第2款末句 → 第72条第（三）项 | 对本次负有数据提供义务的能源企业，已提供但不及时、不真实或不准确也未满足要求。是否负有义务及期限另核。 | `costs_iff` |
| 第65条第2款 → 第72条第（四）项 | 已向能源主管部门报送，未向其他有关部门报送。后者应报、不应报、未确定时，该项违反分别成立、否定、待定。 | `reporting_iff` |
| 第72条 | 任一项成立即由县级以上人民政府能源主管部门或者其他有关部门按职责分工责令改正，给予警告或者通报批评。 | `initial_iff` |
| 第72条 | 对应事项拒不改正才进入10万至20万元罚款。按分计，9,999,999 与 20,000,001 在区间外，10,000,000 与 20,000,000 在内。违反成立但拒不改正待定时，区间内仍待定。 | `fine_iff`、`refusal_pending` |

第65条的“和”列出两类对象，第72条的“或者”连接漏报情形。按具体规定逐类核定，不预设每次均须双报或报一方即可。待复核具体报送规定及数据质量瑕疵的处罚适用。仅核本法直接适用时的通常幅度，不判个案管辖、减免或数行为并罚。未认定新缺陷。

**补登记原有证明（源码未改）**

| 条款 | 原有证明范围 | 定理 |
| --- | --- | --- |
| [第71条](https://github.com/lean-cn-law/lean-cn-law/pull/1718) | 零损失时二倍上限容不下正额罚款。保底上限仅为研究方案，沿用复核线索 #06。 | `CnLaw.Findings.NationalAudit.Ecological.energyLaw_art71_zero_loss_no_positive_fine` |
| [第73条](https://github.com/lean-cn-law/lean-cn-law/pull/1771) | 应急状态下符合所列违反且拒不改正，个人1万至5万元、单位10万至50万元，两档无共同正额。未覆盖停业整顿或吊证裁量。 | `CnLaw.Semantics.FixedFine.EnergyEmergency.admissible_iff`、`CnLaw.Semantics.FixedFine.EnergyEmergency.edges1`、`CnLaw.Semantics.FixedFine.EnergyEmergency.edges2`、`CnLaw.Semantics.FixedFine.EnergyEmergency.common_positive_iff` |
