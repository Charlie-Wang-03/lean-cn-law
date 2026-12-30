## 劳动合同单方解除的事由、预告和工会程序

模块 `CnLaw.Semantics.Social.LaborContract.TerminationConditions`，命名空间 `CnLaw.Semantics.Social.LaborContract.TerminationConditions`。

[《中华人民共和国劳动合同法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html-1)（`cn_06_018`），[2012-12-28 修正公布，2013-07-01 起施行](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html)。

| 条款项 | 适用条件与边界 | 证明 |
| --- | --- | --- |
| 37.1 | 劳动者通知单位，通常须书面提前30日，试用期提前3日即可。非书面试用期通知提前2、3、4日依次不满足、满足、满足。一般书面通知提前29、30、31日同样分界。日数未知且其他必要条件未被否定时待核。 | `resignation_day_bands`, `resignation_missing_days` |
| 38.1.4 | 劳动者以单位制度为由解除，制度违法还须损害该劳动者权益。损害未核时，已知违法仍不足以确认该项。 | `resignation_rules_harm` |
| 39.1.4 | 同时与另一单位建立劳动关系后，严重影响本单位任务即可。无严重影响时，单位先提出改正且劳动者随后拒不改正也可。 | `dismissal_dual_alternatives` |
| 40.1.2 | 初评不能胜任，培训或调岗后仍不能胜任才符合本项。即使两次均不胜任，中间没有任何一项措施也不满足。 | `dismissal_capability_sequence` |
| 40.1 | 单位书面通知劳动者本人至少提前30日，或解除前已额外支付1个月工资。仅有书面通知时，29日不足，30、31日足够。已付时日数未知也满足手续。 | `dismissal_notice_bands`, `dismissal_notice_missing` |
| 42.1.3 | 患病或非因工负伤，还须在相应医疗期内。病伤已定而期间未核，保护状态待核。 | `dismissal_medical_scope` |
| 42.1.5 | 本单位连续工作满十五年且距法定退休年龄不足五年才落入本项保护。连续工龄179、180、181个月依次不成立、成立、成立；距退休59、60、61个月依次成立、不成立、不成立。两项月数未明且未被他项否定时保护待核；恰满十五年但距退休恰五年整不落入保护（本项不增加阻断）；第42条其余保护情形并入 `other` 时，第40条第2项路径等于 `(不能胜任∧手续)∧(医疗期∨other).not`，其余保护仍独立阻断；落入本项保护时即使另有其他保护，第40条第2项路径同样阻断；第39条第4项原判断保留。 | `dismissal_senior_scope`, `dismissal_senior_tenure_bands`, `dismissal_senior_retirement_bands`, `dismissal_senior_unknown_tenure`, `dismissal_senior_unknown_retirement`, `dismissal_senior_unknown_both`, `dismissal_senior_blocks_capability_path`, `dismissal_senior_out_of_scope_keeps_route`, `dismissal_senior_boundary_keeps_other_protection`, `dismissal_senior_preserves_concurrent_work`, `dismissal_senior_contrast`, `dismissal_senior_monotone` |
| 42.1 | 第40条第2项事由及手续齐备，仍须排除医疗期及其他保护。调岗后仍不胜任且已付额外工资，其他保护未知时仍待核。无论第40条事由、手续及第42条各项保护如何，第39条第4项事由均保留原判断（成立、否定或待核）。 | `dismissal_protection_test`, `dismissal_paid_route`, `dismissal_medical_contrast`, `dismissal_preserves_concurrent_work` |
| 43.1 | 已建工会单位单方解除须事先向工会通知理由。漏通知本身按违反本条处理。已通知但另有违法或违约，工会仍有权要求纠正。 | `dismissal_union_review` |
| 43.1 | 工会提出意见后，分别检查单位是否未研究、未书面通知处理结果。仅回复仍可漏研究。否认有意见却确认已研究或答复该意见，两项均待核。 | `dismissal_union_response` |

限同一已核实的全日制劳动关系，双方身份固定。提前日数按外部依法核计的最少日数比较，恰满即满足。连续工作月数与距法定退休年龄月数均由外部依法核计；满十五年按不少于180个月、不足五年按少于60个月比较。跨试用期能否走短期程序、严重影响、工资是否足额和医疗期均由外部核定。事实区分成立、否定、待核。单项不成立只排除该项。第42条其余保护情形合并输入，不能因缺证直接排除。

第38条仅核所列事由，不推导免告知。第43条只查原程序，不判断未建工会、事后补正或解除的最终效力。第21条试用期限制、第41条裁员与第45条期满续延沿用各自专题，本专题不登记这些条文。

protectedExit 的第二分量与第46条第3项补偿模型 capabilityPay 共用 capabilityAfterProtection。第39条的判断单独保留。
