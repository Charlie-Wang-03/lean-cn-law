## 幼儿园安全处置与日常保育教育

模块 `CnLaw.Semantics.Administrative.Preschool.CareSafety`，命名空间 `CnLaw.Semantics.Administrative.Preschool.CareSafety`。[源码](../../../CnLaw/Semantics/Administrative/Preschool/CareSafety.lean)。

[《中华人民共和国学前教育法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html)（`cn_04_080`）于 2024-11-08 [通过并公布](https://www.spp.gov.cn/spp/tt/202411/t20241108_671633.shtml)，自 2025-06-01 施行。2026-12-19 核对第51至56条，市场监管总局所载正文与固定镜像 `lexifina/china-law@8cfb75cf/法律/学前教育法` 一致。[2026-08-28 现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列为 2024 年通过。[2026-11-06 修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法，未检出后续通过的修订或废止决定。

各项均针对同一幼儿园和同一事项。主体不符或未确认时，结果未定。单项事实分成立、否定、未定，缺证或证据冲突记未定。义务缺口须同时确认义务触发和相应要求未落实。表中仅核所列分句。

| 条款 | 事实与结论 | 证明 |
| --- | --- | --- |
| 51(2–3) | 使用校车才触发校车专项义务。合规与保护任一未落实即有缺口。不用校车仍须按规定投保校方责任保险。 | `preschool_bus_gap`, `preschool_no_bus_insurance` |
| 52(1) | 园方发现侵害、疑似侵害或其他危险，任一即须立即保护并向公安、教育等有关部门报告。对任意发现事实，立即保护与报告分别查缺。已确认侵害并立即保护，未报告仍有报告缺口。 | `preschool_discovery_trigger`, `preschool_discovery_gaps`, `preschool_suspicion_alone` |
| 52(2) | 园内发生紧急情况时，优先保护人身安全、立即救助和避险缺一即有措施缺口。及时向有关部门报告另核。紧急情况待核且未报告时，即使三项措施均已落实，报告缺口仍待核。 | `preschool_emergency_response`, `preschool_emergency_measures` |
| 52(3) | 前两款任一情形即须及时通知父母或其他监护人。即使紧急处置和报告全部完成，未通知仍有缺口。 | `preschool_notice_either`, `preschool_notice_gap`, `preschool_report_without_notice` |
| 53(1) | 只核科学合理的一日生活制度和户外活动时间保障。制度合格、户外活动时间待查时，两项合查未定。 | `preschool_daily_outdoors` |
| 54(1) | 招收残疾儿童后，可自配必要资源或与合格的特殊教育机构、康复机构合作。逐家核设施、设备、专业人员。无论走哪条路径，均另核是否按儿童实际情况开展保教。招收待核时，即使已查明自配不足且无合格合作方，资源缺口仍待核。 | `preschool_partner_criteria`, `preschool_partner_search`, `preschool_inclusion_response`, `preschool_inclusion_gaps`, `preschool_admission_trigger` |
| 55(2) | 依规科学实施须兼顾身心发展规律和年龄特点。即便两项均满足，园方组织学前儿童参与商业性活动仍触禁。 | `preschool_commercial_independent` |
| 56(2) | 分别核国家通用语言文字的基本地位、加强普通话教育和口语能力提高情况。仅有教学措施不能证明能力提高。 | `preschool_language_components` |

第54条按“具有”修饰合作机构的读法逐家核验。自配不足，两家合作方一家缺人员、另一家缺设施，清单穷尽时判资源有缺口，未查全时未定。能否将联合服务体认定为同一合格机构须另核。第52条报告对象是否齐备、“立即”和“及时”均由外部核定。第56条不把基本语言限定为唯一语言。模型不判断处罚或立法缺陷。
