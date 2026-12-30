---

## 突发公共卫生事件应对法 · 发现、报告与调查排除

[《中华人民共和国突发公共卫生事件应对法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e8dee9361eaa4d83a63f0c603dbf2df1.html)（2025-09-12 通过，依第65条自 2025-11-01 施行）。全国目录 `cn_04_081`。第30条第3、4款、第31、32、58条与镜像 `lexifina/china-law@8cfb75cf` 正文及标点一致。

新增模块 `CnLaw.Semantics.Administrative.PublicHealthEmergency.Reporting`，定理前缀 `CnLaw.Semantics.PublicHealthEmergency.Reporting`。

| 条款 | 可核验的判断 | 定理 |
| --- | --- | --- |
| 第30条第3款 | 检验检测机构发现规范要求报告的情形，或发现事件已经或可能发生，任一即触发。核查单份报告须向所在地疾控机构报告，自对应发现起经过的精确秒数不超过 7200。7199、7200 秒在限内，7201 秒超时。时间未明且对象未被否定时保留未定。 | `testingDuty_iff`、`testingReport_iff`、`missingTime` |
| 第30条第4款 | 有关单位发现本单位发生或可能发生事件后，立即防止危害扩大、立即向所在地疾控机构和有关行业主管部门报告，三者缺一不可。 | `unitResponse_iff` |
| 31 | 向三类对象中任一类立即报告即可，三路都未报才否定履行。 | `general_report_status` |
| 第31条与第30条第3、4款 | 检验检测机构发现可能发生事件时，两小时与立即报告的文字条件同时满足。一般报告通过适当渠道立即报三类对象之一即可。仅立即报所在地疾控机构，满足第31条，仍缺第30条第4款的行业报告。 | `concurrentTriggers`、`generalReport_iff`、`cdcOnly` |
| 第32条 | 单位或个人已报告且经调查排除事件，方可依本条确认该报告免责。调查未结保留未定，不适用本条不推出有责。 | `protection_iff` |
| 第58条 | 补登记 [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的单位罚款模型。发生或可能发生事件的单位报告违法或干预报告，造成严重后果的并处罚款，闭区间为 1,000,000 至 10,000,000 分。 | `CnLaw.Semantics.FixedFine.EmergencyReport.admissible_iff`、`CnLaw.Semantics.FixedFine.EmergencyReport.edges1` |

第58条原模块为 `CnLaw.Semantics.Administrative.FixedFines.Administrative`。未从单份报告超时推定违法、因果关系或严重后果。第30条第2款医疗卫生机构及其人员的网络直报与替代渠道未纳入。模型不将“立即”换算为两小时。请复核主体重合时能否以一次报告同时履行、如何判断立即性及第32条免责范围。尚未作独立 Norm 对照或漏洞定性。
