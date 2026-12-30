## 再犯加重处罚何时影响合伙人、辩护人和诉讼代理人资格？

命名空间：`CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline`。

[《中华人民共和国律师法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061)第55、57条，2026年8月28日第四次修正，依[主席令第八十四号](https://www.court.gov.cn/xinshidai/xiangqing/510011.html)自2026年9月1日起施行。投影用修正日作版别键，沿用的计算模型以施行日作键，未证明两键等同。

律师于2027年3月1日受到警告，2028年3月1日又发生应予警告的情形，仍在一年内。设区的市级或者直辖市的区人民政府司法行政部门拟处五个月、六个月均在幅度内。假设实际处罚于2029年1月1日期满，2032年1月1日仍受本款禁任限制的只有六个月一案，次日已逾三年。只有拟处方案时，实际受罚仍待核。

第55条第一款对应 i_83，按分号拆分，两支分别校验抽取前缀并补回机关，次支还原“其”字。两个条件分别对应两类处罚。第二款 i_84 单核律所。每个处分分支或禁令按完整分句映射，另核主体、前提、期限及例外等抽取字段。第57条第一款 i_86 核合伙人，第二款 i_87 核辩护人、诉讼代理人及刑事、民事、行政诉讼当事人的监护人或近亲属例外。

每份记录限定同一主体、同类处罚。前罚及再次行为应受何罚均待外部认定。起点为受警告日、停止执业期满日或停业整顿期满日。旧模型日期比较容许相等，此处同日另核是否确实后发。按公历年且不顺延，在日期有效、期满不早于决定的前提下，决定前排除本次禁任。执行中是否禁任留待复核。不据此确定其他资格、处罚竞合、救济或实罚月数和起止日期的真实性。

`cn_04_027` · 模块 `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline`

原文复核命令为 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_027 --articles 55 57`。复现证明可运行 `lake env lean CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean`。

| 条文 | 核验要点 | 定理 |
| --- | --- | --- |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L196) | 再应警告，市或直辖市区级司法行政部门拟处3至12个月，含两端。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.proposed_months_iff` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L204) | 机关正确、月数未知，只有再犯条件被否才能否定方案。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.open_duration` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L212) | 缺起点或再次行为日，前罚或再次应罚明确不成立才排除，否则再犯及三种方案均待核。各方案机关正确，拟停止执业为3至12个月。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.missing_date_reviews` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L229) | 起点缺证，仍可依据已否定的前罚或再罚要件排除。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.absent_dates` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L236) | 同日时以先后证据为准。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.same_day_order` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L241) | 后发且日期有效时，周年末日计入。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.calendar_upper` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L251) | 省级吊证分别审查个人停止执业史、律所停业整顿史。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.provincial_targets` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L259) | 期满后禁任要有实罚、至少六个月及有效窗口。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.qualifying_duration` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L270) | 联查第55条第一款，拟处和实罚月数相同时，交集为6至12个月，且未逾三年。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.overlap_range` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L291) | 仅个人吊证且例外已排除时，本次诉讼禁令成立。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.personal_exception` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L300) | 三类诉讼中任一身份成立就排除本款禁令。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.exception_priority` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L311) | 一年、二年末日和次日，错机关及错主体。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.anniversary_cases` |
| [第55条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L328) | 同日先后、非法日期、缺月数与明确不足。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.evidence_cases` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L342) | 决定日在评估日之后，即使月数待核也排除本次禁任。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.before_decision` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L351) | 五个月与六个月、三年末日与次日、执行中待核。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.actual_penalty_cases` |
| [第57条](../../../CnLaw/Semantics/Administrative/LawyersAndNotarization/RepeatDiscipline.lean#L366) | 区分律所证、个人证和身份待核。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.exception_cases` |
| 55 | 周年终点无法计算时，时序待核；其他必要事实被否定时仍可排除。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.unknown_period_result` |
| 55 | 两类吊证分别使用对应处罚史，其他措施在所有机关层级均排除。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.revocation_output` |
| 57 | 由所选措施与独立取得的吊证事实确定本次诉讼限制。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.litigation_output` |
| 55 | 四款及组合模型的主引、附引均固定于所引版本。 | `CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline.source_bindings` |
