## 《中华人民共和国戒严法》总则与戒严实施补全（第1、2、4—7、9—11条）

模块 `CnLaw.Semantics.Constitutional.MartialLaw.GeneralAndImplementation`，命名空间 `CnLaw.Semantics.Constitutional.MartialLaw.GeneralAndImplementation`。

《中华人民共和国戒严法》（`cn_02_028`，1996年3月1日通过、公布并施行，版别 `1996-03-01`），全部引文逐字核对自仓内固定全文 `corpus/national/cn_02_028/articles/`。本分片覆盖第一章总则及第二章戒严实施的剩余 9 条，与既有 `Lifting`（第3、12、17条）、`Measures`（第8、13—16、21、23、26、28条）及 `EnforcementAndSupplementary`（第18—20、22、24—25、27、29—32条）共同实现全法 32 条覆盖。

| 条款 | 规则与边界 | 定理 |
| --- | --- | --- |
| 第1条 | 依据中华人民共和国宪法制定本法。 | `art1BasisGrounded_iff` |
| 第2条 | 发生严重危及国家统一、安全或社会公共安全的动乱、暴乱或严重骚乱，且不采取非常措施不足以维护社会秩序与保护人民生命财产安全的紧急状态时，国家可以决定实行戒严。 | `martialLawDecisionAllowed_iff`、`martialLawDecisionAllowed_negated_iff` |
| 第4条 | 戒严期间，为保证戒严实施和维护社会治安秩序，国家可依法在戒严地区内对公民权利和自由的行使作出特别规定。 | `specialRightsRuleAllowed_iff` |
| 第5条 | 戒严地区内的人民政府应当依法采取必要措施，尽快恢复正常社会秩序，保障人民生命财产安全和基本生活必需品供应。 | `govProtectionDutyDue_iff` |
| 第6条 | 戒严地区内的一切组织和个人必须严格遵守戒严令及实施规定，积极协助人民政府恢复正常社会秩序。 | `subjectComplianceAssistDue_iff` |
| 第7条 | 国家对遵守戒严令及实施规定的组织和个人采取有效措施保护其合法权益不受侵犯。 | `lawfulRightsProtectionDue_iff` |
| 第9条 | 全国或个别省级全域戒严由国务院组织实施；省内部分地区由省级人民政府组织实施，必要时国务院可直接组织实施；组织实施戒严的机关称为戒严实施机关。 | `isMartialImplementingOrgan_cases` |
| 第10条 | 戒严实施机关建立戒严指挥机构协调行动并统一部署实施措施；执行戒严任务的人民解放军在统一部署下由中央军事委员会指定的军事机关指挥。 | `commandBodyAuthorityActive_iff`、`plaMilitaryCommandValid_iff` |
| 第11条 | 戒严令应当规定戒严的地域范围、起始时间、实施机关等事项。 | `martialOrderContainsRequired_iff` |

**逐条原文—规则机器核验（NormVerify）说明**：第1、4—7、9—11条结构化记录与原文完全一致，均已绑定类型化投影。第2条上游全国库抽取记录的引文字段仅保留末句“国家可以决定实行戒严。”（遗漏前段67字紧急状态条件原文），模块在完整建模第2条全部实质要件的基础上，对末句建立真实投影并对前段保留逐字原文映射，如实保留上游部分覆盖状态。
