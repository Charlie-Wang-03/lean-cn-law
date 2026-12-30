## 学前教育中的责任要件与特别适用

模块 `CnLaw.Semantics.Administrative.Preschool.LiabilityRoutes`，命名空间 `CnLaw.Semantics.Administrative.Preschool.LiabilityRoutes`。[源码](../../../CnLaw/Semantics/Administrative/Preschool/LiabilityRoutes.lean)。

[《中华人民共和国学前教育法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html)（`cn_04_080`）于 2024-11-08 通过并公布，2025-06-01 施行。[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)截至 2026-08-28 仍列该版。2026-12-19 检索未见后续修订或废止决定。下列引文经逐款核对市场监管总局全文，与固定镜像 `lexifina/china-law@8cfb75cf/法律/学前教育法` 一致。

| 条款项 | 核验条件与边界 | 证明 |
| --- | --- | --- |
| 77.1 | 居住区建设单位违反配套园建设或移交要求，或改变土地用途，均触发限期改正。仅移交违规也足够。主体未确认时仍单列行为判断，改正结论待定。具体部门分工和处罚另核。 | `preschool_correction_grounds`, `preschool_transfer_alone`, `preschool_correction_result` |
| 80.1.1–80.1.3 | 体罚、变相体罚或第2项任一侵害均可独立成立。第3项比较不良后果要求的两种适用范围，见下文。 | `preschool_staff_conduct`, `preschool_ethics_scope` |
| 80.1.3 | 分别记录两种读法的依据、适用范围与核实状态，核对分歧和同结论情形。 | `preschool_scope_binding`, `preschool_scope_branches`, `preschool_scope_pending`, `preschool_scope_controls` |
| 80.1 | 教师或其他工作人员身份确认后，任一项成立即触发县级教育行政部门禁业。吊证另须情节严重。未定禁业期限，未判断实际吊证、处分或解约。 | `preschool_staff_measures` |
| 81.1 | 学前教育活动中违反本法，同一责任本法未规定且其他法律或行政法规有规定，才走本条转致。查到外部规定但本法有无规定不明时待核。 | `preschool_referral_test`, `preschool_referral_uncertain` |
| 82.1 | 民事分句要求违反本法，侵害学前儿童、幼儿园或教职工的合法权益并造成该对象人身损害或财产损失。不能拼接不同对象的事实。未核治安和刑事责任。 | `preschool_injury_witness`, `preschool_injury_exclusion`, `preschool_civil_routes`, `preschool_no_pooling` |
| 82.1 | 把人身损害归给园本身时，整批待核。其余情形下，若已确认违法，查到一条完整肯定记录即足够。未查全且无人命中则待核。 | `preschool_inconsistent_injury` |
| 83.2 | 军队幼儿园管理须同时遵守本法与军队有关规定。只遵守一组，另一组已确认违反，仍有未履行事项。 | `preschool_military_compliance`, `preschool_special_subject`, `preschool_joint_results` |
| 84.2 | 幼儿园实际提供托育服务才触发本款。仅有开班意向不足。有关法律法规已遵守、国家有关规定遵守情况未知时，适用已定，是否违反待核。 | `preschool_care_compliance`, `preschool_joint_results` |

**第80条的事实录入**　第1项的两种体罚和第2项的四种侵害均以儿童为对象。第3项分别核实是否危害儿童身心安全、是否违反适用的职业道德规范。后者独立认定，不另要求行为直接针对儿童。不良后果须能归因于所查的第3项行为。

例如，幼儿园教师对家长的行为经核实违反职业道德规范并造成可归责的不良后果，二者均记为是。前两项六种行为及危害儿童身心安全均记为否。身份和情节严重均已确认时，两种读法都触发禁业和吊证。若仅因行为针对家长而将违规误记为否，两种读法都会漏掉这两项措施。

**待法学复核的文义问题**　第80条第1款第3项用逗号隔开并列行为与结果。若结果条件统摄两支，仅违反职业道德规范且未造成不良后果、无其他行为时，不触发本条禁业。若只修饰紧邻的危害行为，同一事实触发禁业。

两种读法都只依据本项文字，均未核实有权机关是否采纳。共同修饰对应 `sharedConsequence`（`true`），就近修饰对应 `nearestConsequence`（`false`）。身份已确认且仅违反职业道德时，无不良后果且情节不严重，两说均不触发吊证。若造成可归责的不良后果且情节严重，两说均触发禁业和吊证。即使结果一致，也不能据此作出现行解释结论。

事实分为肯定、否定和未定，证据冲突按未定输入。第77、80、83、84条的特定主体不符或待核时，对该主体的处置或适用判断均未定。未命中某条路径不能推出免责。第83、84条仅核第2款，分别判断适用和适用后是否有未履行事项，不裁断规范优先关系。
