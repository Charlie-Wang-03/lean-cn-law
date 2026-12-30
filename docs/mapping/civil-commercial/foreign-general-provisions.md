## 涉外民事关系法律适用法第一章：一般规定（`CnLaw/Semantics/Procedural/ForeignRelated/GeneralProvisions.lean`）

模块 `CnLaw.Semantics.Procedural.ForeignRelated.GeneralProvisions`，命名空间 `CnLaw.Semantics.Procedural.ForeignRelated.GeneralProvisions`。

依据 `corpus/foreign_related_civil_law.md` 第 2 至 10 条与第 51 条（2010-10-28 通过，2011-04-01 施行；统一法源标识 `cn_03_022`，版别键 `2010-10-28`）。第 1 条为立法目的，不构造判断。最密切联系、法律是否允许选择、是否存在强制性规定、外国法适用是否损害社会公共利益、外国不同区域及其最密切联系区域、外国法能否查明及该国有无规定、新法与旧法是否不一致，以及第 51 条之外已经核定的原适用结果均由外部核定；本模块只固定选择结构、覆盖关系与新旧法适用接口。

**逐项法源关联。** 第 3 至 10 条与第 51 条均按同法同版登记独立精确引文，每一项实质判断本身即是携带其对应法源与解释说明的 `LegalModel`，全称定理直接约束该模型的 `.expected`：

- 第 2 条：`article2Text`（全文，两款）→ `applicableLaw`。
- 第 3 条：`article3Text` → `expressChoice`；第 4 条：`article4Text` → `mandatoryOverride`；第 5 条：`article5Text` → `publicOrderOverride`。
- 第 6 条：`article6Text` → `multiRegionLaw`；第 7 条：`article7Text` → `limitationLaw`；第 8 条：`article8Text` → `characterizationLaw`；第 9 条：`article9Text` → `excludeRenvoi`。
- 第 10 条：`article10Paragraph1Text`（第一款全文）→ `partyProvisionDuty`，只对应第一款第二句「当事人选择适用外国法律的，应当提供该国法律」，不把第一款第一句的机关查明职权写成当事人义务；`lawAfterAscertainment` 以 `article10Text`（同条全文，两款）为主法源，并以 `article10Paragraph2Text`（第二款）为关联法源。第二款「不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律」含两个并列情形：查明失败（`ascertained = false`）与已查明但无规定（`ascertained = true ∧ hasProvision = false`）均返回中国法；只有已查明且该国有规定（`ascertained = true ∧ hasProvision = true`）才返回外国法。该二分支不借用第 2 条或第 51 条作依据。
- 第 51 条：`article51Text` → `laterLawOverride`、`laterLawPriority`。第 51 条只规定不一致时适用本法，不判断旧法条文的具体冲突；一致时本条不触发（`laterLawOverride.expected` 返回 `none`），不新选旧法，也不补选本法，只原样保留外部既定结果 `established`。该结果由第 51 条以外的规则核定，不是本条对旧法的授权；旧法的时际适用须另核（例如《民法典》第 1260 条自 2021-01-01 起废止《民法通则》《继承法》），旧法已不可用时 `established` 为 `none`。`laterLawPriority` 仍以同一 `article51Text` 为主法源。

`statuteModel` 只是模块总览索引：主法源列第 2 条，`supporting` 完整列第 3 至 10 条（含第 10 条分款法源）与第 51 条，**不替代任何逐项判断的独立法源绑定**。`lawAfterAscertainment_source_not_article2` 直接核验第 10 条判断的 `reading.source` 等于 `article10Text` 且不等于 `article2Text`；若误将关联换为第 2 条，该定理与 `scripts/tests/test_foreign_related_general_provisions.py`（内嵌 `LEAN_CONTRACT` 回归测试）的来源绑定回归均不可通过。

| 条款与边界 | 判断模型或词项映射 | 定理 |
|---|---|---|
| 第 2 条（主法源 `article2Text`）：其他法律特别规定优先，其次本法规定，皆无规定时适用最密切联系法 | `applicableLaw` | `applicableLaw_special`, `applicableLaw_this`, `applicableLaw_closest`, `applicableLaw_gap_iff`, `applicableLaw_some_iff`, `applicableLaw_special_priority` |
| 第 3 条（主法源 `article3Text`）：法律允许且以明示方式作出的选择产生所选择的准据法 | `expressChoice` | `expressChoice_iff`, `expressChoice_no_permission`, `expressChoice_not_express` |
| 第 4 条（主法源 `article4Text`）：中国法的强制性规定在其范围内直接适用，优先于当事人选择 | `mandatoryOverride` | `mandatoryOverride_iff`, `mandatory_beats_choice` |
| 第 5 条（主法源 `article5Text`）：适用外国法损害社会公共利益时改适用中国法 | `publicOrderOverride` | `publicOrderOverride_iff`, `publicOrder_beats_foreign` |
| 第 6 条（主法源 `article6Text`）：外国法律区域不同的，适用最密切联系区域法，否则适用该国法 | `multiRegionLaw` | `multiRegionLaw_closest`, `multiRegionLaw_same`, `multiRegionLaw_singleRegion`, `multiRegionLaw_iff` |
| 第 7 条（主法源 `article7Text`）：诉讼时效适用相关涉外民事关系应当适用的法律 | `limitationLaw` | `limitationLaw_eq` |
| 第 8 条（主法源 `article8Text`）：定性适用法院地法律 | `characterizationLaw` | `characterizationLaw_eq` |
| 第 9 条（主法源 `article9Text`）：适用的外国法律不包括该国的法律适用法（不承认反致） | `excludeRenvoi` | `excludeRenvoi_eq`, `excludeRenvoi_body` |
| 第 10 条第一款（主法源 `article10Paragraph1Text`）：当事人选择外国法时负提供义务 | `partyProvisionDuty` | `partyProvisionDuty_iff` |
| 第 10 条（主法源 `article10Text`，第二款为关联法源 `article10Paragraph2Text`）：已查明且该国有规定时适用外国法，查明失败或者该国无规定时适用中国法 | `lawAfterAscertainment` | `lawAfterAscertainment_useForeign`, `lawAfterAscertainment_unascertained`, `lawAfterAscertainment_noProvision`, `lawAfterAscertainment_iff`, `lawAfterAscertainment_source_not_article2` |
| 第 51 条（主法源 `article51Text`）：所列旧法规定与本法不一致时，适用本法；一致时本条不触发，仅保留第 51 条之外已核定的原适用结果 `established`（旧法不可用时为 `none`） | `laterLawOverride`, `laterLawPriority` | `laterLawOverride_inconsistent`, `laterLawOverride_consistent`, `laterLawPriority_inconsistent`, `laterLawPriority_consistent`, `laterLawPriority_iff`, `laterLawPriority_consistent_external_this`, `laterLawPriority_consistent_external_controls`, `laterLawPriority_consistent_old_unavailable`, `laterLawPriority_inconsistent_old_unavailable` |
| 第 2 条第二款，本法和其他法律的规定是否都已排除 | `closestConnectionTrigger` | `closestConnectionTrigger_iff`、`closestConnection_on_resolved_inputs` |
| 第 10 条第二款，何时可以确定转而适用中国法 | `chinaLawTrigger` | `chinaLawTrigger_iff` |
| 所有选法判断及其对应条款，逐项核对 12 个判断和 14 条记录的位置 | 上列模型和逐款记录 | `choice_source_positions` |
| 第 2、10 条，将分句引文按款拼回，与判断所引原文逐字比较 | `applicableLaw`、`partyProvisionDuty`、`lawAfterAscertainment` | `choice_source_sentences` |
| 第 10 条第一款，核对人民法院和行政机关的类别，保留仲裁机构原称 | `ascertainmentOrganizations` | `ascertainment_referents` |
| 第 2 至 10 条、第 51 条，各项事实分别输入总览的 12 个位置 | `statuteModel` | `statuteModel_results` |
| 第 10 条，核对三类查明主体、两种条件及适用中国法的结果 | `ascertainmentMap`、`fallbackMap` | `ascertainment_terms` |
| 第 10 条第二款，分别检验触发条件和选法结果 | `fallbackMap`、`lawAfterAscertainment` | `fallback_conditions` |
| 第 51 条，逐项核对三个旧条号、不一致条件及适用本法的结果 | `priorityMap` | `priority_terms` |

### 怎样核对条文和判断结果

[法律原文](https://www.jinan.gov.cn/col22236/art/2023/art_22236_4944612.html)与本模块的 46 条公开定理可按上表对读。逐条原文与规则核验（NormVerify）只统计表内 10 条。第 2 条分一般规则、特别规定和兜底三项，第 10 条分机关查明、当事人提供和转而适用中国法三项。其余八条各一项，共 14 项，覆盖所选条文的 425 个实质字符。第 2 条和第 10 条的第一款均分两句取原文。第 51 条按原文还原抽取时省去的第三十六条后的逗号。

**本法没有规定，是否就适用最密切联系法**？如果其他法律尚未查清，结论待核。如果其他法律确有可适用的规定，排除兜底。只有两处都确认无规定，才满足第二款。三项选择函数只用于各层已经核实且没有其他普通规定须另行适用的情形。两个候选结果相同，无法据此推断适用依据。

在人民法院审理的案件中，还须核对[最高人民法院司法解释（一）2020 年修正文本第 3 至 6、8 条](https://www.court.gov.cn/fabu/xiangqing/282631.html)。例如，本法未规定而其他法律有规定的，另行适用其他法律的规定。各方援引同一国家法律且对法律适用没有异议时，法院可以认定已作选择。第 3 条模型只处理已核定的授权和明示选择，不自行评价诉讼行为。

**外国法尚待查明会怎样**？在尚未确认该国无相关规定时，不能把正在查明当成查明失败。已经确认不能查明时，即使该国有无规定待核，第 10 条第二款的条件也已满足。两处兜底判断均区分成立、不成立和待核，原来的二值判断仅用于事实已核定的情形。

**当事人没有提供外国法，能否直接改用中国法**？ 先核实是否由当事人选法。即使由当事人选择，人民法院仍有查明职责。对无正当理由逾法院所定期限未提供的情形，法院可以认定不能查明，须另核该认定。参见[最高人民法院司法解释（二）第 1、2、9、10 条](https://www.court.gov.cn/fabu/xiangqing/419042.html)。模型只接收已经核定的查明结果。即使外国法已查明，只要对系争事项没有规定，第二款仍会触发。两个候选法域都缺失时，输出相同也能单独检查触发条件。

**旧法已废止如何处理**？ [《民法典》第 1260 条](https://fgw.sh.gov.cn/cmsres/db/dbb0bc6aa18e450090ccd88dd6a6b019/cb357307b40e4d278e664a22a3331252.pdf#page=206)列明《民法通则》《继承法》自 2021 年 1 月 1 日起废止。第 51 条所引旧条文在个案中的时际效力仍须另核。未发生不一致时，保留外部既定结果。如果该结果空缺，仍为空缺。发生不一致但本法指向的法域待核时，优先规则已触发，不能退回原结果。[仓库 2026 年 12 月 14 日实务复核记录第 114 项](https://github.com/lean-cn-law/lean-cn-law/blob/ae55b2d2748286d7298406a5612756a34850db97/reports/practice-review/verdicts-726/verdicts.jsonl#L114)将这一旧法援引线索列为证据不足。

第 4 条只在强制性规定所及范围内直接适用该规定。第 5 条另以公共利益受损为条件。第 7 条和第 9 条分别接收基础关系的准据法和已排除冲突规范的外国实体法。两组判断各自具有相同的输入输出行为。总览定理能核验结果，区分其法律依据还须逐项核对法源和词项。

另见[最高人民法院司法解释（三）第 1、12、13 条](https://www.court.gov.cn/fabu/xiangqing/520771.html)。该解释自 2027 年 1 月 1 日起施行。当事人依法选用外国法时，另行明确纳入该国法律适用法的约定无效，其他约定的效力不受影响。过渡规则区分尚未审结的一、二审与施行前已终审案件的再审。第 9 条模型只接收已排除外国冲突规范的实体法，不处理约定的部分无效和过渡程序。
