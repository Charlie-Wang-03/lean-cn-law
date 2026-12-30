---

## 最高人民法院商业秘密民事案件司法解释（`CnLaw/Semantics/CivilCommercial/IntellectualProperty/TradeSecretInterpretation.lean`）

[《最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定》](https://github.com/lexifina/china-law/blob/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/司法解释/最高人民法院/最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定/)（法释〔2020〕7号，2020-09-10公布，2020-09-12施行，共29条，现行有效）。模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.TradeSecretInterpretation`，定理命名空间 `CnLaw.Semantics.TradeSecretInterpretation`。法源定位使用 `LawSource.SourceText` 的待登记键 `.pending "spc-trade-secret-interp-2020"`。

本专题覆盖商业秘密三要件与边界（第1—7条）、侵权手段/员工/实质相同/反向工程及原告资格与时间适用（第8—14、16—18、26—28条）、行为保全/诉讼保密/刑事证据/赔偿程序（第15、19—25条），并单独核对司法解释援引旧版《反不正当竞争法》条/款的现行位置。所有涉及裁量、开放概念或未核定事实的条件使用三值 `FactStatus`；模型不判断具体信息是否受保护、侵权是否成立或赔偿数额，也不作缺陷定性。

因司法解释尚无全国法律骨架编号，本专题**不创建 `data/semantic_coverage/*.json`**，不伪造 `law_id`；待接入骨架后再补登。未修改任何全局生成文件或 `results/` 账本。

| 条款 | 模型与边界 | 公开定理 |
|---|---|---|
| 第1条 | 第1—3款分别登记技术信息、经营信息、客户信息的明列项；原文以“等信息”收尾，枚举不封闭化。 | `article1_enumeration_shapes` |
| 第2条 | 第1款排除仅以长期稳定交易关系主张客户信息构成商业秘密；第2款要求个人信赖、离职后客户自愿选择及员工证明并存，才认定无不正当获取手段。 | `customerClaimSucceeds_iff`、`customerClaimSucceeds_undetermined_iff`、`noImproperMeansByCustomerChoice_iff` |
| 第3条 | 被诉行为发生时须同时不为普遍知悉且不容易获得；任一公开要件成立即否定非公知性，缺证保持未定。 | `notPublic_iff`、`notPublic_negated_iff` |
| 第4条 | 第1款五类公开情形择一成立时可以认定公众知悉，法院认定须另行核实；第2款公开信息衍生新信息须独立符合第3条，不使原公开信息重新成为秘密。 | `publiclyKnown_iff`、`derivativeNotPublic_iff`、`publicDiscretionBoundary_spec`、`publicDiscretionBoundary_negated_iff` |
| 第5条 | 第1款行为前采取且合理；第2款五类衡量因素为开放列举，不设为单独充分条件。 | `reasonableMeasuresFinding_iff`、`article5_factor_shape` |
| 第6条 | 七类保密措施之一加“在正常情况下足以防止泄露”即应认定采取相应保密措施；保留其他合理措施兜底。 | `article6MeasureSufficient_iff` |
| 第7条 | 商业价值须源于非公知性且具现实或潜在价值；生产经营阶段性成果须同时符合前款条件。 | `commercialValueFound_iff`、`stageResultCommercialValue_iff` |
| 第1、3、5、7条综合 | 汇总信息类型、非公知性、商业价值、相应保密措施四项正面要件；不替代个案事实认定。 | `tradeSecretEstablished_iff` |
| 第8条 | 违反法律规定或公认商业道德获取商业秘密，构成其他不正当手段获取。 | `otherImproperAcquisition_iff` |
| 第9条 | 直接使用、修改改进后使用、据以调整优化改进生产经营活动三类使用形态择一成立。 | `useOfTradeSecret_iff` |
| 第10条 | 第1款法定或约定保密义务；第2款未约定时须情境因素及知道或应当知道并存。 | `declaredConfidentialityDuty_iff`、`impliedConfidentialityDuty_iff` |
| 第11条 | 经营管理两类人员明列范围；不判断实际劳动关系、职务或接触机会。 | `employeeOrFormerQualifies_iff` |
| 第12条 | 五项获取渠道或机会因素为可考虑因素，不设为必须全部具备或任一独立充分；仅登记范围。 | `article12_factor_shape` |
| 第13条 | 第1款无实质性区别为条件；第2款五项因素为裁量考虑，不转为必要条件。 | `substantiallyIdenticalFinding_iff` |
| 第14条 | 反向工程须公开渠道、技术手段、拆卸测绘分析并存；合法来源抗辩为自主研发，或反向工程成立且先前无不正当获取。 | `reverseEngineeringDefined_iff`、`lawfulSourceDefense_iff`、`lawfulSourceDefense_all`、`lawfulSourceDefense_priorImproper`、`reverseObtained_established_iff`、`reverseObtained_negated_iff`、`reverseDefenseDetailed_established_iff`、`reverseDefenseDetailed_negated_iff` |
| 第15条 | 行为保全须被申请人行为与难以执行/其他损害或难以弥补损害之一并存；紧急情形四十八小时内裁定，四十八小时含端点、四十九小时越界。 | `behaviorPreservationConditions_iff`、`urgentRulingWithin48_iff`、`urgentRulingWithin48_boundary` |
| 第16条 | 经营者以外主体侵犯商业秘密并依法主张民事责任时支持；不判断旧法第十七条具体赔偿项目。 | `nonOperatorCivilLiability_iff` |
| 第17条 | 一般停止侵害持续至公众知悉；一般期限明显不合理且尚未公开时可在保护竞争优势下限制期限或范围。 | `defaultInjunctionContinues_iff`、`limitedInjunctionAvailable_iff` |
| 第18条 | 返还载体、销毁载体或清除控制信息任一请求落入一般支持范围，保留个案例外。 | `carrierRemedySupported_iff` |
| 第19条 | 侵权导致公开时商业价值成为可考量赔偿因素；第2款四类因素明列，不封闭化。 | `publicDisclosureValueRelevant_iff`、`article19_factor_shape` |
| 第20条 | 第1款请求参照许可使用费为启动条件，裁量因素不设为全部前置门槛；第2款九类赔偿因素明列。 | `licenseFeeReferenceRequested_iff`、`article20_factor_shape` |
| 第21条 | 书面申请且处于受涵盖诉讼活动时应采取必要保密措施；违反措施分别触发民事责任及相应条件下的强制措施、刑事责任。 | `litigationConfidentialityMeasures_iff`、`litigationDisclosureSanctions_spec` |
| 第22条 | 第2款调取证据须机关保存、关联、客观不能自行收集、申请及不影响在办刑事案件五项并存；第1款证据审查标准仅作说明。 | `criminalEvidenceCollectionAllowed_iff` |
| 第23条 | 生效刑事裁判、同一侵权行为及当事人主张三项并存时支持作为民事赔偿依据。 | `criminalJudgmentBasisSupported_iff` |
| 第24条 | 前段责令提供账簿资料须初步证据、侵权人掌握与申请并存；后段不利推定须责令、无正当理由及拒不/不如实提供并存。 | `accountBookOrderAvailable_iff`、`adverseProfitInference_iff` |
| 第25条 | 中止民事案件须同一刑事案件未结、请求、听取意见及以刑事结果为依据之必要性并存。 | `civilSuspensionSupported_iff` |
| 第26条 | 独占许可人起诉直接受理；排他许可人共同起诉或权利人不起诉时自行起诉；普通许可人共同起诉或经书面授权单独起诉。 | `exclusiveLicenseeStanding_iff`、`soleLicenseeStanding_iff`、`ordinaryLicenseeStanding_iff` |
| 第27条 | 一审明确部分须在辩论结束前且内容明确；二审新主张须双方同意方可一并裁判，调解与另行起诉路径另计。 | `firstInstanceHearsSpecified_iff`、`secondInstanceJointAdjudication_iff` |
| 第28条 | 持续到法律修改后或发生在修改后，任一成立即适用修改后法律；具体修改日与行为时点外部核定。 | `appliesAmendedLaw_iff` |
| 第29条 | 已设置第1、2款法源锚点；施行日与过渡适用写入文件头和本文档，未另设专门定理。 | 法源锚点（无公开定理） |
| 第1、3、5、7、11、13、20条援引核对 | `currentAULClauseExists` 仅按现行2025年修订版反法条/款计数核对位置：第9条2款、第17条1款、第32条1款；所援引第9条第4款、第9条第3款、第32条第2款、第17条第4款均无对应位置，未核定条号保持未定。 | `old_reference_paragraphs_missing`、`current_reference_paragraphs_present`、`currentAULClauseExists_article9`、`other_article_clause_unknown` |

### 合成回归对照

- `tradeSecret_examples`：固定其余要件，只改变非公知性或保密措施，分别得到成立、否定、未定。
- `measures_examples`：第6条中仅设备管控成立且正常充分性成立时通过；正常充分性未定时保留未定；七项均否定时否定。
- `reverse_examples`：先有不正当获取时反向工程抗辩被阻断；不存在先前不正当获取时反向工程成立；自主研发可独立支持抗辩。
- `urgentRulingWithin48_other_outcomes`：紧急性被否定或待核时，特别期限的判断均待定。只有紧急性成立且超过四十八小时，结果才是否定。
- `urgentRulingWithin48_boundary`：紧急情形四十八小时成立，四十九小时否定。
- `old_reference_paragraphs_missing` 与 `current_reference_paragraphs_present`：仅见证现行条/款位置存在性边界，不推导实质规则失效。

`fs_or_established_iff` 是带 `legal_auxiliary` 说明的纯三值逻辑证明辅助，不承载独立法律判断。

### 待法学复核边界（防误报，不作为缺陷入库）

`results/ji_static_audit/faults.jsonl` 中以下静态线索仅为体系解释的待复核线索，不认定司法解释整体失效、不认定为立法技术瑕疵，也不写入缺陷账本：

- `42d12b829680`（第1条第1款）、`d3f80f9adab3`（第1条第2款）、`23e4838184bc`（第3条）、`7672bc37c28f`（第5条第1款）、`b899f770fe1d`（第7条第1款）援引《反不正当竞争法》第9条第4款，而现行2025年修订版第9条仅2款；
- `ef5f48f98bef`（第11条）援引第9条第3款，现行第9条仅2款；
- `9b761abe177d`（第13条第1款）援引第32条第2款，现行第32条仅1款；
- `ac98cce39f7b`（第20条第2款）援引第17条第4款，现行第17条仅1款。

`old_reference_paragraphs_missing` 只证明按现行条/款计数找不到对应位置；实质规则是否仍沿用、如何作体系解释、是否需修改司法解释，均待法学复核。现行《反不正当竞争法》第39条证明责任模型见 `CnLaw/Semantics/CivilCommercial/IntellectualProperty/TradeSecretBurdens.lean`（对应全国法 `Economic.S016` 第39条），与本司法解释的衔接仍须独立 Norm/法学复核。其余待复核事项包括：第2条客户自愿选择的证明标准、第4条公开渠道与衍生新信息的界限、第5/6条保密措施合理性、第12/13条裁量因素如何转化为个案认定、第15条紧急情形与四十八小时起算、第24条“正当理由”及不利推定数额、第26条许可合同类型与授权范围、第29条新旧司法解释衔接。模型未对第29条过渡规则、第12条获取机会结论、第19/20条赔偿数额计算及开放因素权重作终局判断。

### 公知裁量与反向工程信息取得的补充契约

法源为[最高人民法院公布文本](https://www.court.gov.cn/fabu/xiangqing/254751.html)，法释〔2020〕7号，2020年9月12日施行；后续效力历史需另核。`publicDiscretionBoundary` 同时输出第4条第1款列举入口及外部法院认定，前者否定不意味着必然非公知。`publicDiscretionBoundary_spec` 和 `publicDiscretionBoundary_negated_iff` 描述入口及裁判分量。第4条第2款仍由 `derivativeNotPublic` 独立处理，不从原材料公开推导新信息公开。

`reverseObtained` 以第14条第2款为主要依据、第1款为关联依据，分别检查产品公开渠道、技术手段、拆卸测绘分析等、取得技术信息、与被诉信息关联；`reverseDefenseDetailed` 另接第3款先行不正当取得事实。两个接口的 `established_iff` 和 `negated_iff` 分别覆盖全部成立、否定条件；`detailedStatus_undetermined` 与这些规格合用覆盖未定。否定只否定该路径，不推定侵权。自行开发仍由原接口单独表示，其与先行不正当获取并存的适用关系须法学复核。现有接口没有改动；调用者仍需主动采用补充接口。

第2条客户主张的待核分支由 `customerClaimSucceeds_undetermined_iff` 全称刻画；第9条款号契约覆盖包括零在内的全部自然数。第14条 `lawfulSourceDefense_all` 仅固定既有组合模型，先前不当获取与自主研发并存的法律效果仍待法学复核。第1—4条相关来源另按法名、待登记键、生效日、条和款验证定位；来源定位与事实输出分别检验。
