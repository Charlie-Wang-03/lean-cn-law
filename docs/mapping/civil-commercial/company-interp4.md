## 最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）：规则结构与旧条号衔接筛查

[《最高人民法院关于适用〈中华人民共和国公司法〉若干问题的规定（四）》](https://github.com/lexifina/china-law/blob/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）/)（2020 修正，法释〔2020〕18 号，2020-12-29 公布，2021-01-01 施行；原解释自 2017-09-01 施行，共 27 条，现行有效）固定公开镜像第 001–027 条。Lean 模型：[`CnLaw/Semantics/CivilCommercial/Company/InterpretationIV.lean`](../../../CnLaw/Semantics/CivilCommercial/Company/InterpretationIV.lean)，命名空间 `CnLaw.Semantics.CompanyLaw.InterpretationIV`。法源锚点使用 `.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）" "2021-01-01"`。

本模块只核验该司法解释新增或细化的诉讼与实体规则，不重复既有《公司法》条文模块的证明；与 `ResolutionRemedies.lean`、`ShareholderInspection.lean`、`EquityPreemption.lean`、`DerivativeSuit.lean` 及 `Basic.lean` 互补，不把本解释的规则等同于 2023 年修订《公司法》现行条号。司法解释尚无全国法律骨架编号，本批不创建 `data/semantic_coverage/*.json`，不伪造 `cn_` 编号，待接入骨架后另行补登。

| 条文 | 模型核验内容与公开定理 |
| --- | --- |
| 第 1 条 | 受理股东、董事、监事等确认决议无效或不成立的请求。`resolution_action_iff`。 |
| 第 2 条 | 撤销决议原告须在起诉时具有股东资格。`revocation_standing_iff`。 |
| 第 3 条 | 公司为被告、其他利害关系人可列为第三人、辩论终结前其他有资格者以相同请求参加可列为共同原告。`resolution_party_iff`、`resolution_co_plaintiff_iff`。 |
| 第 4 条 | 符合撤销要件原则支持，但仅有轻微程序瑕疵且无实质影响的除外。`revocation_supported_iff`、`revocation_minor_exception`。 |
| 第 5 条 | 五项决议不成立情形；第（一）项全体股东书面决定例外的阻断。枚举映射覆盖五项，`FormationGround` 的每个构造子均有原文绑定。`formation_ground_status_iff`、`formation_unformed_iff`、`written_unanimous_exception_blocks`、`formation_examples`。 |
| 第 6 条 | 决议被确认无效或撤销时，公司依据该决议与善意相对人形成的民事法律关系不受影响。`counterparty_protection_iff`。 |
| 第 7 条 | 起诉时股东资格受理规则；持股期间权益受损并请求持股期间材料的例外。`inspection_standing_iff`。 |
| 第 8 条 | 四项“不正当目的”情形；竞争业务的章程或全体股东约定例外；三年内先例以 `CnLaw.TimePeriod.Ymd` 与 `addYearsClamped? 3` 按公历年精确计算（先例披露日加三年为窗口末日，末日计入），无效日期、倒序日期或缺失日期保留未定。枚举映射覆盖四项。`prior_period_status_iff`、`improper_purpose_iff`、`three_year_boundary`、`improper_purpose_examples`。 |
| 第 9 条 | 章程、股东协议等实质性剥夺知情权不得作为拒绝查阅、复制的理由。`deprivation_defense_iff`。 |
| 第 10 条 | 支持请求的判决应明确时间、地点和材料名录；股东在场时可由负有保密义务的会计师、律师等辅助。`inspection_execution_iff`、`inspection_assistant_iff`。 |
| 第 11 条 | 股东或辅助查阅人员泄露商业秘密致公司合法利益受损的赔偿责任。`trade_secret_liability_iff`。 |
| 第 12 条 | 董事、高级管理人员未依法履职导致公司未制作或保存文件材料并致股东损失的民事赔偿责任。`document_duty_liability_iff`。 |
| 第 13 条 | 利润分配案件列公司为被告；同一分配方案的其他股东在辩论终结前申请参加应列为共同原告。`distribution_party_iff`。 |
| 第 14 条 | 有效具体分配方案决议、公司拒绝分配且无法执行抗辩不成立时支持按方案分配。`distribution_supported_iff`。 |
| 第 15 条 | 无具体分配方案原则驳回，但滥用股东权利导致不分配并致其他股东损失的例外。`abuse_distribution_exception_iff`、`distribution_dismissal_iff`、`distribution_exception_blocks_dismissal`。 |
| 第 16 条 | 自然人股东因继承变化不触发其他股东优先购买权，章程或全体股东另有约定除外。`inheritance_preemption_iff`。 |
| 第 17 条 | 对外转让书面或可确认通知、其他股东半数以上不同意且不购买视为同意、通知同等条件请求、同意后同等条件下优先购买及第 20 条放弃例外；半数以上按 `0 < 总人数 ∧ 不同意人数 ≤ 总人数 ∧ 总人数 ≤ 2 × 不同意人数` 精确整数交叉乘法；内部转让不触发同意与优先购买规则，通知缺失、人数矛盾或不同人数越界时视为同意保留未定。`half_or_more_boundaries`、`halfOrMore_iff`、`outsider_transfer_outcomes_iff`。 |
| 第 18 条 | 同等条件应考虑数量、价格、支付方式及期限等因素。`equal_conditions_iff`。 |
| 第 19 条 | 章程明确期间优先；章程未规定或不明确时依通知期间；通知期间短于 30 日或不明确时为 30 日。`exercise_window_spec`、`exercise_timely_iff`、`exercise_period_boundaries`。 |
| 第 20 条 | 其他股东主张优先购买后转让股东放弃的，优先购买主张不予支持（章程或全体股东约定除外），合理损失赔偿请求支持。`withdrawal_outcomes_iff`。 |
| 第 21 条 | 未征求同意或欺诈、恶意串通损害优先购买权的，按同等条件购买请求支持，但受 30 日及一年期限限制：30 日保持精确整日区间；一年以 `CnLaw.TimePeriod.Ymd` 与 `addYearsClamped? 1` 按公历年自登记日精确计算（末日计入，2月29日遇平年按2月28日）。一年是登记后的最长除斥上限，尚未办理变更登记的，一年期间尚未起算，不阻断主张；登记前已主张的按未超过一年处理；登记状态不明或登记日期缺失保留未定。仅请求确认合同或股权变动效力而未同时主张购买且确属侵害优先购买权情形的驳回，非因自身原因无法行使并请求赔偿的除外；受让人因优先购买无法实现合同目的可请求转让股东承担民事责任。`period_boundaries`、`withinOneYear_not_registered`、`withinOneYear_invalid_fail_closed`、`infringing_transfer_outcomes_iff`、`infringing_transfer_purchase_three_valued`、`infringing_transfer_status_only_expanded_iff`、`infringing_transfer_art21_review_examples`。 |
| 第 22 条 | 拍卖对外转让依相关法律、司法解释确定书面通知、通知、同等条件；依法设立产权交易场所转让国有股权可参照交易规则。`special_transfer_iff`。 |
| 第 23 条 | 监事会或不设监事会的监事对董事、高级管理人员起诉，董事会或执行董事对监事或他人起诉时，公司为原告及法定代表安排。`supervisory_action_role_iff`、`board_action_role_iff`。 |
| 第 24 条 | 符合条件股东依第 151 条第 2、3 款直接起诉应列公司为第三人；其他符合条件股东以相同请求申请参加列为共同原告。`derivative_party_iff`。 |
| 第 25 条 | 直接起诉案件胜诉利益归公司；股东请求被告直接向其承担民事责任不予支持。`derivative_proceeds_iff`。 |
| 第 26 条 | 直接起诉案件诉讼请求部分或全部获支持的，公司承担股东参加诉讼支付的合理费用。`derivative_cost_iff`。 |
| 第 27 条 | 文本所列时间适用范围：施行前已终审或适用审判监督程序再审的案件不适用。`temporal_application_iff`。 |
| 旧条号衔接 | 按 2023 年修订《公司法》生成骨架核对旧条/款位置存在性；枚举映射覆盖 11 类旧援引。`old_37p2_absent_2023`、`old_71p3_absent_2023`、`old_151p3_absent_2023`、`old_structurally_present_2023`、`old_citation_requires_review`、`old_citation_screen_examples`。纯逻辑辅助引理 `fact_or_established_iff`、`fact_not_established_iff`、`ofBool_established_iff`。 |

### 旧条号衔接与静态线索（仅待法学复核）

本规定仍援引 2018 年修正《公司法》旧条号，2023 年修订《公司法》（2024-07-01 施行）条号与款数已经重排。模型仅以 `CnLaw.Generated.CivilCommercial.CompanyLaw.Part001/Part002` 的条款结构骨架核验旧条/款编号位置是否存在：`old_37p2_absent_2023`、`old_71p3_absent_2023`、`old_151p3_absent_2023` 证明旧第 37 条第 2 款、第 71 条第 3 款、第 151 条第 3 款在 2023 骨架中不存在对应款；`old_structurally_present_2023` 列出旧第 22 条第 2 款、第 33 条、第 33 条第 2 款、第 71 条第 2 款、第 72 条、第 97 条、第 151 条第 1、2 款在骨架中仍有对应位置，但结构存在不等于实质规则延续。`oldCitationScreenBinding` 的第二项恒为真，明示所有旧援引均需实质衔接法学复核；本模块不把旧条号强行映射为新法条号，不认定本解释整体失效，也不把任何线索定性为 `legislativeDefect`、`interpretiveGap` 或 `constructiveLeave`。

`results/ji_static_audit/faults.jsonl` 的静态线索 `3084b4b96a36`（第 5 条第 1 款援引公司法第 37 条第 2 款）、`a294fe3e1211`（第 16 条第 1 款援引第 71 条第 3 款）、`cc145f503dd8`（第 18 条第 1 款援引第 71 条第 3 款）、`bb998dcd2637`（第 23 条第 2 款援引第 151 条第 3 款）在此仅列为待法学复核线索，不自行定性。其与 2023 年《公司法》及《公司法时间效力规定》（法释〔2024〕7 号）的衔接、是否需体系解释或司法解释清理，留待具备法学背景的维护者复核；本模块未登记新的正式条号映射。

### 合成回归与边界口径

模型固定其他事实，只改变一项条件进行合成回归：例如 `formation_examples` 对照未表决、表决情况不明、全体股东书面决定例外成立/不成立；`improper_purpose_examples` 对照竞争业务例外、通报信息可能损害、可能损害事实不明；`three_year_boundary` 对照跨闰年先例 2020-01-01 至请求日 2023-01-01（实际相隔 1096 日仍属期内）、2023-01-02 越界、无效日期及日期缺失；`exercise_period_boundaries` 对照通知期间 29/45 日、章程明确 10 日与期末第 30/45/10 日及次日；`period_boundaries` 对照 30/31 日、2020-01-01 登记至 2021-01-01（实际 366 日仍属期内）与 2021-01-02 越界、2020-02-29 登记遇平年按 2021-02-28、登记前主张、尚未登记、登记状态不明、无效日期及日期缺失。所有未核定事实以 `FactStatus` 三值保留，缺证不静默判为成立或不成立。

### 待法学复核与未建模边界

- 旧条号衔接、解释整体效力与 2023 年《公司法》及法释〔2024〕7 号的适用关系仅作结构筛查，均待法学复核。
- 第 8 条“三年内”与第 21 条“一年”已改用 `CnLaw.TimePeriod.Ymd` 与 `addYearsClamped? 3` / `addYearsClamped? 1` 精确计算公历年（彻底排除固定天数近似）；第 19 条 30 日与第 21 条 30 日保持精确 30 日整日区间比较；起算日是否另计提前一日、节假日顺延及实际收悉/知悉日由外部核定，不把日期模型当作具体案件终局裁判。
- 第 17 条“半数以上”按包含恰好半数的精确整数交叉乘法建模（`0 < 总人数 ∧ 不同意人数 ≤ 总人数 ∧ 总人数 ≤ 2 × 不同意人数`），该口径及“等”因素、轻微瑕疵、善意、不正当目的、合理费用、损害赔偿等实体判断均待个案证据与法学复核。
- 未建模：公司类型与股东资格的具体认定、送达与管辖、拍卖/产权交易具体规则、举证责任分配、执行程序、费用数额、其他司法解释或新《公司法》衔接条款。
- 定理文档统一标注“防误报；不作为缺陷入库；待法学复核”；`scan_deep_semantics_conflicts` 对本模块扫描为 0 条新条目。
