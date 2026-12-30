## 涉彩礼纠纷中父母共同诉讼与返还裁量

模块 CnLaw.Semantics.CivilCommercial.Family.BridePriceReview，命名空间 CnLaw.Semantics.BridePriceReview

[《最高人民法院关于审理涉彩礼纠纷案件适用法律若干问题的规定》](https://www.court.gov.cn/zixun/xiangqing/423442.html)（法释〔2024〕1号，2023年11月13日通过，2024年2月1日起施行）第4至6条。适用版本依第7条另核。以下限一方已请求返还依习俗为结婚给付的彩礼，借婚姻索财另论。

| 条款 | 核验情形与边界 | 定理 |
| --- | --- | --- |
| 第4条第1、2款 | 婚约财产案逐人查明。实际给付的父母可与己方共同起诉，对方实际接收的父母可与己方共同应诉。给付事实已确认、接收事实待核时，仅接收侧资格待核。离婚案仅夫妻双方参加。共同诉讼资格不决定返还责任。事实确定时与原模型逐侧一致。 | `parent_roles_exact`、`parent_roles_agree`、`mapped_roles_exact` |
| 第5条第1款 | 已登记且共同生活，离婚时一般不支持。时间较短且数额过高才可以综合确定是否返还及比例。若时间较短、过高待核，两种路径都待核。若已知时间不短，即使过高待核也排除但书。 | `may_assess_exact`、`general_rule_exact` |
| 第6条第1款 | 未登记且共同生活，应当综合确定是否返还及比例。时间不短、数额不过高仍然如此。未登记而共同生活待核时，本条适用待核。 | `must_assess_exact` |
| 第5条第1款、第6条第1款 | 旧模型将两类综合确定归在一起，单凭该结果无法区分可以与应当。对确定事实逐一对照，保留旧模型在登记后对婚前给付导致生活困难的独立处理。 | `disposition_loses_modality`、`discretion_agrees` |
| 第5条第2款 | 认定过高时核对给付方所在地居民人均可支配收入、给付方家庭经济情况及当地习俗。未设收入倍数。 | `excess_inquiry_exact`、`mapped_factors_exact` |
| 第5条第1款、第6条第1款 | 两条均明列实际使用、嫁妆、共同生活、孕育、双方过错和当地习俗。仅前者另列彩礼数额。若共同事项均已考量，数额考量记录待核或明确缺失仅改变前者的明列事项核对结果。 | `mapped_factors_exact`、`registered_factors_exact`、`unregistered_factors_exact`、`amount_cannot_be_required_by_both` |
| 第4至6条 | 逐位置核对法源、版本和条款。父母资格依次引第4条第1、2款，返还审查引第5条第1款和第6条第1款，考量记录先引第5条第2款，再引第5条第1款和第6条第1款。各词项表沿用对应模型的引证顺序。 | `reading_provisions_exact` |

按阶段分别核对考量记录。查明没有孕育并已考虑也算考量。任一项明确未考虑即未全部考量，否则有待核项就保留待核。明列事项以外的因素仍可考虑。模型不据此推定数额过高或返还金额，也不排除[婚姻家庭编解释（一）第5条](https://www.court.gov.cn/zixun/xiangqing/282071.html)的其他事由。

### 原文与模型的对应

- 第4条第1款的 `joinderTerms` 将案由和两组共同诉讼资格对应到 `joinderElements`。`mapped_roles_exact` 核对 `parentRoles` 的第一项取给付事实、第二项取接收事实。第2款支撑离婚分支。
- 第5条第1款的 `registeredTerms` 对应 `registeredElements`。`review` 区分主句与但书，`coverage` 核对但书的七项考量。共同生活作为适用条件和作为考量事项分别记录。是否返还与具体比例均留待法院判断。
- 第5条第2款的 `excessTerms` 对应 `excessElements`，区分过高认定、综合考量义务及三项明列因素。`mapped_factors_exact` 核对两款各自的考量记录与 `coverage` 前两项输出一致。第6条第1款支撑未登记分支，另核六项。
