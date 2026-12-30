## 《刑法》公司、企业人员背信与失职犯罪的双轨主体及量刑档位衔接（第165、166、168、169条）

《中华人民共和国刑法》（2023-12-29《中华人民共和国刑法修正案（十二）》修正，2024-03-01 施行，`cn_08_001`）。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf)收录现行有效版本，所用条文引句与仓库固定语料镜像逐字一致。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CorporateFiduciary`，命名空间 `CnLaw.Semantics.Criminal.GeneralProvisions.CorporateFiduciary`。

| 条款 | 事实与法律效果 | 证明 |
| --- | --- | --- |
| 165–169（共用幅度与阶梯） | 两档自由刑分别为三年以下有期徒刑或者拘役（上限 36 个整月）与三年以上七年以下有期徒刑（36 至 84 个整月，含本数）。第165、166条分别配置并处或单处罚金、并处罚金，第168、169条无罚金刑。基础门槛否定而加重门槛成立的自相矛盾事实记录统一保持未决或返回空档位。 | `custodialMonthBounds_edges`、`custodialMonthsWithinTier_iff`、`progressiveScale_edges_and_tier` |
| 165(1–2) | 第1款限国有公司、企业的董事、监事、高级管理人员，利用职务便利自己经营或为他人经营同类营业，按获取非法利益达数额巨大、特别巨大入罪并分档。第2款将主体扩展至其他公司、企业的董事、监事、高级管理人员，增设违反法律、行政法规规定要件，并以致使公司、企业利益遭受重大损失作为入罪门槛，同时规定依照前款的规定处罚。当非国有公司董监高为他人经营同类营业致使公司遭受重大损失、但本人未获取非法利益或未达数额巨大时，第2款入罪成立，而字面套用第1款获利刑档却无档可配；将损失与获利并列对齐至两档刑幅的解释或修法补正读法则恢复对全部已查明入罪案件的完整刑档覆盖。两候选解释在已查明案件域上构成严格语义分歧（对应刑法部门待复核清单第9项，[GitHub Issue #448](https://github.com/lean-cn-law/lean-cn-law/issues/448)）。 | `art165SoeConviction_iff`、`art165PrivateConviction_iff`、`art165_soe_vs_private_law_violation_asymmetry`、`art165_fail_closed_undetermined`、`art165_para2_conviction_without_literal_gain_tier`、`art165_lossOrGain_total_coverage_on_convicted`、`art165LiteralGainSentencing_iff`、`art165LossOrGainSentencing_edges`、`art165_candidates_disagree` |
| 166(1–2) | 第1款规制国有公司、企业、事业单位工作人员三类为亲友非法牟利行为，第（二）（三）项经刑法修正案（十二）将接受服务、提供服务及接受不合格服务与商品交易并列。第2款扩展至其他公司、企业工作人员（不含其他事业单位），要求违反法律、行政法规规定并致使公司、企业利益遭受重大损失。由于第166条入罪与两档量刑同口径锚定重大损失和特别重大损失，任何满足第2款入罪条件且特别重大损失是否成立已查明的案件，字面规则均可唯一确定刑档，与第165条第2款形成直接对照。 | `art166_private_conviction_iff`、`art166_amendment12_service_tunneling_covered`、`art166_para2_literal_sentencing_total_on_convicted` |
| 168(1–3) | 第1款与第2款限国有公司、企业和国有事业单位工作人员（刑法修正案（十二）未扩展至其他公司、企业），严重不负责任或滥用职权择一，造成单位破产或严重损失并致使国家利益遭受重大损失即入罪。第3款将徇私舞弊规定为依照第1款从重处罚的量刑情节，在仅达重大损失而未达特别重大损失时触发档内从重，不跨档升入三至七年有期徒刑。 | `art168Conviction_iff`、`art168_malpractice_vs_negligence_and_soe_boundary` |
| 169(1–2) | 第1款规制国有公司、企业或者其上级主管部门直接负责的主管人员，第2款扩展至其他公司、企业直接负责的主管人员（条文未另写违反法律、行政法规规定字样）。两款均以徇私舞弊作为必备入罪要件（区别于第168条第3款的量刑从重情节），低价折股或低价出售择一，并按重大损失、特别重大损失直接对应两档无罚金自由刑。 | `art169Conviction_iff`、`art169_malpractice_prerequisite_and_total_sentencing` |

模型每次仅核对同一行为人与同一组职务行为的三值要件及法定刑档位。数额巨大、特别巨大与重大损失、特别重大损失的具体追诉数额标准（如最高人民检察院、公安部经济犯罪立案追诉标准）、共同犯罪主从犯认定及自首立功等总则量刑情节由外部规范与个案证据另核。第165条第2款的两种量刑衔接读法均标记为待核验候选解释，供法学专家结合立法原意与司法实践复核定性。
