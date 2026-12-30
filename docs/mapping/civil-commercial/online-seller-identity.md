## 网购页面写着自营，消费者可以向谁主张责任？

模块 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.OnlineSellerIdentity`，命名空间 `CnLaw.Semantics.OnlineSellerIdentity`。

[《最高人民法院关于审理网络消费纠纷案件适用法律若干问题的规定（一）》](https://www.court.gov.cn/zixun/xiangqing/348031.html)第4至7条、第11条，法释〔2022〕8号，2022年2月15日通过，3月15日起施行。`provision_locations` 核对六处条款位置。

对同一笔交易，分别查明行为人、损害及因果、消费者向谁提出了何种请求。各项判断只回答相应条款能否支持该请求或排除该抗辩。必要条件中有一项明确不成立即可排除该项依据，可选条件有一项成立即可满足该组条件。尚不能判断时保留待核。

各款词项按引文顺序列出，沿用对应规则的法源和解释，区分事实条件、请求、抗辩与裁判效果。第7条的“等情况”表示法院还可考虑其他因素。模型只接收法院对商业经营的综合认定，不为单项因素设门槛。与独立审核的规范数据逐条对照仍待完成。

| 条款 | 需要查明的事实与效果 | 证明 |
| --- | --- | --- |
| 第4条第1款 `directMapping` | 电商平台标记自营或实际自营，商品或服务损害消费者合法权益，支持向平台主张销售者或服务提供者责任。实际自营已查明时，标记待核也不影响结果。 | `direct_iff`、`direct_negated_iff`、`actual_suffices` |
| 第4条第2款 `appearanceMapping` | 平台未实际自营，但平台标识等足以误导消费者相信系平台自营，支持上述责任请求。缺少明示自营标记仍可能适用。本款未重述第一款的致损文字，仅判断责任身份，具体给付另核。 | `appearance_iff`、`appearance_negated_iff`、`unmarked_appearance` |
| 第5条 `rejectPaymentDefenceMapping` | 平台内经营者销售商品或提供服务时，其工作人员引导消费者使用平台提供方式以外的支付方式。消费者向该经营者主张销售者或服务提供者责任时，法院不支持其未经过平台支付的抗辩。 | `rejection_iff`、`rejection_negated_iff` |
| 第6条 `bothOperatorsMapping` | 注册开店者将账号和店铺均转给同一其他经营者，未依法公示主体信息变更，实际经营活动致损，支持向注册和实际经营者提出的赔偿请求。公示待核不能视为未公示。本条未确定连带关系或分担比例。 | `transfer_iff`、`transfer_negated_iff`、`disclosure_boundary` |
| 第7条 `secondHandMapping` | 消费者在二手商品网络交易平台购货受损，法院综合商品性质、来源、数量、价格、频率、其他销售渠道、收入等认定销售者从事商业经营，支持消费者依据消费者权益保护法主张经营者责任。经营性由法院综合判断。 | `second_hand_iff`、`second_hand_negated_iff` |
| 第11条 `staffBroadcastMapping` | 平台内经营者开直播间售货，其工作人员直播中因虚假宣传等致损，支持向该经营者提出的赔偿请求。另见[直播间运营者的标明义务](livestream-disclosure.md)。 | `broadcast_iff`、`broadcast_negated_iff` |

两种容易混淆的情形有不同结果。平台明确标记自营却未实际自营，标识足以误导且有相应致损和请求时，两款依据可以并存，见 `concurrent_grounds_iff`。同一店员引导站外付款，即使第5条已排除抗辩，直播行为是否致损仍可能待核，见 `payment_does_not_settle_harm`。

商品交易核对销售者责任请求，服务交易核对服务提供者责任请求。第4条第2款把平台表示是否达到法定误导程度交由外部认定。仅有商家截图，表示归属或误导效果尚不明时，保留待核。模型不单独裁断是否还须证明个别消费者实际相信，也不把外观归责当成第13条的实际自营事实。

## 促销商品致损与较高赔偿承诺

[最高人民法院关于审理网络消费纠纷案件适用法律若干问题的规定（一）](https://www.court.gov.cn/zixun/xiangqing/348031.html)（法释〔2022〕8号，2022年2月15日通过、3月1日公布、3月15日施行）第八、十条各一款。采用登记的司法解释法源 `online_consumer_interp1`，版本键为通过日期 `2022-02-15`，不是全国法律条号或全国法整条覆盖。该公布本的后续变化和具体案件时间适用仍须核查；[商务部法规库](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=93128)列为现行有效。

`promotionDefense` 的结果是该特定免责抗辩不予支持；奖品或赠品与免费抗辩、换购商品与换购抗辩须各自匹配，商品致损和赔偿请求分别核实。其余抗辩和最终赔偿责任不由模型决定。事实指向同一消费者、经营者、促销和商品；对应关系须由外部认定，不能把其他商品的事实拼入。`promiseRemedy` 要求平台内经营者销售或服务致损、其向消费者承诺、承诺标准高于相关法定标准及依承诺赔偿请求。比较和承诺归属独立待核；未证明高于不等于低于，亦不以主播或平台的独立承诺推定商家承诺。金额、承诺有效性及可比标准另审；其他请求依据不被排除。

`promotionAndPromise` 按上述顺序返回两项结果，输入互相独立；`promotionAndPromise_established` 和 `promotionAndPromise_negated` 给出每项全部成立与否定要件，`promotionAndPromise_pending` 和三态穷尽性刻画待核。`promotion_examples` 与 `promise_examples` 检验对应关系、未知因果及未知承诺、比较；`promotion_sources`、`promotion_source_exact_text`、`promotion_source_mismatches` 固定法源。模型仅演绎所列事实，具体司法判断须独立复核，不声称司法解释已完成 NormVerify 整条核验。
