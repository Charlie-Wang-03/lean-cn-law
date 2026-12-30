## 消费者权益保护法 · 交易场所、平台与宣传中的第三方责任

[市场监管总局公布的法律全文](https://www.samr.gov.cn/zt/ndzt/2019n/bjspjsqjxcjwljxyjsckpxc/zcfg/art/2023/art_5004b2b0f4154c76acfca499fe9c737a.html)（`cn_03_006`）与[第二次修正决定](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=5017)。2013 年 10 月 25 日修正，修正决定自 2014 年 3 月 15 日施行。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/Intermediaries.lean) 处理第43条、第44条第2款与第45条第2、3款；第44条第1款的一般网络交易模型、承诺履行与追偿及第44条五条规范记录的 NormVerify 词项映射/投影位于 [OnlinePlatformClaims.lean](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/OnlinePlatformClaims.lean)。两模块定理前缀均为 `CnLaw.Semantics.ConsumerIntermediaries`。

| 条款 | 核验问题及边界 | 公开定理 |
| --- | --- | --- |
| 第43条 | 在展销会、租赁柜台购物或接受服务，合法权益受损，可以向销售者或服务者索赔。展销会结束、柜台租期届满分别增加举办者、出租者，不取代原对象。 | `direct_claim_iff`、`extra_claims_iff`、`supplier_preserved` |
| 第43条末句 | 举办者和出租者分别核实本条所指赔偿与购物或接受服务的场所，再判断向销售者或服务者追偿的依据。 | `recourse_iff`、`fair_only` |
| 第44条第1款 | 消费者经网络交易平台购买商品或接受服务权益受损，可向销售者或服务者要求赔偿；平台不能提供真实名称、地址、有效联系方式三项中任一，须向消费者先行赔偿；平台作出更有利于消费者的承诺的，应当履行（承诺履行独立于权益损害与赔偿请求）；仅承诺内容明确覆盖本次赔偿时才另行构成平台赔偿请求；平台依据本款赔偿后，有权向销售者或服务者追偿。三项信息提供、权益损害、承诺存在与内容按同一笔交易分别核实。 | `online_supplier_claim_iff`、`online_platform_by_info_iff`、`online_platform_by_info_negated_iff`、`online_promise_performance_iff`、`online_promise_performance_not_compensation`、`online_platform_claim_iff`、`online_platform_claim_negated_iff`、`online_recourse_iff`、`online_recourse_negated_iff`、`online_missing_name_triggers`、`online_unknown_info_not_established`、`online_recourse_requires_basis` |
| 第44条第2款 | 销售者或服务者利用平台侵害消费者合法权益，平台明知或应知且未采取必要措施，平台与之承担连带责任。应知已确认而措施未查明时，在侵害已确认的前提下仍须待核。 | `platform_iff`、`platform_excluded_iff`、`measures_pending` |
| 第45条第2、3款 | 对关系消费者生命健康的商品或服务，分别核验广告经营者、发布者参与设计、制作、发布之一的虚假广告致损，以及社会团体、其他组织或个人在虚假广告或其他虚假宣传中向消费者推荐致损。连带责任相对方均为提供该商品或服务的经营者。 | `ad_iff`、`recommendation_iff`、`other_publicity`、`health_exclusion` |

一笔租赁柜台交易中，展销会结束不能替代柜台租期届满。租期届满时消费者可向出租者索赔，出租者仍须核实已就本笔作出相应赔偿才能主张本条追偿。仅有一笔付款时，其是否属于本条赔偿由外部核实，不能从自愿垫款直接推定。未设必须先向销售者请求的顺序。

如已排除虚假广告，仍可能因其他虚假宣传中的推荐致损而满足第45条第3款。每次核验同一宣传和受审查主体，损害与对应行为的因果关系分别取证。推荐主体、宣传属性、生命健康关联、平台认知及措施是否必要均由外部认定。未查明保留未定，排除仅限本条路径。未计算金额、分担或竞合，不判断第45条第1款。第44条第1款的一般网络交易模型与[直播平台信息提供与追偿](livestream-disclosure.md)所涉第44条第1款直播场景分别适用：直播模型仍按法释〔2022〕8号第12至14条处理直播间运营者信息与直播平台责任，本模型不改变其结论，亦不与之重复；两者均不处理资质审核、惩罚性赔偿与金额。未据此认定立法缺陷。
