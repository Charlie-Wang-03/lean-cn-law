## 证券公司业务准入、注册资本与变更核准

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessAccess`，命名空间 `CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessAccess`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`），2019-12-28 修订，2020-03-01 施行。 金额以分计。混合经营取较高下限是本模型的解释，未核实缴、审慎调整理由或个案许可效力。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 120.1 | `categories` / `businessAccess` 依原文列出八项，承销与保荐同属第四项。按所查项核准并持证才通过。第五项与既有融资融券模型同值，其核准不能替代其他项。 | `broker_category_order`、`broker_item_access` |
| 121.1 | `capitalFloor` 仅经营第1至3项中的业务，基准为5000万元。第4至8项按不同项号计数，1项为1亿元，2项以上含2项为5亿元。混合经营取适用下限的较高值。经纪加两笔融资融券仍为1亿元。缺少完整清单或清单为空时不选档。 | `broker_floor_missing`、`broker_portfolio_tiers`、`broker_duplicate_item` |
| 121.2 | `adjustment` 调整限额不得少于基准。低1分不满足，等于或高1分满足数额要求。缺金额或无法选档则待核。 | `broker_adjustment_pending`、`broker_adjustment_limit`、`broker_adjustment_cent` |
| 122 | `matters` / `changeReview` 变更业务范围、主要股东、实际控制人及合并、分立、停业、解散、破产逐项核准。增办融资融券确属范围变更且两问共用核准事实时，持证仍不能替代该核准。 | `firm_change_review`、`margin_expansion_gap`、`margin_expansion_access` |
| 122 | `combinedChange` 仅合查前三类变更，核准须对应本次变更。任一发生即触发，已获核准只消除缺项。公司身份未确认时不作公司专属判断。 | `broker_change_trigger`、`broker_change_outstanding`、`broker_change_gap_cases`、`broker_unverified_company` |
