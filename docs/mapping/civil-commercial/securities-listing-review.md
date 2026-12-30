## 证券上市、终止复核与交易报告

模块 `CnLaw.Semantics.CivilCommercial.Securities.ListingReview`，命名空间 `CnLaw.Semantics.CivilCommercial.Securities.ListingReview`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`），2019-12-28 修订，2020-03-01 施行。

| 条款 | 判断及边界 | 定理 |
| --- | --- | --- |
| 45 | 实际交易中，计算机程序自动生成或自动下达指令，任一方式即触发义务。指令由人工生成并下达时，无论其余四项事实如何，本条三类违反均不成立。已向交易所报告，仍可能违反监管规定或影响系统安全、正常交易秩序。 | `program_report_trigger`、`program_independent_breaches`、`program_trigger_pending`、`program_manual_no_breaches` |
| 46(1)、47(1) | 一般上市申请要向交易所提出，经其依法审核同意，双方签订上市协议。三项齐备而上市条件待核时，手续齐备，合并判断仍待核。 | `exchange_listing_steps`、`exchange_listing_joint_test` |
| 46(2) | 政府债券另查国务院授权和获授权部门的决定。缺少授权，安排依据不成立，是否依该依据履行待核。 | `exchange_bond_authority` |
| 47(2) | 上市规则须对经营年限、财务状况、最低公开发行比例、公司治理和诚信记录提出要求。漏掉诚信记录即不齐备。“等”保留其他事项。 | `exchange_criteria_complete`、`exchange_criteria_missing` |
| 48(1)–(2) | 已上市且出现交易所规定的终止情形，交易所须按业务规则终止。即使事由待核，已经作出的终止决定仍触发及时公告和向国务院证券监督管理机构备案两项义务。 | `exchange_delist_basis`、`exchange_delist_notices`、`exchange_decision_without_confirmed_ground` |
| 49 | 不服交易所不予上市或终止上市决定，可申请复核。决定与异议须对应。拟申请机构并非该交易所设立时，申请权仍可成立，去向不符。 | `exchange_review_routes` |
| 61 | 证券交易场所、证券公司、证券登记结算机构、证券服务机构及其从业人员在证券交易中发现禁止交易行为，应及时向证券监督管理机构报告。主体未核实、范围外或同一对象兼报机构与自然人身份时，保留发现条件，义务及履行缺漏待核。 | `securities_reporter_status`、`securities_discovery_in_scope`、`securities_reporter_unconfirmed` |

例如，程序化交易者已向交易所报告，但交易影响了系统安全。若证券服务机构从业人员在交易中发现该禁止行为且未及时向监管机构报告，第45条的报告没有遗漏，第61条的报告仍有遗漏。两项报告的主体和接收方不同。

每项事实分为成立、否定、待核。矛盾证据先按该项待核处理。是否符合业务规则、是否属于禁止交易及报告或公告是否及时由外部核定。模型不设统一日数，不判断上市生效、复核结果或处罚。
