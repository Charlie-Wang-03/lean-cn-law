## 证券持有记录与结算风险基金

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery`，命名空间 `CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery`。

[《中华人民共和国证券法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html)（`cn_03_013`），2019-12-28 修订，2020-03-01 施行。 基金身份未确认时，存放及专项管理均待核。追偿只查行为，不要求已经追回款项。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 151.2 | `holderRecord` 机构确认持有事实和提供登记资料，分别核查行为及其依据。两项都做了，只有确认依据登记结算结果，仍只有确认一项符合要求。主体未核定时两项均未定。确认符合要求、资料已提供但提供依据待核时，只有提供项待核。 | `holder_record_status`、`holder_record_checks`、`holder_record_scope` |
| 155.1 | `fundCustody` 风险基金须存入指定银行的专门账户并实行专项管理。仅有专户不能补足银行未指定这一缺项。已存入指定银行专户时，即使未落实专项管理，存放仍符合要求。 | `settlement_fund_status`、`settlement_fund_controls`、`settlement_fund_scope` |
| 155.2 | `fundRecourse` 机构以基金赔偿后须向有关责任人追偿，即使存款银行未指定。赔偿已证、追偿待核时，义务成立，是否缺少追偿未定。否认赔偿却确认在该次赔偿后追偿，两项均退回核对。未赔偿也未追偿时，追偿义务未触发。 | `settlement_recourse_status`、`settlement_recourse_gap`、`settlement_recourse_conflict`、`settlement_recourse_after_payment` |
