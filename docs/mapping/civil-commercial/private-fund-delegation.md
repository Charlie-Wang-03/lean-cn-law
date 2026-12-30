## 私募基金管理人能委托哪些工作，关联交易须向谁提供信息？

模块 `CnLaw.Semantics.CivilCommercial.PrivateFunds.DelegationAndConflicts`，命名空间 `CnLaw.Semantics.PrivateFunds.DelegationAndConflicts`。

[私募投资基金监督管理条例](https://yn.mof.gov.cn/tongzhitonggao/202308/t20230801_3899647.htm)第27、28、53、54条，国务院令第762号，2023年7月3日公布，9月1日起施行。

| 条款 | 核验范围与边界 | 定理 |
| --- | --- | --- |
| 27 | 投资管理职责不得委托他人行使。委托其他机构提供证券投资建议须检查法定资格，即使具备资格仍不得代行管理职责。 | `delegation_iff` |
| 28(2) | 使用基金财产与本款主体交易，须履行合同决策程序，及时向投资者和托管人提供相关信息。仅向其中一方提供不足。 | `procedure_iff`、`recipients_separate` |
| 53 | 违反第27条时给出管理人和直接责任人员的法定罚款区间，分别为10万至100万元和3万至30万元。未确认直接责任身份时不输出个人区间。 | `fine_ranges`、`delegated_iff` |
| 54 | 须已从事关联交易且存在与该交易有关的第28条违反，适用同样的分主体罚款区间。单有管理制度缺失不推定已经交易；已确认交易及任一款违反时同步锁定管理人与直接责任人员两类区间及空值条件。 | `conflict_fines_eq`、`conflict_fines_iff`、`conflict_iff`、`conflict_fines_person_edges`、`no_transaction` |
| 法源定位 | 逐款核实行为和罚则。 | `provision_locations` |

金额按分表示。顾问资格、交易对象、第一款违反与本笔交易的关联、直接责任人员及时间效力另核。限投资者和托管人两项通知义务都适用的场景，不选择具体罚款，不判断其他处罚或竞合。

