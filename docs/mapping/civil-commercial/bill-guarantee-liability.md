## 汇票保证责任、足额付款与清偿后的追索

[票据法（2004-08-28 修正施行）第49–52条](https://fgw.sh.gov.cn/ys-hqjrfw-1.3.4.1-h5/20240821/cbe7d44a0c99404eb958661c944fb235.html) · [源码](../../../CnLaw/Semantics/CivilCommercial/NegotiableInstruments/GuaranteeLiability.lean)

模块 `CnLaw/Semantics/CivilCommercial/NegotiableInstruments/GuaranteeLiability.lean`，命名空间 `CnLaw.Semantics.Bills.GuaranteeLiability`。

核对已按第 45–48 条确认保证行为的境内纸质汇票。票面补记及保证成立先由既有模块和外部证据核定。本专题不计算金额，不代替抗辩、时效或追索保全审查。

| 条款 | 可执行判断 | 证明 |
|---|---|---|
| 49 | `liability` 区分合法取得与形式欠缺导致债务无效的但书，不能仅由欠缺记载推定无效。 | `guarantee_iff`、`guarantee_pending` |
| 50 | `collection` 分列对外连带、到期未获付款时的请求权、该请求下的足额付款义务。 | `demand_iff`、`payment_iff`、`request_missing` |
| 51 | `joint` 在完整名册中寻找两名不同保证人，缺失名册保留待核。 | `joint_iff`、`joint_none_iff`、`duplicate_identity` |
| 52 | `reimbursement` 核对保证人已清偿及追索对象为被保证人或其前手。限持票人本有的追索权。 | `recourse_iff`、`not_paid` |

同一保证人的编号重复出现两次，不足以成立保证人之间的连带责任。合法取得且已排除但书时，即使名册中只有一名保证人，他仍与被保证人对外连带。到期未获付款已核定、请求待核时，三项输出依次为成立、成立、待核。
