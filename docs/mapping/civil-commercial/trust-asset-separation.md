## 信托财产独立、委托人受益身份与跨财产抵销

[信托法（2001-04-28 通过，2001-10-01 施行）第15、16、18条](https://www.ssf.gov.cn/portal/zcfg/zcfg/webinfo/2008/06/1632636003839704.htm) · [源码](../../../CnLaw/Semantics/CivilCommercial/Trust/AssetSeparation.lean)

模块 `CnLaw/Semantics/CivilCommercial/Trust/AssetSeparation.lean`，命名空间 `CnLaw.Semantics.Trust.AssetSeparation`。

信托法第 15、16、18 条分别处理谁的遗产、谁的固有财产和谁的债权债务。第 15、16 条每次核单一信托。第 18 条核同一受托人拟抵销的一对债权债务，第 2 款分别查两项信托财产来源及委托人身份。第 17 条强制执行由同目录既有模块负责。

| 条款 | 模型及可检验结论 | 证明 |
|---|---|---|
| 15 | `succession` 输入法定事件和委托人受益地位。依次返回本事由终止、信托财产归入、共同受益人受益权依但书归入。 | `sole_estate`、`shared_estate`、`not_beneficiary`、`event_not_proved`、`separate_interests` |
| 16 | `segregationBreach` 核查全部或部分混入固有财产，`estateExclusion` 另核受托人终止时的遗产或清算财产排除。 | `segregation_exact`、`trustee_estate` |
| 18 | `ownDebtBar` 保留债权债务方向。`distinctSettlors` 用委托人身份判定跨财产抵销禁令。 | `private_debt`、`cross_debt`、`same_settlor`、`unknown_identity` |

委托人死亡已核实时，唯一受益人得到“是、是、否”，共同受益人得到“否、否、是”。身份未明则三项均待核。同一委托人设立两项信托，只凭信托不同不能触发第 18 条第 2 款，也不能据此允许抵销。身份重合时的竞合与其他终止事由另核。
