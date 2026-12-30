## 劳动合同履行、解除与终止后的救济

模块 `CnLaw.Semantics.Social.LaborContract.PerformanceAndRemedies`，命名空间 `CnLaw.Semantics.Social.LaborContract.PerformanceAndRemedies`。

[《中华人民共和国劳动合同法》及修正决定](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html)（cn_06_018），2012-12-28 修正公布，2013-07-01 起施行。

同一劳动关系中，拒绝指令是否违约、能否解除、是否应付经济补偿和违法解除后的赔偿金须分别判断。下表只核对所列路径。事实分为成立、否定和待核。必要条件明确不成立即可否定该路径，其他证据不足且影响结果时保留待核。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 32 第1款 | 劳动者拒绝本单位管理人员违章指挥或强令冒险作业，任一情形成立即不视为违约。身份不符或不明待核。未获本款保护也不能反推违约。 | `exit_refusal_test` |
| 33 | 原单位变更名称、法定代表人、主要负责人或投资人，变更本身不影响履行。主体未确认、事项不明或在明列范围之外均待核。 | `exit_detail_effect` |
| 36 | 双方经协商同意同一解除方案即可解除。尚未实际解除也可取得许可。 | `exit_mutual_permission` |
| 44 第1、4项 | 约定期满仍有续延等障碍时，期满路径不成立。障碍由外部核定，另见第45条。单位被依法宣告破产仍独立构成终止事由。 | `exit_expiry_ground`、`exit_bankruptcy_independent` |
| 46 第1项 | 仅接第38条第1款第4项。复用 harmfulRules 判断制度违法及损害，还须劳动者据此实际解除并符合其余适用要求。 | `exit_worker_pay_test` |
| 46 第2项 | 双方协商一致且实际解除，单位提出才触发本项经济补偿。仅劳动者提出时本项不成立，提出方不明时待核。 | `exit_negotiated_pay_test`、`exit_initiator_difference` |
| 46 第3项 | 仅接第40条第2项。将 capability 与 employerNotice 的判断交给 capabilityAfterProtection，须排除医疗期和其他保护。单位据此实际解除及其余要求另核。 | `exit_capability_pay_test` |
| 46 第5项 | 固定期限合同因期满终止，单位维持或提高约定条件提出续订且劳动者不同意，才适用例外。单位降低条件时，即使拒绝事实不明，本项仍要求补偿。 | `exit_expiry_pay_test`、`exit_renewal_exception` |
| 48 | 单位违法解除或终止，劳动者请求但已不能履行，两段文字的条件同时成立。后段把不能履行列为独立赔偿事由，故此时只付赔偿金。请求且能履行时继续履行，未请求时应付赔偿金。已请求但履行可能性不明时，前段成立，后段和两项救济待核。 | `exit_clause_conditions`、`exit_clause_overlap`、`exit_remedy_split`、`exit_impossible_damages` |

第48条两段条件重合，不能据此认定可同时取得两项救济或存在立法缺陷。已有 ContinuedPerformance 模块核对可认定不能履行的依据，本模块分别输入实际认定结果与违法性。未计算经济补偿或赔偿金金额。

仅在另已核实医疗期保护是唯一期满障碍时，才可直接把 medicalBar 的判断传给 ending。某一解除路径不成立，不能单凭这一点认定第48条所需的违法性。

终止判断 ending 与期满补偿 expiryPay 共用 effectiveExpiry。破产宣告不参与期满判断。两项单方解除补偿只查表中选取的事由，未命中仍可另查其他依据。
