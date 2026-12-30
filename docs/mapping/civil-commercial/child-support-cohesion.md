## 子女抚养费“请求基础—金额评估—既往欠款”三层跨模型衔接（`CnLaw/Semantics/CivilCommercial/Family/ChildSupportCohesion.lean`）

[官方全文（解释二）](https://www.court.gov.cn/zixun/xiangqing/452771.html) · [官方全文（解释一）](https://www.court.gov.cn/zixun/xiangqing/282071.html) · [解释二语料](../../../corpus/civil_code_family_interp2.md) · [解释一语料](../../../corpus/civil_code_family_interp1.md) · [民法典婚姻家庭编语料](../../../corpus/civil_code_family.md) · [形式化模型](../../../CnLaw/Semantics/CivilCommercial/Family/ChildSupportCohesion.lean)

模块 `CnLaw.Semantics.CivilCommercial.Family.ChildSupportCohesion`，命名空间 `CnLaw.Semantics.ChildSupportCohesion`。本模块桥接既有 `ChildSupport`（解释二第十六、十七条）、`ChildSupportRatio`（解释一第四十九条）与 `CustodySupportModification`（解释一第五十八条）三个语义模型，不创设新的法律判断，仅把各自输入要素组合为同一案件事实结构，证成“请求基础—金额评估—既往欠款”三层规则的边界与衔接。模块显式声明 `@[legal_model] def cohesionModel : LegalModel (CohesionCase → CohesionVerdict)`，主法源为解释二第十七条第一款，支撑法源为解释二第十七条第二款、第十六条第一款、解释一第四十九条第四款、第五十八条第一款；其 `expected` 按分量汇总既有三个模型的输出，`CohesionCase` 为组合输入要素、`CohesionVerdict` 为衔接结论汇总，均为绑定模型类型。全部 15 条公开定理通过纯 Lean 4.36.0 内核审计，金额以精确整数“分”（1 元 = 100 分）表达；未查明的收入、数额以 `Option Nat` 保持待核定，不静默归零。请求基础层的三态事实认定（解释一第四十一、四十三、五十等条）由既有 `Family.ChildSupportObligations` 模块独立承载，本桥接不重复刻画其 `FactStatus` 判定。

| 法条联动 | 三层边界与衔接结论 | 核心定理 |
|---|---|---|
| 解释二第十六条 ↔ 民法典第一千零六十七、一千零八十五条 | 已成年且能独立生活的子女不再产生新的法定抚养费请求；第 16 条但书路径不支持新请求 | `independent_adult_no_new_claim` |
| 解释一第四十九条 | 子女数大于零且收入基数或拟定数额尚未查明时返回待核定；待核定结论既不等于无子女义务，也不锁定一般比例内、一般比例外或特殊情况调整档位，未知事实不得被静默当作已支付或零额度 | `missing_data_does_not_fix_amount` |
| 解释二第十七条（既往欠款层） | 既往欠款以存在有效承诺为前提，不依赖第 58 条增加请求是否成立；`account = none` 仅表示无有效承诺，只有到期额与实付额均已查明才可构造 `Account` 并调用欠款分支，金额未知时保留待核、不得以 `none` 或 0 代替；无承诺不产生欠款余额，既有承诺存在到期欠款时余额独立存在 | `supported_increase_does_not_create_arrears`、`arrears_do_not_require_an_increase` |
| 解释一第五十八条（新增请求层） ↔ 解释二第十七条 | 获第 58 条支持则请求额严格高于原定额（反向不成立：无负担能力时差额为正仍不获支持）；该数值结论采用面向未来测算口径，条文与既有数值定理本身不确定起算时间；既往欠款余额为到期额减实付额，二者层次不同，新增差额不冲抵既往欠款、既往余额也不构成增加请求的前提 | `supported_increase_implies_positive_delta`、`arrears_and_increase_are_distinct` |
| 解释一第四十九条第三、四款 | 子女数大于零、存在特殊情况且两项数额查明时允许适当提高或降低比例；一般比例区间只是裁量参考，不是无条件刚性义务 | `special_circumstance_permits_adjustment`、`rigid_general_ratio_rule_fails` |
| 解释二第十七条第一、二款 | 未成年或不能独立生活的成年子女侧的既往欠款余额，在子女成年且能独立生活后余额不变、请求主体转为直接抚养方；既有到期债务不随成年或身份变化消灭；请求主体随子女身份三态确定 | `arrears_survive_adulthood`、`arrears_claimant_is_child_when_minor_or_dependent` |
| 解释二第十七条（余额守恒与续付） | 余额为正且实付额与余额之和等于到期额；实付达到或超过到期额即无余额；追加实付小于余额时等额减少，达到或超过余额后不再有欠款余额 | `arrears_balance_conserved`、`no_overpayment_iff`、`further_payment_reduces_balance` |
| 跨层整合算例 | 未成年子女场景：请求基础进入金额评估、一般比例核验通过、另一笔已到期承诺（`.otherPromise`）部分履行欠款由子女请求、第 58 条单项测算与既往余额分别核定；成年独立子女场景四分量齐备：`request = .noException`、`ratio = .withinGeneralRatio`、`arrears = some (.directCarer, 200000)`、`mod = .supported`（仅第 58 条单项条件测算，本案无新增请求基础，不得当作新增给付结论）；两场景的账户与原定额均系独立期间或另一笔承诺测试值，不与第 16 条原免付约定同期并存 | `cohesion_minor_integrated_concrete`、`cohesion_independent_adult_integrated_concrete` |

**典型算例与规范定性说明**：

- **比例非刚性反例**：月总收入 1,000,000 分（10,000 元）、单子女，拟定抚养费 350,000 分（3,500 元，约 35%）；无特殊情况时落在 20%–30% 一般比例之外，存在特殊情况时允许适当提高或降低。“超出一般比例”不等于依法不得给付，第 49 条第 2 款“一般可以”、“一般不得超过”系裁量指引而非强制刚性等式。
- **成年独立后欠款存续**：解释二第十七条第一款由未成年子女或不能独立生活的成年子女请求欠付抚养费；第二款规定子女已成年并能够独立生活的，由直接抚养子女一方请求另一方支付欠付费用。模型按此区分三态身份，成年独立子女本人不再主张既往抚养费，既往余额不消灭。
- **建模边界**：子女实际需要、双方负担能力、当地生活水平的个案酌定权重，以及“变更直接抚养关系是否当然结清变更前已产生的欠款”，现行条文未正面规定，保留为待核事实，模型不推定自动免除；直接抚养方垫付后向另一方追偿的债权性质及时效，亦不在本模型结论范围内。

