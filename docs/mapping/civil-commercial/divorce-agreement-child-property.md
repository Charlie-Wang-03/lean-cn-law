# 离婚协议给予子女共同财产：撤销与履行

模块 `CnLaw.Semantics.CivilCommercial.Family.DivorceAgreementChildProperty`，命名空间 `CnLaw.Semantics.Family.DivorceAgreementChildProperty`。

法源：[最高人民法院关于适用《中华人民共和国民法典》婚姻家庭编的解释（二）](https://www.court.gov.cn/zixun/xiangqing/452771.html)第20条第1—4款，法释〔2025〕1号，2024年11月25日通过，2025年2月1日施行；模型按公布原版，现行性及时间效力另核。语料键 `civil_code_family_interp2` 已在语料清单登记，七个入口使用该登记身份；这不表示已完成全国法律 NormVerify 整条核验。

| 入口 | 路径及主要条件 |
| --- | --- |
| `ordinaryRefusal` | 离婚后转移前请求撤销，另一方不同意：第1款通常不予支持。 |
| `parentPerformance`, `parentDamages` | 义务未履行，另一方分别请求继续履行、因无法履行赔偿损失；赔偿路径须查明不能履行。 |
| `childPerformance`, `childDamages` | 明确约定子女直接主张、义务未履行，子女分别请求继续履行或因不能履行赔偿；第3款参照民法典第522条第2款。 |
| `defectRevocation` | 离婚后有证据证明签订时欺诈、胁迫等并请求撤销；第4款独立路径。 |
| `divisionReferral` | 第4款条件下同时请求分割，依民法典第1087条处理，不计算份额。 |

每个入口的 `_established`、`_negated`、`_undetermined` 定理分别刻画三态；每个 `_source_exact` 绑定全部对应款原文及身份、日期和位置。`negated` 仅代表该条路径条件不成立，不能推论其他依据下无权或最终败诉；`undetermined` 保留未知。`agreement` 包含协议约定共同财产给予子女及解释适用的外部认定；证明评价、履行不能、损失责任、其他民事责任、诉讼时效与裁量须依法另行判断。同意不是必然支持撤销；第1款与第4款路径可并列，具体关系另作法学审查。第2款不依赖子女直接请求约定。模型不覆盖第522条或第1087条的全部规则，也不穷举其他责任。

## 定理与路径

| 路径 | 成立、否定、待核及原文绑定定理 | 含义 |
| --- | --- | --- |
| `ordinaryRefusal` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_source_exact` | 通常撤销请求不予支持的条件及例外 |
| `parentPerformance` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_source_exact` | 另一方请求继续履行的条件 |
| `parentDamages` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_source_exact` | 另一方请求不能履行损失赔偿的条件 |
| `childPerformance` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_source_exact` | 子女直接请求继续履行的条件 |
| `childDamages` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_source_exact` | 子女直接请求不能履行损失赔偿的条件 |
| `defectRevocation` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_source_exact` | 欺诈胁迫等情形下撤销请求的条件 |
| `divisionReferral` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_source_exact` | 同时请求分割时转介民法典的条件 |

各全称规格定理将真实公开入口与独立的三态规则绑定：全部要件成立则成立，任一要件被否定则该路径否定，其余待核。

- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_specification`
