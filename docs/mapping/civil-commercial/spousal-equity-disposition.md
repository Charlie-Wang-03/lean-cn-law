# 夫妻共同出资股权的转让与离婚分割

模块 `CnLaw.Semantics.CivilCommercial.Family.SpousalEquityDisposition`，命名空间 `CnLaw.Semantics.Family.SpousalEquityDisposition`。

[最高人民法院关于适用《中华人民共和国民法典》婚姻家庭编的解释（二）](https://www.court.gov.cn/zixun/xiangqing/452771.html)（法释〔2025〕1号，2024年11月25日通过、2025年1月15日公布、2025年2月1日起施行），第九、十条均为单款。本模型以公布初版为准；跨时适用及后续变更须在具体案件中另核。

第九条针对共同财产出资、登记于转让人名下的有限责任公司股权：另一方以未经同意侵害共同财产利益为由请求确认转让合同无效，法院不予支持；有证据证明转让人与受让人恶意串通损害另一方合法权益的除外。例外被证明仅表示该不予支持规则的例外成立，不能单凭模型认定合同无效或推定受让人善意。证据、串通及损害均独立输入；待核状态不得当作否定。输出为该特定理由的不予支持及例外成立两项。

第十条针对夫妻共同财产投资有限责任公司且双方登记为股东：归属无约定或约定不明时，离婚一方请求按名册或章程所载出资额确定比例，不予支持；对共同财产分割请求依[民法典第1087条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)处理。模型分别输出这两项，明确约定时该特定规则不成立；约定待核且其他相关条件成立时，比例请求的该项结论待核；不计算比例，也不排除记载出资额作为事实被考虑。分割转介不以无约定为条件，是对第二分句作用范围的建模理解，须法学复核；第1087条的协议、判决原则及具体处理未在此建模。

本模型的事实状态分别为成立、否定、待核；各值须结合证据规则由外部核定。否定某项特定结论仅表示本模型的对应条件不成立，不代表相反实体结论。两组输入可独立适用，不假设同一交易或者相互排斥；与第六、七条的请求竞合另行审查。

法源身份使用司法解释的法源标识 `civil_code_family_interp2`；这不是全国法语义覆盖登记，也不代表第1087条已被本专题整条建模或 NormVerify 已完成。Lean 的 `combined_components` 与 `combined_negated_components` 对四项组合输出分别证明成立和否定的完整条件，并以 `combined_undetermined_components` 结合三值穷尽性刻画待核；另核验例外、约定待核及法源定位。具体法律判断、后续修订与跨时效力留待核验。

第十条第二分句另有承接前述“无约定或约定不明确”条件的候选理解；`divisionInherited` 与原 `divisionRule` 并列，`combinedReadings` 复用原 `combined` 入口并输出两组完整结果。`inherited_referral_states` 直接按输入事实刻画转介成立、否定和待核；`readings_agree_iff` 刻画两组完整输出一致的全部情形。其余范围事实与分割请求成立时，明确约定使原理解转介成立、承接理解否定；约定待核使前者成立、后者待核。`referral_interpretations_disagree` 给出分歧见证；这不认定立法缺陷，亦不否定第1087条通过其他依据适用。两种读法均须法学复核。

| 条款与证明 | 内容 | 定理 |
|---|---|---|
| [9、10](../../../CnLaw/Semantics/CivilCommercial/Family/SpousalEquityDisposition.lean#L157) | 四项组合输出的成立条件 | `combined_components` |
| [9、10](../../../CnLaw/Semantics/CivilCommercial/Family/SpousalEquityDisposition.lean#L176) | 四项组合输出的否定条件 | `combined_negated_components` |
| [10](../../../CnLaw/Semantics/CivilCommercial/Family/SpousalEquityDisposition.lean#L83) | 承接条件的转介三态 | `inherited_referral_states` |
| [10](../../../CnLaw/Semantics/CivilCommercial/Family/SpousalEquityDisposition.lean#L104) | 原转介理解的三态 | `original_referral_states` |
| [10](../../../CnLaw/Semantics/CivilCommercial/Family/SpousalEquityDisposition.lean#L121) | 两组完整输出相同的充要条件 | `readings_agree_iff` |
| [10](../../../CnLaw/Semantics/CivilCommercial/Family/SpousalEquityDisposition.lean#L149) | 候选解释分歧的具体见证 | `referral_interpretations_disagree` |
