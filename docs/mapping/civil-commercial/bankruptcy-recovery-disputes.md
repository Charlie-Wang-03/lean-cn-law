# 破产取回权：异议、未付费用与变价款

模块 `CnLaw.Semantics.CivilCommercial.Bankruptcy.RecoveryDisputes`，命名空间 `CnLaw.Semantics.Bankruptcy.RecoveryDisputes`。

[最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（二）第27—29条（上海高院转载的2020年修正文本）](https://www.hshfy.sh.cn/shfy/web/xxnr_yshj.jsp?pa=aaWQ9MTAyMDUwMjkwOCZ4aD0xJmxtZG09TE0xMjE0z&zd=)原为法释〔2013〕22号，2013年7月29日通过、2013年9月16日施行；依[法释〔2020〕18号修正决定所据修正文本](https://www.hshfy.sh.cn/shfy/web/xxnr_yshj.jsp?pa=aaWQ9MTAyMDUwMjkwOCZ4aD0xJmxtZG09TE0xMjE0z&zd=)，2020年12月23日修正，2021年1月1日起施行。模型固定语料版本 `2020-12-23`；个案时间适用及后续修废仍须核实。`bankruptcy_interp2` 是司法解释语料身份，不是全国法律法条登记或整条 NormVerify 覆盖。

| 规则 | 模型输出及边界 | 定理 |
| --- | --- | --- |
| 第27条第1款 | `admission`：第38条主张、管理人不认可、以债务人为被告起诉均查明时，应受理。受理并非实体胜诉。 | `combined_components` |
| 第27条第2款 | `documentObjection`：相关生效法律文书及依文书主张、以文书错误为由拒绝时，该拒绝理由不获支持。不排除其他拒绝理由。法院或仲裁机关文书均可，文书来源与生效性须查明。 | `documentObjection_source` |
| 第28条 | `unpaidFees`：取回请求、依法应付相关费用、未支付及基于未付拒绝分别查明时支持该拒绝。费用是否依法应付不是模型自行裁定，已付或未查明不推出取回必获支持。 | `unpaidFees_source` |
| 第29条 | `proceeds`：债务人占有、权属不清、难保管或严重贬损危险、及时变价、提存、针对价款的主张均须查明。两个危险是或关系；未提存不等于一般取回权消灭。 | `proceeds_source` |

`combined` 顺序是受理、文书错误拒绝不获支持、未付费用拒绝获支持、变价款取回获支持。四项针对不同请求或理由，可以并存，`combined_components` 全称固定每项成立的条件。`.negated` 仅表示本模型的充分条件未满足，不表示法院必然作出相反裁判；`.undetermined` 保留待核。费用种类为开放列举，未把金额或是否属于相关费用自动决定。文书来源（法院或仲裁）合并为经核实的相关生效文书事实，不推定任何来源成立。第26条逾期费用、第30—32条违法转让或灭失替代物、企业破产法第38条及第76条限制均非本模型裁断；相关事实及权利身份由外部核实。

## 输入事实、三态证明与法源边界

[《中华人民共和国企业破产法》第38条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)涉及法院受理破产申请后债务人占有的不属于债务人的财产，权利人可通过管理人取回，但本法另有规定的除外。第27条第1款的 `claim38` 表示**向管理人提出该条取回相关财产的主张**，不把权利最终成立或财产确属他人预设为已判定。第27条第2款的 `effectiveDocument` 与 `documentRelated` 共同表示人民法院或仲裁机关作出的相关生效法律文书；`claimUnderDocument` 是依据该文书请求取回所涉争议财产，不是请求取回文书。第28条的 `reclaimClaim` 指行使财产取回权。第29条的 `claimProceeds` 则指就已提存的变价款行使取回权；不能把上述请求对象混同。各输入对应的事实、主体及关联关系仍须依法查明。

`combined_components` 给出四项成立的输入充要条件。`combined_admission_negated`、`combined_document_negated`、`combined_fees_negated` 与 `combined_proceeds_input_conditions` 给出否定的输入充要条件；对应的 `combined_admission_undetermined`、`combined_document_undetermined`、`combined_fees_undetermined` 与 `combined_proceeds_input_conditions` 给出待核的输入充要条件。前三项：任一必要事实被否定则输出否定；无必要事实被否定且至少一项待核才输出待核。第29条除其余必要事实外，两项风险都否定才使风险条件否定；一项成立时另一项待核不妨碍风险条件成立；均不成立且至少一项待核时风险条件待核。任何其他必要事实已否定时，结果仍为否定。否定均只是不触发本模型路径。

第29条并列两种待复核的文义候选：`proceeds` 的“权属不清”共同修饰两类财产；`proceedsFirstOnly` 则仅修饰第一类。`proceedsFirstOnly_conditions` 全称刻画后一读法的三态，`proceeds_readings_same_source` 固定同一条文法源，`proceeds_interpretations_disagree` 使用多解释内核证明分歧：权属清楚、只有严重贬损危险且其他条件成立时，前者否定、后者成立。两者均非有权解释的认定；输出只针对变价款路径，不直接判断实体胜诉，仍须法学复核。原文版本见[2013年公布](https://www.court.gov.cn/fabu/xiangqing/5681.html)及[2020年修正文本](https://www.hshfy.sh.cn/shfy/web/xxnr_yshj.jsp?pa=aaWQ9MTAyMDUwMjkwOCZ4aD0xJmxtZG09TE0xMjE0z&zd=)；查询截至2026年12月28日，后续修废及具体案件时间适用未作穷尽核验。
