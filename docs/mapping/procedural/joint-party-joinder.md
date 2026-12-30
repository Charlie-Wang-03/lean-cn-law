# 必要共同诉讼漏列原告的追加与实体权利放弃

模块 `CnLaw.Semantics.Procedural.CivilProcedure.JointPartyJoinder`，命名空间 `CnLaw.Semantics.CivilProcedure.JointPartyJoinder`。

[最高人民法院关于适用《中华人民共和国民事诉讼法》的解释](https://www.court.gov.cn/zixun/xiangqing/353651.html)第73、74条均为单款。原解释法释〔2015〕5号，2015年2月4日施行；模型采用2022年第二次修正、[2022年4月10日施行](https://www.court.gov.cn/zixun/xiangqing/353731.html)的版本。适用时点、后续局部变更及特别规定须结合案件另核。法源身份沿用待登记键 `cpl-spc-2022`，不登记为全国法条覆盖。

[模型](../../../CnLaw/Semantics/Procedural/CivilProcedure/JointPartyJoinder.lean)针对同一名候选当事人，分别输出：漏列时依职权通知及当事人申请许可；已申请后的审查、理由不成立时驳回和理由成立时书面通知；实际追加时通知其他当事人；应追加原告明确放弃实体权利时不追加的许可；既拒绝参加又不放弃时仍追加、不参加不影响审理和依法判决。许可不是必须不追加。申请许可和依职权通知均以必要共同诉讼且未参加为本模型范围，审查仅需提出申请，不预断理由及其他适用条件。审理和判决输出仅表示该不参加不构成障碍，不保证实际判决或排除其他障碍。

事实由外部核定，成立、否定、待核三态保留。明确放弃和不放弃分别输入，不能因一项待核而推定另一项；其可能矛盾由外部证据核查，不在此模型排除。`components` 固定全部输出顺序与三态公式，`established_components` 与 `negated_components` 逐项给出成立及否定要件；`boundaries` 检查无申请仍有依职权通知、理由及放弃待核、放弃许可及拒绝参加仍追加。否定仅限该路径，不能推出其他路径不适用。第70条继承诉讼特殊场景及具体法律效果另核；不把民事诉讼法第55条诉讼行为承认等同实体权利放弃。模型是条文的形式化理解，非个案裁断或已经完成法学复核。

| 条款 | 核验内容 | 定理 |
|---|---|---|
| 第73、74条 | 九项三态输出及其成立、否定条件 | `components`、`established_components`、`negated_components` |
| 第73、74条 | 未申请、待核及放弃和拒绝参加的边界 | `boundaries` |
| 第73、74条 | 模型主法源、辅助法源与条号、版本和原文 | `source_identity`、`source_boundaries`、`quotation74`、`adjacent_sources` |
