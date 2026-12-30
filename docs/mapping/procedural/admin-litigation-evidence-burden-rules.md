模块 CnLaw.Semantics.Procedural.AdministrativeLitigation.EvidenceBurdenRules，命名空间 CnLaw.Semantics.AdministrativeLitigation.EvidenceBurdenRules

## 行政诉讼法 · 自行收集禁止、延期与补充许可及原告证据不成立的后果

在行政诉讼中，被告已经在诉讼中自行向证人取证，是否因法院后来准许补充证据而变得合法？原告拿出证据但不被采信，被告原本的举证责任是否随之消失？

[《中华人民共和国行政诉讼法》](https://wb.flk.npc.gov.cn/flfg/PDF/23d1a3847d2440d88dda4ccc34f39ef2.pdf)（2017 年 6 月 27 日第二次修正，2017 年 7 月 1 日起施行）第 35、36、37 条同属证据收集与举证责任规则。本专题把这三条的法定条件分别建模，主模型见 [EvidenceBurdenRules.lean](../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/EvidenceBurdenRules.lean)。

| 对应定理 | 条文定位 | 模型规则与三态口径 |
| --- | --- | --- |
| `art35_self_collect_bar_expected` | 第 35 条 | 给出被告方自行收集禁止的五要件合取函数完整返回值等式，主体、诉讼过程、自行性、收集行为与保护对象均来自输入事实。 |
| `art35_self_collect_bar_established_iff` | 第 35 条 | 五项法定要件全部成立当且仅当禁止条件成立，五个输入均为已确立。 |
| `art35_self_collect_bar_negated_iff` | 第 35 条 | 五项法定要件中至少一项明确否定当且仅当禁止条件否定，其余未核条件不改变已否定的结果。 |
| `art36_deferral_expected_eq` | 第 36 条第 1 款 | 给出延期事由基础与延期许可两字段完整返回值等式，事由基础为已收集且有正当事由的合取。 |
| `art36_deferral_allowed_established_iff` | 第 36 条第 1 款 | 延期许可成立当且仅当延期事由基础已成立且法院准许已成立，三项条件缺一不可。 |
| `art36_deferral_allowed_negated_iff` | 第 36 条第 1 款 | 延期许可否定当且仅当已收集、正当事由或法院准许三项中至少一项明确否定。 |
| `art36_supplement_expected_eq` | 第 36 条第 2 款 | 给出补充事由与补充许可两字段完整返回值等式，原告提出或第三人提出按析取计算。 |
| `art36_supplement_allowed_established_iff` | 第 36 条第 2 款 | 补充许可成立当且仅当原告或第三人至少一方提出新理由或新证据且法院准许已成立。 |
| `art36_supplement_allowed_negated_iff` | 第 36 条第 2 款 | 补充许可否定当且仅当原告与第三人两边均未提出、新事由明确否定或法院准许明确否定。 |
| `art36_pending_permission_keeps_grounds_established` | 第 36 条第 2 款 | 若原告或第三人已提出新事由且新事由已成立、仅法院准许仍待核，则事由输出成立而许可输出保持待核。 |
| `art37_expected_eq` | 第 37 条 | 给出原告许可范围、原告证据成立与被告责任存续三字段完整返回值等式，三个分量各自独立计算。 |
| `art37_burden_remains_established_iff` | 第 37 条 | 被告未履行责任存续当且仅当被告责任基础已确立且被告尚未履行举证义务，不受原告证据字段影响。 |
| `art37_burden_remains_negated_iff` | 第 37 条 | 被告责任存续否定当且仅当被告责任基础明确否定或被告已履行举证义务，排除把该分量写成恒真常量。 |
| `art37_invalid_evidence_keeps_burden` | 第 37 条 | 原告已提供证据但证据明确不成立时，若被告责任基础在且未履行，原告证据项否定而被告责任项仍成立。 |
| `art37_unknown_evidence_keeps_burden_and_evidence_pending` | 第 37 条 | 原告证据成立性仍待核时，原告证据项保持待核而非否定，被告既有未履行责任项依然成立。 |

建模边界说明：主体归类、诉讼阶段、自行性、正当事由、法院准许、证据成立与被告举证基础及履行情况均作为外部核定事实输入三值状态。第 36 条允许被告向人民法院延期或补充提供证据，不构成第 35 条允许自行向原告、第三人或证人收集证据的例外。本专题不裁断证据证明力的个案心证、不建模法院依职权调查取证规则，也不判断未经准许补充证据的程序制裁后果。

模块另含 4 条法源定位钉住定理（锁定各模型的法号、版别、条号与款号元数据）和 4 个匿名边界算例；覆盖分片登记上述 15 项全称定理，覆盖第 35、36、37 条，均为首次登记这三条的语义覆盖分片，不改变该法其他专题已有登记。
