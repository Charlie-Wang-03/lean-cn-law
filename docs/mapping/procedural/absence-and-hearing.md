# 普通程序中的缺席与继续审理

模块 CnLaw.Semantics.Procedural.CivilProcedure.AbsenceAndHearing，命名空间 CnLaw.Semantics.Procedural.CivilProcedure.AbsenceAndHearing。

本专题依据最高人民法院《关于适用〈中华人民共和国民事诉讼法〉的解释》2022年第二次修正文本，第227、235、236、240、241条：[最高人民法院全文](https://www.court.gov.cn/zixun/xiangqing/353651.html)。2022年4月10日施行的修正见[修正决定](https://www.court.gov.cn/zixun/xiangqing/353731.html)。`cpl-spc-2022` 是待登记来源键，不是全国法律正式编号或逐条投影登记。

| 条款 | Lean 入口 | 作用与边界 |
|---|---|---|
| 227 | `notice`、`noticeDays`、`notice_spec`、`notice_negated_spec`、`noticeDays_spec`、`noticeDays_false_spec`、`noticeDays_none_spec`、`source_exact_1` | 当事人传票、列明的其他人员通知书、外地诉讼参与人的必要在途时间，分别判断。提前日数门槛为三日；起算、截止和有效送达另核，日数未知时结果待核。 |
| 235 | `representative`、`representative_spec`、`representative_negated_spec`、`source_exact_2` | 无民事行为能力当事人的法定代理人无正当理由拒不到庭时，分别给出原告方按撤诉处理路径、被告方缺席判决路径及必要时拘传权限。拘传不是必须；第234条特别情形和其他条件另核。 |
| 236 | `independentThird`、`absence_paths_spec`、`third_spec`、`third_negated_spec`、`source_exact_3` | 有独立请求权第三人满足两种缺席条件之一时，进入按撤诉处理路径；第238条可能允许不按撤诉处理。 |
| 240 | `nonIndependentThird`、`absence_paths_spec`、`third_spec`、`third_negated_spec`、`source_exact_4` | 无独立请求权第三人的该等缺席不影响审理；不判断其他障碍。 |
| 241 | `hearing`、`hearing_spec`、`hearing_negated_spec`、`source_exact_5` | 分别输出按期开庭、继续开庭及审理所列材料后的缺席判决许可；许可不等于必须判决或当事人自动胜诉。 |

事实状态分成立、不成立、待核；不成立只表示该入口所描述的条件不成立，不推断其他依据下的法律结果。各入口的 `_spec` 分别证明每个输出成立的完整条件，`source_exact_1` 至 `source_exact_5` 固定来源身份、版次、条号、位置和原文。条文以单自然段存储为段号 `1`，并不声称官方分款。两条缺席路径同时存在时并列保留，不推定先后。事实、正当理由、必要性、法院裁量和其他法源由外部依法认定；第238条裁量尚未作为独立规则完整合成。此稿仅对应指定版本，后续修废、时际适用和与主法衔接须复核。

各输出的否定充要定理与原有成立充要定理共同覆盖所有输入的三态：剩余情形为待核。合取中有一项不成立即可否定，即使另一项待核；两条缺席路径是析取，一条成立即可成立，即使另一条待核。具体检验包括法定代理人理由待核时原告路径待核、被告路径不成立；第三人拒不到庭理由待核但无许可退庭成立时仍成立。日数接口另证明不满足三日与未知输入的全称条件。
