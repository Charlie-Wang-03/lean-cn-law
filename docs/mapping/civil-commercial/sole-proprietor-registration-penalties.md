## 个人独资企业违法登记、使用名称与执照的责任如何区分？

模块 `CnLaw.Semantics.CivilCommercial.SoleProprietorship.RegistrationPenalties`，命名空间 `CnLaw.Semantics.SoleProprietorship.RegistrationPenalties`。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/SoleProprietorship/RegistrationPenalties.lean)

[《中华人民共和国个人独资企业法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html)（cn_03_014，1999-08-30通过，2000-01-01施行），见[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)。

| 法条 | 责任及边界 | 定理 |
| --- | --- | --- |
| 第33条 | 虚假文件或其他欺骗手段须与据此违法取得登记相结合。责令改正，罚款上限5000元。仅严重时并处吊销。 | `fraud_source`, `fraud_report`, `fraud_revocation` |
| 第34条 | 实际使用与登记不符的名称违反本法时，限期改正，罚款上限2000元。本条未给具体期限。 | `mismatch_source`, `mismatch_report`, `mismatch_fine` |
| 第35条 | 第1款的涂改、出租、转让任一成立，责令改正，没收违法所得，罚款上限3000元。严重时吊销。 | `misuse_source`, `misuse_report`, `misuse_confiscation`, `misuse_each_act` |
| 第35条 | 第2款伪造触发停业、没收违法所得和最高5000元罚款。构成犯罪另追刑责。3000.01元已超第1款上限，仍在第2款上限内。 | `forgery_source`, `forgery_report`, `forgery_crime`, `different_caps` |
| 第33条 | 本条责任清单未列刑责：犯罪事实取任意三态均不改变完整报告；专用规则与旧全参数接口的完整报告相等。 | `fraud_unused_crime`, `fraud_assess_equiv` |
| 第34条 | 本条责任清单未列严重情节吊销或刑责：这两项事实取任意三态均不改变完整报告；专用规则与旧全参数接口的完整报告相等。 | `mismatch_unused_conditions`, `mismatch_assess_equiv` |
| 第35条第1款 | 本款责任清单未列刑责：犯罪事实取任意三态均不改变完整报告；专用规则与旧全参数接口的完整报告相等。 | `misuse_unused_crime`, `misuse_assess_equiv` |
| 第35条第2款 | 本款责任清单未列严重情节吊销：严重性事实取任意三态均不改变完整报告；专用规则与旧全参数接口的完整报告相等。 | `forgery_unused_serious`, `forgery_assess_equiv` |
| 第33条及第35条第1款；通用评估器 | 对任意责任清单和输入，旧全参数接口等于逐项报告公式；要求严重性而未提供时，吊销输出为依据与待核的合取，清单未列吊销则为否定。 | `assess_full`, `missing_serious` |
| 第35条第2款；通用评估器 | 要求犯罪事实而未提供时，刑责输出为依据与待核的合取，清单未列刑责则为否定；两种附加事实已提供时，分别与依据合取，未列对应责任则为否定。两项定理对任意责任清单成立。 | `missing_crime`, `supplied_conditions` |

金额按分比较，含上限。罚款依据和拟罚额是否在上限内分别输出，零只参与数值比较。严重性或犯罪待核时，已确定的基础责任保留。强三值逻辑下，否定要件可排除合取，肯定选项可满足析取。各款独立核查，否定只排除该款依据。抽取主体补入的“个人”不增加适用条件。未处理其他规范竞合、处罚减免、具体罚额、违法所得计算或定罪。

四项完整报告等价定理 `fraud_unused_crime`、`mismatch_unused_conditions`、`misuse_unused_crime`、`forgery_unused_serious` 对所有输入和三态证明：清单未列相关责任时，该责任的附加事实参数不影响任何输出。这仅是各款报告范围，不能据此否定其他法律责任。通用评估器接口保留，固定清单的无关判断经定义化简消除。

本模型以前提适用本法为限，不独立判断主体适格或行为时的适用版本；第47条规定外商独资企业不适用本法。

内部两个可选事实参数分别记录严重性和犯罪：第33条及第35条第1款只提供严重性，第34条不提供附加事实，第35条第2款只提供犯罪事实。未提供而清单要求的事实按待核处理（`missing_serious`, `missing_crime`）；已提供的事实按对应责任读取（`supplied_conditions`）。`assess_full` 保证旧全参数评估公式不变，四个 `*_assess_equiv` 证明专用规则与旧接口对任意无关事实的完整报告相等。

`fraud_source`、`mismatch_source`、`misuse_source`、`forgery_source` 锁定各实际规则的法源身份、版别、条款、原文和以分表示的责任清单；配合各 `*_report` 全称定理，可追溯完整计算结果。
