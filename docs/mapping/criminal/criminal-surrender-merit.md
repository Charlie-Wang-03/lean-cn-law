## 《刑法》第67条第1款自首与第68条立功的成立边界

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十七条第一款、第六十八条；配套核对[《最高人民法院关于处理自首和立功具体应用法律若干问题的解释》](https://wb.flk.npc.gov.cn/sfjs/PDF/d8c117cba58444b2b6df1c7aee834017.pdf)（法释〔1998〕8号，1998-05-09 施行）与[《最高人民法院关于处理自首和立功若干具体问题的意见》](https://www.court.gov.cn/fabu/xiangqing/2484.html)（法发〔2010〕60号，2010-12-22 印发）。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderAndMerit` · 命名空间 `CnLaw.Semantics.CriminalSurrenderAndMerit` · 与既有 `CnLaw.Semantics.OtherOffenceDisclosure`（第六十七条第二、三款）互补，不重复。

| 条款 / 依据 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 刑法 67(1) 自首成立 | 自动投案与如实供述自己的罪行两项同时成立才成立一般自首；任一要件否定即不成立，缺证保留未定。 | `art67p1_surrender_iff`, `art67p1_missing_auto_surrender`, `art67p1_unknown_truthful` |
| 刑法 67(1) 从宽许可；1998 年解释 3；2010 年意见 8 | 自首成立时从轻、减轻许可成立；犯罪较轻另产生免除许可；均属“可以”，不解释为必须从宽。2010 年意见“一般应依法从轻、减轻”仅作辅助说明。 | `art67p1_leniency_iff`, `art67p1_leniency_missing_minor`, `art67p1_no_surrender_no_leniency` |
| 2010 年意见 1（形迹可疑路径） | 仅因形迹可疑被盘问、教育后主动交代，且未发现与犯罪有关物品的，视为自动投案；发现与犯罪有关物品的，该路径不能认定自动投案。 | `art67_suspicious_route_iff`, `art67_suspicious_items_defeat` |
| 1998 年解释第一条第（一）项；2010 年意见 1（亲友送案路径） | 经亲友规劝、陪同投案，或亲友报案/通知后送去投案的，视为自动投案；亲友捆绑送案，或亲友带领侦查人员抓捕时无拒捕的，不能认定自动投案；这两条路径均须如实供认犯罪事实，才可参照自首酌情从轻。三类事实分别记录，冲突输入不自动择一。 | `art67_relative_routes_iff`, `art67_relative_bound_delivery` |
| 1998 年解释第一条第（二）项；2010 年意见 2（主要犯罪事实） | 犯有数罪的，逐罪审查，只对如实供述的部分认定自首。模型不自动分罪。仅在多次实施同种罪行、投案后只交代部分事实时，才比较已交代与未交代部分的危害程度。如实交代的情节更重或数额更多，一般应认定为如实供述主要犯罪事实。情节轻重无法区分或数额相当，一般不认定。模型用非负整数表示可比的数额或危害，等权本身不足以认定。另按交代时间判断。自动投案时未交代主要犯罪事实，但在司法机关掌握这些事实前主动交代的，应认定为如实供述自己的罪行。 | `art67_main_facts_iff`, `art67_main_facts_edges` |
| 2010 年意见 2（身份情况） | 身份等情况与真实情况有差别但不影响定罪量刑的，认定为如实供述；自动投案后隐瞒真实身份等情况且影响定罪量刑的，不能认定为如实供述。 | `art67_identity_truthful_iff` |
| 1998 年解释第一条第（二）项（翻供） | 自动投案并如实供述后又翻供的，原则上不能认定自首；一审判决前又能如实供述的，应当认定自首。 | `art67_recantation_iff`, `art67_recantation_edges` |
| 1998 年解释第一条第（二）项（共同犯罪） | 共同犯罪人除如实供述本人罪行，还须供述所知的同案犯；主犯还须供述所知其他同案犯的共同犯罪事实，才认定自首。本人罪行及所知同案犯均已供述时，主犯身份未定而其他共同事实已供述则范围成立，未供述或待核则范围未定；其他输入还须综合判断。 | `art67_joint_principal_iff`, `art67_joint_nonprincipal_iff`, `art67_joint_unknown_principal` |
| 刑法 68；1998 年解释 5（一般立功） | 揭发他人犯罪行为经查证属实、提供重要线索得以侦破其他案件、阻止他人犯罪活动、协助司法机关抓捕其他犯罪嫌疑人、其他有利于国家和社会的突出表现，该入口只对外部输入的五类状态作析取，任一输入成立则局部输出成立；它不审查归属或来源，不能直接作为全案立功结论。 | `art68_merit_iff`, `art68_merit_edges` |
| 刑法 68；1998 年解释 7（重大立功） | 案件类重大表现（检举揭发重大犯罪、侦破重大案件重要线索、阻止重大犯罪、协助抓捕重大犯罪嫌疑人）须符合可能判处无期徒刑以上刑罚、案件在本省或全国有较大影响或其他案件标准之一；对国家和社会有其他重大贡献等非案件类表现不套用案件标准，单独成立即可认定重大立功。 | `art68_major_merit_iff`, `art68_major_merit_exact`, `art68_major_merit_negated_iff`, `art68_major_merit_edges`, `art68_other_major_contribution_independent` |
| 2010 年意见 4（线索来源与行为归属） | 犯罪分子通过非法手段、被羁押后会见中违反监管规定，或通过本意见所列职务渠道获取线索并检举揭发的，依第四部分审查排除；亲友为使其立功而向司法机关提供线索或协助抓捕，不能当然归为犯罪分子的立功表现。亲友合法向本人提供线索与亲友直接向机关实施行为须区分，本人是否实施立功行为及其他限制须另核；不得仅因线索来自亲友就否定。模型 `relativeProvided` 是外部核定的排除判断：所审行为纯由亲友实施且不存在可归属于本人的行为；不是亲友参与事实。成立时模型输出否定；三项均否仅表示本模型列出的限制未触及，不证明当然立功。 | `art68_merit_source_valid_iff`, `art68_merit_source_exclusion` |
| 2010 年意见 5（协助抓捕） | 按安排约至指定地点、当场指认辨认、带领侦查人员抓获、提供司法机关尚未掌握的其他案件犯罪嫌疑人联络方式或藏匿地址等行为之一，并使司法机关抓获其他犯罪嫌疑人的，属于协助抓捕；仅提供基本情况或犯罪前、犯罪中掌握的同案犯联络方式、藏匿地址的，不能认定。 | `art68_assist_arrest_iff`, `art68_assist_basic_info_only`, `art68_assist_no_capture` |
| 刑法 68 从宽许可 | 以外部输入的一般立功和重大要件状态计算许可，不检查归属或来源；一般立功成立时，从轻、减轻许可成立；重大立功成立时，减轻、免除许可成立；均属“可以”。 | `art68_leniency_iff`, `art68_leniency_missing_major`, `art68_no_merit_no_leniency` |

**未纳入本模块。** 刑法第六十七条第二、三款准自首与坦白（既有 `OtherOffenceDisclosure` 已覆盖）、第六十八条以外与自首立功相连的减刑假释裁量、2009 年职务犯罪特别意见（法发〔2009〕13号）、立功线索查证程序（2010 年意见 6）、证据材料审查（2010 年意见 7）、共同犯罪量刑平衡（2010 年意见 8 末段）、具体从宽幅度及个案裁量，以及“犯罪较轻”的实体标准均不在本模块定理范围内。

**适用说明。** 2010 年意见第八部分提出“一般应依法从轻、减轻处罚”，也列明可以不从宽处罚的情形。模块将这一指引与刑法第六十七条第一款的从宽许可分开说明，保留意见第二部分一般认定规则的例外空间。亲友规劝、陪同或送去投案见 1998 年解释第一条第（一）项，亲友带领侦查人员抓捕见 2010 年意见第一部分。模块区分这些情形，不据此认定法律缺陷。模块主法源为 `cn_08_001`（`2024-03-01`），司法解释法源使用 `.pending` 明示文号与施行/印发日期，不冒充全国法律骨架编号。

**原专题历史验证（本次修订未重跑）。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SurrenderAndMerit`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SurrenderAndMerit.lean --check-downstream`（抽样 24/24 与全量 48/48 个变异均被本模块定理或法源条号自检拦截，0 存活）；公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 原专题记录称引文核对自 `corpus/criminal_law_general.md`、最高人民法院官网 2010 年意见页面及 1998 年司法解释官方文本；本次未重新逐字核对全部历史引文，新增全国覆盖登记见 [`data/semantic_coverage/criminal-surrender-merit.json`](../../../data/semantic_coverage/criminal-surrender-merit.json)。

**行为归属投影与限制。** `MeritAttributionInput` 分别记录亲友直接行为、本人独立行为、外部核定的排除判断。`attribution_pending_all` 证明无论前两项为何，归属待核且其他限制已排除时结果未定；`assessed_merit_conduct_iff` 对单项表现组合来源限制。归属认定不能仅从亲友参与推得。既有 `art68Merit` 是独立的表现类型入口，调用者仍须对每项表现分别组合相应限制，不能把其输出单独作为完整立功认定。`art68Leniency` 同样只计算外部给定的状态。`legacy_merit_is_local` 展示旧入口即使在单项亲友排除成立时仍输出成立；`separate_conduct_preserves_personal` 展示亲友单项被排除时，另一项已核定的本人表现仍可成立；`concurrent_conduct_attribution_pending` 保留共同出现时归属待核。每项的事实和排除判断均须独立核定，本模块不自动裁断共同参与，也没有完整多项全案入口。
