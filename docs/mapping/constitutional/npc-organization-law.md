---

## 全国人民代表大会组织法中的临时会议召集、议案提出、罢免案与质询案、常委会组成人员辞职义务、闭会期间任免、年度工作报告义务、调查委员会、代表建议答复与人身特别保护

[《中华人民共和国全国人民代表大会组织法》](https://flk.npc.gov.cn/)（1982-12-10 通过，2021-03-11 修正，自 2021-03-12 施行，`cn_02_006`；官方来源：国家法律法规数据库，核对日期 2026-12-18）。固定镜像 `lexifina/china-law@8cfb75cf/法律/全国人民代表大会组织法` 所载条文与本专题引文一致。本专题涵盖第8条第2款（常务委员会认为必要或者有五分之一以上的代表提议可以临时召集全国人民代表大会会议）、第16条（法定机关向全国人民代表大会提出属于职权范围内的议案）、第17条（一个代表团或者三十名以上的代表联名提出属于职权范围内的议案）、第20条（主席团、三个以上的代表团或者十分之一以上的代表可以提出罢免案）、第21条（全国人民代表大会会议期间质询案的提出条件）、第23条第3款（常务委员会组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务及辞职义务）、第29条（向常务委员会提出属于职权范围内议案的主体）、第30条（常务委员会会议期间质询案的提出条件）、第31条（常务委员会在全国人民代表大会闭会期间根据国务院总理的提名决定国务院其他组成人员的任免，以及根据中央军事委员会主席的提名决定中央军事委员会其他组成人员的任免）、第33条（常务委员会在全国人民代表大会每次会议举行的时候必须向全国人民代表大会提出工作报告）、第41条（全国人民代表大会或者全国人民代表大会常务委员会可以组织对于特定问题的调查委员会）、第46条第2款（对代表提出的建议、批评和意见，有关机关、组织应当与代表联系沟通，充分听取意见，介绍有关情况，认真研究办理，及时予以答复）、第49条第1款（代表非经主席团许可或者闭会期间非经常务委员会许可，不受逮捕或者刑事审判）与第49条第2款（代表因现行犯被拘留，执行拘留的公安机关应当立即向主席团或者常务委员会报告）。第34条第3款专门委员会审议法律案不得越期继续审议的规定已由本仓既有专题（`CnLaw/Semantics/Constitutional/PublicOffice/Assembly.lean` 的 `SpecialCommittee.no_carry_over`）覆盖，本专题不重复纳入；第1条至第7条、第10条至第15条、第18条至第19条、第22条、第24条至第28条、第32条、第34条、第35条至第40条、第43条至第45条、第47条至第48条不在本专题范围。第9条、第42条见下文换届专题。

模块与命名空间均为 `CnLaw.Semantics.Constitutional.NPCOrganization.OrganizationLaw`，覆盖记录见 [npc-organization-law.json](../../../data/semantic_coverage/npc-organization-law.json)。

| 条款 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| 8 | 第8条第2款：`standingCommitteeDeemsNecessary` 为全国人民代表大会常务委员会认为必要、`oneFifthOrMoreDeputiesPropose` 为有五分之一以上的全国人民代表大会代表提议（均以 `FactStatus` 表示）。任一方成立的，可以临时召集全国人民代表大会会议的状态成立；两方均明确否定的，状态否定；均未成立而有未定的，按强 Kleene 格为未定（析取模型）。常务委员会是否认为必要以及代表提议人数是否达到五分之一以上由适用者核实后作为外部事实提供；第8条第1款每届任期五年以及会议每年举行一次、由常务委员会召集的常规会议不在模型范围。 | `art8_iff`, `art8_negated_iff`, `art8_undetermined_iff`, `art8_boundaries`, `art8_unknown_boundaries` |
| 16 | 提案主体属于全国人民代表大会主席团、全国人民代表大会常务委员会、全国人民代表大会各专门委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院之一（`statutoryNPCOrganProposer`）且议案属于全国人民代表大会职权范围（`withinNPCAuthority`）的，该法定机关可以向全国人民代表大会提出议案的状态成立；任一要件否定的，状态否定；要件未定的，状态未定。提案主体是否属于列举机关之一以及议案是否属于职权范围由适用者核实后作为外部事实提供；列入会议议程等程序不在模型范围；第34条第3款已有既有专题，不重复。 | `art16_iff`, `art16_negated_iff`, `art16_undetermined_iff`, `art16_boundaries`, `art16_unknown_boundaries` |
| 17 | 提案主体为一个代表团或者三十名以上的代表联名（`delegationOrJointDeputiesProposer`）且议案属于全国人民代表大会职权范围（`withinNPCAuthority`）的，该代表团或者代表联名可以向全国人民代表大会提出议案的状态成立；任一要件否定的，状态否定；要件未定的，状态未定。是否为“一个代表团或者三十名以上的代表联名”（含联名人数计算）以及议案是否属于职权范围由适用者核实后作为外部事实提供；列入会议议程等程序不在模型范围。 | `art17_iff`, `art17_negated_iff`, `art17_undetermined_iff`, `art17_boundaries`, `art17_unknown_boundaries` |
| 20 | 主席团（`presidiumProposes`）、三个以上的代表团（`threeOrMoreDelegationsPropose`）或者十分之一以上的代表（`oneTenthOrMoreDeputiesPropose`）中任一方成立的，可以提出罢免案的状态成立；三方均明确否定的，状态否定；均未成立而有未定的，按强 Kleene 格为未定（析取模型）。可提出罢免案的对象范围以及数量计算由适用者核实；“由主席团提请大会审议”的程序不在模型范围。 | `art20_iff`, `art20_negated_iff`, `art20_undetermined_iff`, `art20_boundaries`, `art20_unknown_boundaries` |
| 21 | 在全国人民代表大会会议期间（`duringNPCSession`）、由一个代表团或者三十名以上代表联名（`delegationOrThirtyPlusDeputies`）、书面提出（`inWriting`）且质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院（`addresseeWithinStatutoryList`）四项均成立的，可以书面提出质询案的状态成立；任一项否定的，状态否定；均未否定而有未定的，按强 Kleene 格为未定。是否处于会议期间、联名人数、是否书面以及对象是否在列举范围内由适用者核实后作为外部事实提供；质询案内容要求与答复程序不在模型范围；常务委员会会议期间的质询案另设第30条模型。 | `art21_iff`, `art21_negated_iff`, `art21_undetermined_iff`, `art21_boundaries`, `art21_unknown_boundaries` |
| 23 | 第23条第3款：常务委员会组成人员担任国家行政机关、监察机关、审判机关和检察机关职务（`holdsProhibitedOffice`）时，向常务委员会辞去常务委员会职务的义务（`dutyApplies`）成立；义务成立而未辞去常务委员会的职务（`resignedFromStandingCommittee` 明确否定）的，违反（`violated`）成立；义务成立而是否辞职未定时未定。辞职是否已提出及程序、兼任职务的认定由适用者核实；第23条第1款、第2款常委会的组成与产生不在模型范围。 | `art23_resignation_duty_iff`, `art23_resignation_duty_negated_iff`, `art23_resignation_duty_undetermined_iff`, `art23_resignation_violation_iff`, `art23_resignation_violation_negated_iff`, `art23_resignation_violation_undetermined_iff`, `art23_resignation_boundaries`, `art23_resignation_unknown_boundaries` |
| 29 | 提案主体属于委员长会议、全国人民代表大会各专门委员会、国务院、中央军事委员会、国家监察委员会、最高人民法院、最高人民检察院或者常务委员会组成人员十人以上联名之一（`statutorySCProposer`）且议案属于常务委员会职权范围（`withinSCAuthority`）的，可以向常务委员会提出议案的状态成立；任一要件否定的，状态否定；要件未定的，状态未定。主体范围、联名人数计算以及职权范围由适用者核实后作为外部事实提供；常务委员会审议议案的日程与表决程序不在模型范围。 | `art29_iff`, `art29_negated_iff`, `art29_undetermined_iff`, `art29_boundaries`, `art29_unknown_boundaries` |
| 30 | 在常务委员会会议期间（`duringSCMeeting`）、常务委员会组成人员十人以上联名（`tenOrMoreSCMembersJointly`）、书面提出（`inWriting`）且质询对象属于国务院以及国务院各部门、国家监察委员会、最高人民法院、最高人民检察院（`addresseeWithinStatutoryList`）四项均成立的，可以书面提出质询案的状态成立；任一项否定的，状态否定；均未否定而有未定的，按强 Kleene 格为未定。是否处于会议期间、联名人数、是否书面以及对象是否在列举范围内由适用者核实后作为外部事实提供；内容要求与答复程序不在模型范围；全国人民代表大会会议期间的质询案另设第21条模型。 | `art30_iff`, `art30_negated_iff`, `art30_undetermined_iff`, `art30_boundaries`, `art30_unknown_boundaries` |
| 31 | 第31条前半句：在全国人民代表大会闭会期间（`duringNPCRecess`）并且根据国务院总理的提名（`nominatedByPremier`）两项均成立的，常务委员会可以决定国务院其他组成人员任免的状态成立；任一要件否定的，状态否定；要件未定的，状态未定。第31条后半句：在全国人民代表大会闭会期间（`duringNPCRecess`）并且根据中央军事委员会主席的提名（`nominatedByCMCChair`）两项均成立的，常务委员会可以决定中央军事委员会其他组成人员任免的状态成立；任一要件否定的，状态否定；要件未定的，状态未定。是否处于闭会期间与是否根据提名由适用者核实；“其他组成人员”范围及决定任免程序不在模型范围。 | `art31_state_council_iff`, `art31_state_council_negated_iff`, `art31_state_council_undetermined_iff`, `art31_state_council_boundaries`, `art31_state_council_unknown_boundaries`, `art31_cmc_iff`, `art31_cmc_negated_iff`, `art31_cmc_undetermined_iff`, `art31_cmc_boundaries`, `art31_cmc_unknown_boundaries` |
| 33 | 全国人民代表大会每次会议举行（`npcSessionHeld`）时，常务委员会向全国人民代表大会提出工作报告的义务（`dutyApplies`）成立；义务成立而未提出工作报告（`workReportSubmitted` 明确否定）的，违反（`violated`）成立；义务成立而是否提出未定时未定。会议是否举行与工作报告是否提出由适用者核实；工作报告的形式、内容与审议程序不在模型范围。 | `art33_duty_iff`, `art33_duty_negated_iff`, `art33_duty_undetermined_iff`, `art33_violation_iff`, `art33_violation_negated_iff`, `art33_violation_undetermined_iff`, `art33_boundaries`, `art33_unknown_boundaries` |
| 41 | 全国人民代表大会决定组织（`npcDecidesToOrganize`）或者全国人民代表大会常务委员会决定组织（`npcscDecidesToOrganize`）中任一方成立的，组织对于特定问题的调查委员会的状态成立；两方均明确否定的，状态否定；均未成立而有未定的，按强 Kleene 格为未定（析取模型）。是否作出组织决定以及“特定问题”的认定由适用者核实；调查委员会的组织、工作以及向全国人民代表大会会议提出调查报告等程序不在模型范围。 | `art41_iff`, `art41_negated_iff`, `art41_undetermined_iff`, `art41_boundaries`, `art41_unknown_boundaries` |
| 46 | 第46条第2款：全国人民代表大会代表提出建议、批评和意见（`suggestionSubmitted`）时，有关机关、组织与代表联系沟通、充分听取意见、介绍有关情况、认真研究办理并及时予以答复的义务（`dutyApplies`）成立；义务成立而未与代表联系沟通或者未认真研究办理并答复（`contactedAndHandled` 明确否定）的，违反（`violated`）成立；义务成立而是否办理答复未定时未定。各项要求合并为一个外部事实；第46条第1款分办程序以及第46条第3款督促检查、年度报告与公开不在模型范围。 | `art46_duty_iff`, `art46_duty_negated_iff`, `art46_duty_undetermined_iff`, `art46_violation_iff`, `art46_violation_negated_iff`, `art46_violation_undetermined_iff`, `art46_boundaries`, `art46_unknown_boundaries` |
| 49 | 第49条第1款：全国人民代表大会会议期间（`duringNPCSession`）经全国人民代表大会主席团许可（`presidiumPermits`），或者闭会期间（`duringNPCSession` 明确否定）经全国人民代表大会常务委员会许可（`standingCommitteePermits`）的，对代表逮捕或者刑事审判的许可要件成立；会议期间未经主席团许可（即使经常务委员会许可），或者闭会期间未经常务委员会许可（即使经主席团许可）的，许可要件否定；许可情况未核定的按强 Kleene 格为未定。是否处于会议期间以及是否许可由适用者核实；代表身份、逮捕或者刑事审判的具体情形以及许可程序不在模型范围。 | `art49_permission_iff`, `art49_permission_negated_iff`, `art49_permission_undetermined_iff`, `art49_permission_boundaries`, `art49_permission_unknown_boundaries` |
| 49 | 第49条第2款：全国人民代表大会代表因为现行犯被拘留（`detainedAsFlagrantOffender`）时，执行拘留的公安机关立即向全国人民代表大会主席团或者全国人民代表大会常务委员会报告的义务（`dutyApplies`）成立；义务成立而未立即报告（`reportedImmediately` 明确否定）的，违反（`violated`）成立；义务成立而是否立即报告未定时未定。是否“立即”以及向主席团或者常务委员会报告合并为一个外部事实。 | `art49_detention_report_duty_iff`, `art49_detention_report_duty_negated_iff`, `art49_detention_report_duty_undetermined_iff`, `art49_detention_report_violation_iff`, `art49_detention_report_violation_negated_iff`, `art49_detention_report_violation_undetermined_iff`, `art49_detention_report_boundaries`, `art49_detention_report_unknown_boundaries` |

本专题的资格与状态模型按条文列举的要件与择一结构建模：第16条、第17条、第29条、第31条两款为合取模型；第8条第2款、第20条、第41条为析取模型；第21条、第30条为四项要件的合取模型；第49条第1款为“会议期间经主席团许可，或者闭会期间经常务委员会许可”的条件分支模型，以强 Kleene 三态运算刻画“许可机关随会议状态切换”的结构。第23条第3款、第33条、第46条第2款、第49条第2款为义务—违反模型，将禁止兼任、年度工作报告、代表建议答复与现行犯拘留报告的作为义务以“义务是否发生”的外部事实触发，义务成立而要求明确否定即违反成立。

三态取值说明：明确确认（是）为 `.established`，明确否定（否）为 `.negated`，未核实为 `.undetermined`。强 Kleene 逻辑下，合取模型中出现明确否定即为否定，未定只保留在无明确否定而仍有未核实项的格子；析取模型中任一方明确成立即成立，两方（或三方）均明确否定才否定，未定只保留在均未成立而仍有未核实项的格子；义务模型以 `dutyApplies` 与 `violated = dutyApplies.and (要求.not)` 定义，违反成立当且仅当义务发生且要求明确否定。第49条第1款的许可要件模型以 `(duringNPCSession.and presidiumPermits).or (duringNPCSession.not.and standingCommitteePermits)` 定义，其充分必要条件由 `art49_permission_iff`、`art49_permission_negated_iff`、`art49_permission_undetermined_iff` 逐态锁定，边界与未知边界由 `art49_permission_boundaries`、`art49_permission_unknown_boundaries` 逐格验证。

条文抽取结果与模型的独立对照、法学复核均待开展。

## 换届名单已经公布，代表任期就开始了吗？

[《中华人民共和国全国人民代表大会组织法》第9、42条](https://www.12371.cn/2021/03/12/ARTI1615516027738812.shtml)经[2021年3月11日修改决定](https://www.12371.cn/2021/03/12/ARTI1615516751151842.shtml)修正，[主席令第七十三号](https://www.12371.cn/2021/03/11/ARTI1615472937899148.shtml)载明次日施行。模块 `CnLaw.Semantics.Constitutional.NPCOrganization.Credentials` 使用 `cn_02_006` 的 2021-03-11 版及同一覆盖分片。

假设常委会在首次会议开会当天较早时公布名单。第9条的“前”可以满足，第42条的本届任期尚未开始。若恰在开会时公布，就不满足“前”。仅知同日而顺序不明时保留待核。若常委会公布名单的日期早于开会日期，即使两天都没有日内时刻记录，也能判定公布及时，公布时新届任期尚未开始。跨条定理 `timely_notice_precedes_term` 只在第42条登记。

| 条款 | 卷宗核对与边界 | 定理 |
| --- | --- | --- |
| 第9条第1款 | 选出后由代表资格审查委员会审查，时点相等不通过。 | `review_after_iff` |
| 第9条第2款 | 常委会依报告对同一人确认资格或确定当选无效。两种记录均肯定或均否定均不支持唯一决定。报告依据未核不能补作否定。名单另核发布机关和时序。 | `resolve_iff`、`decision_complete`、`individual_invalidity_iff`、`missing_report_pending`、`publication_iff`、`same_day_publication_iff` |
| 第9条第3款 | 补选取本次卷宗，沿用审查、报告及决定，补选公布期限留待核实。 | `by_election_confirmation_iff`、`by_election_deadline_open` |
| 第42条第1款 | 从本届首次会议起算，分别以下届首次会议和公历五周年为不含的止点。下届时间缺失或倒置时会议止点待核。 | `in_term_iff`、`meeting_end_iff`、`meeting_missing_complete`、`meeting_unverified_complete`、`anniversary_end_iff`、`early_transition_diverges` |
| 第9条第2款、第42条第1款 | 常委会按时公布换届名单时，新届任期在两种止点下都尚未开始。无需已知下届开会时点。 | `timely_notice_precedes_term` |
| 第42条第1款 | 任期判断引用2021年修正版第42条第1款完整法源，节录投影与其条款位置一致；该绑定不替代独立核验原文和版本。 | `term_source_binding` |
| 第42条第1款 | 对任意查询及五周年计算未知的原因，周年止点为待核时仍检查起点：查询在本届首次会议前则结果为否，否则按起点判据与待核的三态合取计算。 | `anniversary_unknown_complete` |

公历候选按对应日同一日内位置计算，无对应日取月末，不顺延。两种止点可因提前或推迟开会而分歧，模型不选择优先口径。届期不能单独证明个人在任，也不倒推补选代表从本届首次会议起履职。报告内容、资格实质、救济与瑕疵后果均未判断。第42条的任期模型引用完整原文。抽取记录 `i_68` 缺末尾句号，仅投影使用止于“为止”的节录。

复现预检与正式定向核验可在仓库根目录运行以下命令。

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_02_006 --articles 9 42 --file CnLaw/Semantics/Constitutional/NPCOrganization/Credentials.lean --strict
python3 -B scripts/normverify_fast.py --module CnLaw.Semantics.Constitutional.NPCOrganization.Credentials
```

`decision_complete` 对两类卷宗、任意选出与审查时点及三态事实完整刻画四种核查结果，包括程序不符、冲突与缺证。`meeting_missing_complete` 和 `meeting_unverified_complete` 刻画下届首会缺失或未确认晚于本届时的完整三态：本届首会前为否，其他情况按三态合取，不能把缺证当作否定。

`term_source_binding` 将任期判断的完整法源及节录投影定位到 2021 年修正版第42条第1款；第43条另规定代表遵守宪法和法律等义务。法源：[全国人大常委会公报](https://czt.ln.gov.cn/czt/attachDir/2022/12/2022121214164096706.pdf)。该绑定不替代对原文和版本的独立核验。

`anniversary_unknown_complete` 对任意查询及五周年计算失败原因刻画完整三态：起点前为否，其余由起点判据与待核合取决定。
