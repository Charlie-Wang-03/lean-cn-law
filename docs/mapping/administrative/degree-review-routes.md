---

## 学位法第9、10、37、39至41条 · 学位决定前的程序与两类复核

[法律原文](https://edu.nanjing.gov.cn/njsjyj/202412/t20241202_5023407.html)（cn_04_079），2024-04-26 通过，2025-01-01 施行，2026-12-29 对照原文。

模块与命名空间 `CnLaw.Semantics.Administrative.Degree.ReviewRoutes`。

| 条文与证明 | 前提、结论与边界 | 定理 |
| --- | --- | --- |
| [37](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L44) | 攻读该学位期间，已认定的论文或实践成果学术不端、非法取得入学资格或毕业证书、依法不应授予的其他严重违法行为，任一项加相应的学位评定委员会决议支持不授予或撤销。决议待查时，已认定一项也不能单独得出结论。 | `basis_iff`、`missing_resolution`、`alternative_ground` |
| [39](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L78) | 拟不授予或撤销时，授予单位须告知决定内容、事实、理由、依据，听取陈述和申辩。即使第37条依据齐备，未听取申辩仍缺程序要件。 | `process_iff`、`resolution_cannot_replace_hearing`、`incomplete_basis_notice` |
| [40](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L118) | 学位申请人对相关学术组织或人员作出的学术评价结论有异议，可向授予单位申请学术复核。 | `academic_route_iff` |
| [41](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L123) | 申请人或获得者不服不受理、不授予、撤销等行为，可申请单位复核或依法请求有关机关处理。单有获得者身份并不产生第40条申请人资格。对评价和行为的异议可并存。 | `act_routes_iff`、`holder_alone`、`distinct_objections` |
| [41](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L153) | 第2款要求自受理申请之日起30日内进行复核并作出复核决定。另核受理、复核与决定的先后。 | `act_window_iff` |
| [40](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L167) | 学术复核还须重新组织专家。时限满足、专家重组情况待查时，合并结果仍待定。 | `academic_check_iff`、`experts_independent` |
| [41](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L184) | 按核定计入日序，自受理起算，第30日作出决定仍在期限内。学术复核和行为复核均如此。仅复核及时而决定逾期，均不满足时限。 | `thirtieth_day`、`late_decision` |
| [40](../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L195) | 提交早于受理时，从提交起算会错判届满日。若复核早于受理或决定早于复核，两类记录均不通过。 | `earlier_filing`、`reversed_records` |

主体、事由认定、是否提出异议和每一步程序事实分别核定，待查保留三值。第37条仅核对本条实体依据和决议，第39条另查拟决定阶段。第38条违法授予、颁证后的证书效力不在本题。

时间核验只用于授予单位已受理并作出决定的案件。日序按同一法定计时口径给出，起算、顺延、同日先后另核。第40条复核办法由单位制定，原文明确该条复核决定为最终决定。本题不将其推广到第41条，不判断其他救济是否受限，不给有关机关处理另设三十日期限。参见[教育部公开说明](https://qspfw.moe.gov.cn/html/edudoc/20240528/21774.html)。

### 拟撤销学位，知道赞成票数却不知道有多少人出席

[学位法第9条第1款第3项和第10条](https://jyt.fujian.gov.cn/jglb/gdjycsxwb/gjdt/202404/t20240428_6441223.htm)把撤销学位列入特别出席要求的事项。学位评定委员会至少9人，人数为单数。出席须达到全体的三分之二，赞成须超过全体的一半。两个比例都以全体组成人员为基数。

只查评定委员会本身开会表决同一撤销议案。委员总数和赞成票数已核实，未知出席人数。沿用[完整会议记录](degree-granting-procedure.md)的假设，每名出席委员至多投一票，赞成票都来自出席委员。没有其他限制出席人数的证据时，出席人数下限为已核实的赞成票数，上限为全体委员人数。若有其他出席证据，须另核其限制。

以9人委员会为例，至少6人出席、至少5人赞成。下表只问人数条件。

| 已核赞成票数 | 仅投赞成票者出席 | 全员出席 | 尚不知出席人数时 |
| --- | --- | --- | --- |
| 4票 | 不达标 | 不达标 | 否定 |
| 5票 | 不达标 | 达标 | 待核 |
| 6票 | 达标 | 达标 | 成立 |

5票时若查明有6人出席，人数条件即达标。6票例中能推出至少6人出席，不能反过来要求每场会议必须有三分之二的赞成票。

| 依据 | 核对的问题 | 定理 |
| --- | --- | --- |
| 第10条 | 已知完整记录时，哪些情况能确认人数条件不符？总数为零、出席超过全体或票数超过出席时保留待核。 | `council_record_negated_iff` |
| 第9、10条 | `revocationTally` 只缺出席人数时复核两端。对总数为正、赞成票不超全体的记录，结论与逐一检查所有可能出席数一致。无可行记录时待核。 | `revocation_tally_iff`、`all_attendance_iff` |
| 第37条 | 评定委员会作决议，学位授予单位实施不授予或撤销。两种主体分别核对。 | `art37_roles_distinguished` |
| 第9、10、37、39条 | `revocationReview` 联查会议数字、第37条事由与相应决议、第39条告知与听取。任何一项确认欠缺即可否定齐备，其余材料不能补足该项。 | `revocation_review_iff` |
| 第9、10、37、39条 | 只有其他条件都已查实、赞成票过全体半数却不足以保证出席达标时，最少出席与全员出席才会给出一否一是的联查结果。 | `attendance_decisive_iff`、`nine_member_revocation` |
| 第9、10、37、39至41条 | 按同一版次比对拟撤销事项、学术复核和行为复核采用的引文及位置。核对引文不能代替查明事实或判断个案适用。 | `degree_review_sources` |

只查同一学位获得者的同一拟撤销事项。人数达标不能证明已有相应决议，也不能代替听取申辩。若确定未听取申辩，即使出席人数仍待查，也能判定所列条件未齐。实际出席数已知时用原完整记录核验。未核实总数或赞成票数时，不得填零代替未知。模型不审查委员职务、主席资格或分委员会受托范围，不认定撤销决定已作出或具有何种效力。
