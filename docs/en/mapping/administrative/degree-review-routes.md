---

## Academic Degrees Law, Arts. 9, 10, 37 and 39–41 · Prior safeguards and two review procedures

[Statutory text](https://edu.nanjing.gov.cn/njsjyj/202412/t20241202_5023407.html) (cn_04_079), adopted 2024-04-26, in force from 2025-01-01, text checked on 2026-12-29.

Module and namespace `CnLaw.Semantics.Administrative.Degree.ReviewRoutes`.

| Article and proof | Facts, conclusions and boundaries | Theorems |
| --- | --- | --- |
| [37](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L44) | Any one of the three grounds during study, together with the degree evaluation committee’s resolution, supports refusal or revocation. The grounds are established misconduct in the thesis or practical work, unlawful acquisition of admission or a graduation certificate, or another legally disqualifying serious violation. A confirmed ground leaves the result open if the resolution is unknown. | `basis_iff`, `missing_resolution`, `alternative_ground` |
| [39](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L78) | Before refusing or revoking a degree, the unit must disclose the proposed decision, facts, reasons and basis and hear the person’s statement and defence. A committee resolution cannot cure a missing opportunity to present a defence. | `process_iff`, `resolution_cannot_replace_hearing`, `incomplete_basis_notice` |
| [40](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L118) | An applicant disputing an academic assessment by the relevant body or person may request academic review from the awarding unit. | `academic_route_iff` |
| [41](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L123) | An applicant or holder challenging non-acceptance, refusal, revocation or another covered act may seek review by the unit or request lawful handling by the relevant authority. Holder status alone does not establish Art. 40 standing. An applicant can raise both kinds of objection. | `act_routes_iff`, `holder_alone`, `distinct_objections` |
| [41](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L153) | Paragraph 2 requires the unit to conduct the review and decide it within 30 days of acceptance. Also check the order of acceptance, review and decision. | `act_window_iff` |
| [40](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L167) | Academic review also requires the unit to organize experts anew. Meeting the deadline leaves compliance open if that fact remains unverified. | `academic_check_iff`, `experts_independent` |
| [41](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L184) | Under the applicable counting rules, both procedures count from acceptance. A decision on day 30 is timely. A timely review cannot save a late decision. | `thirtieth_day`, `late_decision` |
| [40](../../../../CnLaw/Semantics/Administrative/Degree/ReviewRoutes.lean#L195) | Counting from an earlier submission can misclassify a decision on the last day. Both checks reject review before acceptance or a decision before review. | `earlier_filing`, `reversed_records` |

Status, statutory grounds, objections and procedural facts are assessed separately. Unresolved facts remain open. Article 37 tests the grounds and resolution. Article 39 separately tests the proposal stage. Certificate validity following an unlawful award or issuance under Art. 38 lies outside this model.

Timing checks cover accepted cases already decided by the unit. Day indices share a legally adjusted scale. Counting rules, extensions and within-day ordering are verified externally. Under Art. 40 the unit sets academic review procedures and the review decision is final. We do not transfer that wording to Art. 41, decide whether other remedies remain available or impose the same deadline on external authorities. See the [Ministry of Education explanation](https://qspfw.moe.gov.cn/html/edudoc/20240528/21774.html).

### Revocation when the votes in favour are known but attendance is missing

[Article 9(1)(3) and Article 10](https://jyt.fujian.gov.cn/jglb/gdjycsxwb/gjdt/202404/t20240428_6441223.htm) subject revocation to a special attendance requirement. A degree evaluation committee must have an odd number of members and at least 9 members. At least two thirds of the full membership must attend. More than half of the full membership must vote in favour. Both thresholds use the full membership.

This check covers a meeting of the committee itself on the same revocation motion. Membership and the votes in favour are verified. Attendance is unknown. As in the [complete meeting record](degree-granting-procedure.md), each attendee casts at most one vote and each vote in favour comes from an attendee. Absent other constraints, the fewest possible attendees are those who voted in favour. The largest possible attendance is the full membership. Any further evidence restricting attendance needs separate review.

A committee of 9 requires at least 6 attendees and at least 5 votes in favour. The table concerns only these numerical requirements.

| Verified votes in favour | Only those voting in favour attend | All members attend | Attendance unknown |
| --- | --- | --- | --- |
| 4 votes | Fails | Fails | Negated |
| 5 votes | Fails | Passes | Undetermined |
| 6 votes | Passes | Passes | Established |

With 5 votes in favour, confirming attendance of 6 is enough. In the last row, 6 votes imply at least 6 attendees. That inference does not impose a general two-thirds majority requirement.

| Provision | Question examined | Theorems |
| --- | --- | --- |
| Article 10 | When does a complete record rule out compliance with the numerical requirements? Zero members, more attendees than members or more votes in favour than attendees leave the record unresolved. | `council_record_negated_iff` |
| Articles 9 and 10 | `revocationTally` checks the extremes of possible attendance. For positive membership and no more votes in favour than members, it agrees with checking every feasible attendance count. Inconsistent figures leave the result open. | `revocation_tally_iff`, `all_attendance_iff` |
| Article 37 | The committee adopts the resolution. The awarding unit carries out the refusal or revocation. The two roles are checked separately. | `art37_roles_distinguished` |
| Articles 9, 10, 37 and 39 | `revocationReview` checks the meeting figures, grounds and corresponding resolution under Article 37, and disclosure and hearing under Article 39. A confirmed omission rules out completeness even if other facts remain unresolved. | `revocation_review_iff` |
| Articles 9, 10, 37 and 39 | Minimum attendance fails and full attendance passes the joint check exactly when all other conditions hold and the votes in favour exceed half the membership but do not guarantee a quorum. | `attendance_decisive_iff`, `nine_member_revocation` |
| Articles 9, 10, 37 and 39–41 | Check the wording and positions of quotations used for the proposed revocation, academic review and review of an act against the same edition. This leaves factual findings and application to individual cases open. | `degree_review_sources` |

The check concerns a single proposed revocation for the same degree holder. Meeting the numerical requirements establishes neither a corresponding resolution nor that the holder’s defence was heard. A confirmed failure to hear the defence rules out completeness even when attendance is unknown. Use the original meeting check when attendance is known. Do not enter zero for missing membership or vote figures. The model leaves members’ positions, the chair’s qualifications, delegation to a subcommittee, the actual revocation decision and its legal effect open.
