---

## People's Assessors Law, Articles 14–16, 19, 21 and 23 · From panel formation to deliberation

The [People's Assessors Law of the PRC](https://www.court.gov.cn/shenpan/xiangqing/94492.html) (cn_02_044) was adopted, promulgated and took effect on 2018-04-27. The [NPC list of laws in force](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=6) lists this edition as of 2026-03-12. The quotations matched the Supreme People's Court text and the pinned mirror on 2026-12-17.

Module `CnLaw.Semantics.Constitutional.PeopleAssessors.Panel`, namespace `CnLaw.Semantics.PeopleAssessors.Panel`.

**Does a public interest in a first-instance case require a seven-member panel?** Public interest can trigger a mixed panel under Article 15. Article 16 separately considers the legal basis of the suit, case type and social impact. Failure to meet one test gives no authority for a single judge to hear the case.

| Article | Conditions, results and limits | Theorems |
| --- | --- | --- |
| 14 | Counting judges first and assessors second, a three-member mixed panel allows 1+2 or 2+1. A seven-member panel requires 3+4. A judge on the panel must preside. With valid numbers but unknown chair status, the result remains open. | `splits`, `seven_seats` |
| 15 | In first-instance criminal, civil or administrative proceedings, group or public interests, broad attention or other considerable social impact, or item 3 can each suffice. Item 3 is assessed externally as a whole, considering complexity or other circumstances and the need for assessors. Statutory rules for a sole judge or judges alone prevail. A material unresolved exception leaves the result open. | `mixed_iff`, `pending_override` |
| 16, item 1 | In a criminal case of major social impact, the possible fixed-term ceiling is in whole months. Ten years is inclusive. 119 months falls short, 120 and 121 qualify. 0 rules out a fixed term. Possible life imprisonment or death can satisfy the sentencing condition even when the term is unknown. | `crime_iff`, `ten_year_edge`, `missing_term` |
| 16, items 1–4 | At first instance, public interest litigation under civil or administrative procedure qualifies independently. Land acquisition and demolition, environmental protection, food and drug safety, and other cases require major social impact. With that impact, no possible life or death sentence and items 2 and 3 excluded, a criminal case at 119 months still turns on item 4. At 120 months item 1 suffices. | `seven_iff`, `no_major_impact`, `residual_open` |
| 14, 16 | After screening the grounds, check the proposed panel. Where assessor participation applies at first instance and the mandate is established, 1+2 fails the seven-member requirement. Missing grounds or multiple affirmative labels among criminal proceedings, standalone civil public interest litigation and administrative public interest litigation leave the plan unresolved. | `plan_iff`, `no_mandate`, `incompatible_paths` |
| 19 | Where assessors are needed, primary courts draw randomly from the assessor roster. Intermediate and high courts draw randomly from primary court rosters within their jurisdiction. Compliance remains open unless the relevant court and participation context are confirmed. | `draw_scope`, `draw_outside` |
| 21, 23 para. 1 | Given a correctly composed three-member panel, one vote each and two positions, both fact and law require at least 2 votes. On law, 2 assessors can carry a position opposed by 1 judge. Support exceeding either group's size leaves the count unresolved. | `vote_iff`, `malformed_vote` |
| 23 | An assessor's differing opinion still needs recording if absent from the minutes. Major disagreement permits an assessor or judge on the panel to ask the panel to refer the case to the court president for a decision on submission to the adjudication committee. Authority remains open if neither role is established or both are asserted. | `record_iff`, `separate_steps` |
| 23(1) | An assessor’s dissent remains to be recorded if it has not been entered. | `recordPending_status` |

The [Supreme People's Court interpretation](https://www.court.gov.cn/fabu/xiangqing/154792.html) (Fa Shi [2019] 5, effective 2019-05-01) separately addresses timing, alternates and specialist rosters in Article 3 and excluded cases and prior mediation in Articles 5 and 6. Articles 9 and 13 address treating inseparable issues as fact and recording opinions on law in seven-member panels. This module reuses existing voting roles. The Article 22 majority proof remains registered only in `CnLaw.Semantics.Constitutional.PublicOffice.Deliberation`.

[Joint reply (II)](https://www.court.gov.cn/zixun/xiangqing/488991.html) (Fa [2025] 247), question ten, addresses incidental civil public interest claims in first-instance criminal proceedings before primary courts. Classify the proceedings as criminal. The incidental claim alone does not trigger Article 16 item 2. Whether three members suffice requires separate review. For remands and retrials in question eleven, determine the applicable procedure first. These materials guide inputs and are not separately formalized. Social impact and classification under item 4 require case-specific judgment. No legislative defect is claimed.

### Provision-to-Rule Verification (NormVerify) Status

All 7 articles covered by this module (Arts. 14–16, 19, and 21–23, including the migrated Art. 22 wrapper `seven_panel_fact_vs_law`) are registered in `scripts/norm_verify_registrations/cn_02_044.json` (projecting all 10 corresponding records in `CnLawNational.N.Constitutional.S044`):

- **Complete verification** (4 articles): Arts. 19, 21, 22, and 23 pass full verbatim text mapping and typed projection verification.
- **Honestly reported as partial** (3 articles due to upstream extraction ceilings):
  - **Art. 14**: Upstream quote truncates `"人民陪审员和法官组成合议庭审判案件，由法官担任审判长"` (and drops the presiding-judge requirement from structured fields); kept as unprojected verbatim text mappings.
  - **Art. 15**: Para. 1 upstream quote truncates items (1)–(3), and para. 2 omits `"审判前款规定的案件"` from structured fields; the para. 2 projection is narrowed while the omitted phrase and items (1)–(3) stay unprojected.
  - **Art. 16**: Upstream quote truncates items (1)–(4); the lead-in is projected while all four items stay as unprojected verbatim text mappings.
