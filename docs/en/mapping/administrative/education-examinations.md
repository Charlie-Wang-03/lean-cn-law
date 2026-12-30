---

## Education Law · Cheating and disruption in national education examinations

[Education Law of the PRC, NPC Standing Committee Gazette](https://wb.flk.npc.gov.cn/flfg/PDF/ba429593bd6a484e8ef5638ef89ab9e5.pdf) (`cn_04_024`, third amendment adopted on 29 April 2021, [effective 30 April](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)). The wording and punctuation of Articles 79 and 80 match `lexifina/china-law@8cfb75cf` item by item, excluding headings and layout breaks.

Module `CnLaw.Semantics.Administrative.Education.Examinations`, theorem prefix `CnLaw.Semantics.Education.Examinations`. Each query addresses one actor. Facts may be established, negated or undetermined. Having someone sit for oneself (Art. 79 item 4) and sitting for someone else (Art. 80 item 3) are tested separately without assuming the articles are mutually exclusive.

Each five-item list drives the three-valued disjunction through `candidateActMapping` or `orderActMapping` and its underlying model. The shared action labels alone cannot establish an item. Boundary checks are anonymous Lean examples. Only public theorems appear in the last column.

| Provision | Rule and synthetic checks | Theorems |
| --- | --- | --- |
| Art. 79 items 1–5 | Any listed act by a candidate in a national education examination requires staff of the organizing examination body to intervene on site and end participation. The body may cancel eligibility or results. In serious cases the education authority orders suspension from relevant national education examinations. Whole-year proposals of 1 and 3 qualify, 0 and 4 fail. Unresolved seriousness leaves the first two effects intact. | `candidate_iff` |
| Art. 80 items 1–5 | Any listed act by an organization or individual suffices for the conduct test. Only item 4 requires disclosure or dissemination of questions or answers before the examination ends. The exact end is excluded. Item 5 requires a separate finding. | `disruption_iff` |
| Art. 80 monetary sanctions | Public security authorities confiscate unlawful gains and impose a fine of 1 to 5 times the gains. Confirmed zero gains leave this route inactive. Unknown existence and amount cannot establish compliance. For 1 fen gained, 1 and 5 fen qualify, 0 and 6 fail. For 2 fen gained, 1 is insufficient. | `monetary_iff`, `unknown_gain` |
| Art. 80 detention | Serious conduct by an individual is tested independently even without gains. 5 and 15 days qualify, 4 and 16 fail. An organization's conduct is not automatically imputed to its officers. | `detention_iff` |
| Art. 77 paras. 2–4 (backfill) | [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716), `CnLaw.Findings.NationalAudit.Administrative`, codes the absence of an express suspension in para. 4 as 0 and compares it with 1–3 years for a colluding identity lender and 2–5 for an impersonator. The second theorem checks only a hypothetical amendment's lower bound. | `education_art77_organizer_lighter_than_lender`, `education_art77_patched_organizer_at_least_lender` |

| Article | Three-valued result | Theorem |
| --- | --- | --- |
| Art. 80 | Unknown gain cannot override an excluded disruption or make a zero fine valid | `monetary_status` |

Existing Art. 77 lead `61ef340a68b7` remains under review. Suspension alone cannot rank overall liability. Art. 9 of the [2012 examination irregularities measures under Ministry of Education Order 33](https://www.moe.gov.cn/jyb_xxgk/xxgk/zhengce/guizhang/202112/t20211206_585123.html) was checked for context. How invalidation of results and the scope of suspension interact with Art. 79 requires legal review. The model leaves out regulatory conditions, public security referrals, criminal liability, staff discipline, individual mitigation and combined enforcement. No new defect is asserted.
