## Private Education Promotion Law, Articles 61–64 — schools, regulators and unauthorized organizers

[Official Chinese text](https://www.cnts.gov.cn/jmtssjyj/gkmlpt/content/2/2197/mmpost_2197768.html), cn_04_040, edition 2018-12-29, effective 2018-12-29.

Module `CnLaw/Semantics/Administrative/PrivateEducation/Liability.lean`, namespace `CnLaw.Semantics.PrivateEducation.Liability`.

Use one incident at a time and assess the school, competent authority and unauthorized organizer separately. Each statutory item that is not further decomposed requires evidence of all its elements. Missing facts remain unresolved.

| Provision | Model and proof | Scope |
|---|---|---|
| 61 | `referral`, `separate_referrals` | Refer violations in teaching activities to the Education Law and Teachers Law separately. Specific external sanctions are outside scope |
| 62 | `schoolGround`, `school`, `school_routes` | Any of eight grounds. Item 3 needs false recruitment material and obtaining money by fraud. Item 5 requires disorder, serious interference with teaching and an adverse social impact |
| 63 | `agencyGround`, `agency`, `agency_routes` | Any of six authority grounds. Overdue silence requires acceptance of the application. Neglect requires serious consequences. Correction, discipline, compensation and criminal responsibility are separate |
| 64 | `organizer`, `organizer_routes`, `positive_fine`, `missing_vs_zero` | For unauthorized operation contrary to national rules, the competent local authorities jointly require closure, refunds and an organizer fine of one to five times unlawful proceeds. Public security and criminal liability are assessed separately |

Under Article 62, orders to correct within a time limit and warnings are distinct from confiscation after refund, a halt to recruitment and licence revocation for serious cases, and criminal liability. Economic loss under Article 63 can trigger compensation without a disciplinary finding.

`multiplier` uses integer fen. Proceeds of 101 allow 101 through 505, excluding 100 and 506. With no evidence of the base, a positive proposal remains unresolved. A confirmed zero gives two zero endpoints and no admissible positive amount under that formula. This does not establish an exemption, a statutory fallback or a legislative defect.

### Reproduction

```sh
lake env lean CnLaw/Semantics/Administrative/PrivateEducation/Liability.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.PrivateEducation.Liability --articles 61 62 63 64 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_040
```
