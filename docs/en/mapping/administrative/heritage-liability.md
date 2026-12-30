## Intangible Cultural Heritage Law, Articles 38 and 40–42 — survey partnerships and fine bands

[Official Chinese text](https://whly.hebei.gov.cn/c/2024-04-08/576803.html), cn_04_056, edition 2011-02-25, effective 2011-06-01.

Module `CnLaw/Semantics/Administrative/IntangibleHeritage/Liability.lean`, namespace `CnLaw.Semantics.IntangibleHeritage.Liability`.

Article 41 refers to all of Article 15 for an overseas organization, but only paragraph 1 for an overseas individual. Select the entry point after verifying identity. If identity is unknown, keep both conditional outcomes. A negative finding concerns this specific provision only.

| Provision | Model and proof | Scope |
|---|---|---|
| 38 | `discipline`, `discipline_routes` | Staff of the cultural or other competent department face discipline for neglect, abuse or favoritism in protection or preservation work. Article 39 remains in `Survey.surveyDiscipline` |
| 40 | `destruction`, `damage_routes` | Unlawful destruction of protected objects and sites entails civil liability. Public security sanctions require an additional finding |
| 41(1) | `organization`, `organization_outcome` | Failure of approval, filing or cooperation with a domestic academic institution studying intangible heritage. Serious cases add 10000000–50000000 fen |
| 41(2) | `individual`, `individual_outcome`, `disjoint_fines` | Only approval and filing matter. Serious cases add 1000000–5000000 fen |
| 42 | `criminal`, `criminal_threshold` | A statutory violation and the elements of a crime must both be established |

Approval comes from the provincial cultural authority or, for two or more provincial jurisdictions, the national cultural authority. See `PublicServices/Culture.lean` for that distinction. Its broader `completed` test includes Article 16 conditions and cannot be inverted to infer an Article 41 violation.

`common_evidence` checks approval and the post-survey submission to the approving authority separately. The submission covers the report, photographs and document copies actually obtained. The assessment of when a submission is due is external. Absence of relevant material must be verified. `cooperation_boundary` and `partner_irrelevant_to_individual` show the effect of missing cooperation before submission is due.

The Article 41 outputs are the trigger for correction, warning and confiscation of proceeds and collected objects and materials, the additional mandatory fine for serious cases, and acceptance of the proposed amount. Both endpoints are included. Zero indicates omission. `disjoint_fines` proves no amount fits both bands. Severity, available assets, exemptions and overlapping sanctions are assessed separately.

### Reproduction

```sh
lake env lean CnLaw/Semantics/Administrative/IntangibleHeritage/Liability.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.IntangibleHeritage.Liability --articles 38 40 41 42 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_056
```
