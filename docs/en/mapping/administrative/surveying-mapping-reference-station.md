## When does a satellite navigation reference station face sanctions for missing filings or technical breaches?

[Surveying and Mapping Law of the People’s Republic of China and Presidential Order No. 67](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201704/t20170427_780686.html), second revision on 2017-04-27, effective 2017-07-01 under Article 68. Law ID `cn_04_018`. Module and namespace `CnLaw.Semantics.Administrative.SurveyingMapping.ReferenceStation`.

A fixed ground station continuously observes satellite navigation signals over the long term and transmits the observations through communications facilities to a data center only on schedule. The builder failed to file and construction breached national requirements. Both correction deadlines are uncertain. Both warnings and orders apply. The Article 53 fine remains unresolved. Article 54 already supplies a fine range while confiscation of equipment remains unresolved. See `unresolved_deadline`.

| Provision | Test | Public theorems |
| --- | --- | --- |
| 13(1) | For builders either national or provincial filing can suffice under the applicable national rules. Defective submissions leave non-filing unresolved. | `filing_required_iff`, `filing_compliant_routes`, `missing_iff`, `missing_negated_iff`, `filing_routes`, `defective_submission` |
| 13(1) | The national authority must aggregate filings nationwide and periodically notify the military surveying department. | `notification_iff` |
| 13(2) | A fixed ground station continuously observes satellite navigation signals over the long term and sends observations via communications facilities to a data center in real time or on a schedule. | `station_iff`, `station_negated_iff`, `transmission_boundary` |
| 14(1) | Both national standards and requirements apply. Endangering national security alone does not establish technical noncompliance. | `breach_iff`, `breach_negated_iff`, `security_breach_iff`, `security_independent` |
| 14(2) | Builders and operators must establish data safeguards and comply with secrecy laws and administrative regulations. | `safeguards_iff` |
| 14(3) | County or higher surveying authorities must work with relevant same-level departments on regulation and guidance. | `guidance_iff` |
| 53(1) | Non-filing triggers a warning and a correction order. Only failure to comply by its deadline triggers a CNY 100,000–300,000 fine. Time alone cannot replace an order. | `filing_fine_iff`, `no_order`, `unresolved_deadline` |
| 54(1) | Operators are covered even if they did not build the station. Technical breach triggers a warning, correction order, confiscation of unlawful gains and survey results and a CNY 300,000–500,000 fine. Related equipment is confiscated upon overdue noncompliance. | `technical_fine_iff`, `equipment_iff`, `timely_correction`, `maintenance_only` |
| 54(1) | Compared separately with Article 53, only CNY 300,000 lies in both bands. Tests include one-cent deviations. | `common_endpoint`, `cent_limits`, `compared_fines` |
| 13(1), 14(2)–(3) | A confirmed failure of any component defeats the corresponding joint duty test. | `compliance_negated_iff` |
| 53(1), 54(1) | Initial measures and personal liability are checked separately. No order, an unexpired deadline or timely compliance rules out the overdue step. | `initial_and_personal_measures`, `consequences_negated_iff` |
| 53(1), 54(1) | With filing unresolved and a national requirement still under review despite compliance with the standard, both fine ranges remain unavailable. Initial measures stay unresolved. | `unresolved_evidence` |

Assess each order separately using issuance, expiry and externally verified timely compliance. The model reads discipline as a separate clause in each article and checks whether the individual is a directly responsible supervisor or other directly responsible person. Criminal liability under Article 54 requires an external finding of crime. It leaves open competing readings of the deadline's effect on discipline, concurrence, the exact fine, enforcement and remedies. The sibling `PenaltyTiers` module supplies inclusive ranges in integer cents keyed by the effective date. Check the three-valued trigger whenever a range is absent.

Projections use the revision date. In Article 13(1), i_18[0] quotes the national-rules qualifier but omits it from the structured statement. The `filing` model checks compliance separately. Exact decoding only establishes agreement with the extracted fields. In Article 14(1) the duty record quotes the whole paragraph and the prohibition record repeats its final clause. Each is located by its own quotation.

Reproduce the lexical check and leaf compilation from the repository root. Formal article conclusions require NormVerify.

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_04_018 --articles 13 14 53 54 --file CnLaw/Semantics/Administrative/SurveyingMapping/ReferenceStation.lean
lake env lean CnLaw/Semantics/Administrative/SurveyingMapping/ReferenceStation.lean
```
