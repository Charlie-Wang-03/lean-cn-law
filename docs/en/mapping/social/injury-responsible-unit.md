## Which unit should the court uphold as responsible for work injury insurance?

Module `CnLaw.Semantics.Social.WorkInjury.ResponsibleUnit`, namespace `CnLaw.Semantics.WorkInjury.ResponsibleUnit`.

[Supreme People’s Court provisions on administrative cases concerning work injury insurance](https://www.court.gov.cn/fabu/xiangqing/6775.html), Article 3(1)(ii)–(v) and 3(2), Judicial Interpretation No. 9 of 2014, promulgated on 18 June and effective from 1 September 2014. Check temporal applicability separately.

Agency A dispatches a worker to B. The worker suffers a work-related injury or death while working at B. The court must uphold the social insurance authority’s designation of A. If the authority names B instead, item (ii) supplies no ground to uphold that designation. If the identity is unclear, the assessment remains open.

| Provision | Facts that change the outcome | Theorems |
| --- | --- | --- |
| Article 3(1), opening clause | Check the administrative designation, the identity of the unit and every requirement for the same incident. All must be established. A disproved requirement excludes this ground. All remaining cases are unresolved. | `identity_iff`, `support_iff`, `support_pending_iff` |
| Item (ii) | Verify dispatch, the period of work at the user unit and work-related injury or death. Where the agency and user are distinct, naming the user changes the outcome. | `dispatch_spec`, `receiving_unit_error`, `work_period_boundary` |
| Item (iii) | The assigning unit is responsible when the worker assigned to another unit suffers work-related injury or death. The same unit on both sides fails this test. Naming a distinct host also fails. | `assignment_spec`, `assignment_boundary`, `assignment_host_error` |
| Item (iv) | The hiring unit unlawfully transfers contracted work to an organization or individual lacking employer eligibility. That recipient hires the worker who suffers work-related injury or death doing that work. The transferring unit is responsible. Unresolved eligibility can leave even the paying agency’s recourse open. | `transfer_spec`, `pending_transfer` |
| Item (v) | An individual operates publicly under another unit’s name and hires the person who suffers work-related injury or death. The name-lending unit is responsible. An organization alone using the name does not meet the individual requirement. | `affiliation_spec`, `personal_affiliation` |
| Article 3(2) | Only items (iv) and (v) qualify. Check the unit’s assumption of compensation liability separately from the agency’s payment of benefits from the work injury insurance fund. When all conditions of the relevant item hold and both payment or liability facts are known, each result agrees with membership in the existing labor dispute model’s list of potential claimants. | `recovery_excluded`, `recovery_exact`, `recovery_iff`, `confirmed_membership` |
| Terms in items (ii)–(v) | `linkTerms` pairs the source phrases with the four examples in `linkKinds` in statutory order. Each phrase must occur in the corresponding cited item. The relationship facts remain undetermined. Identifiers 0 and 1 only distinguish roles in the examples. | `link_terms_ordered` |
| Article 3(1), opening clause, path `1` | `supportTerms` maps the authority’s designation, the corresponding responsible unit and the court’s duty to uphold the designation. The four phrases in `linkTerms` come from supporting items `1.2`–`1.5`. | `support_terms_exact` |
| Article 3(2), path `2` | `recoveryTerms` maps the reference to items (iv) and (v), the unit’s liability, the alternative of payment by the agency from the fund, and the right of recourse against relevant organizations, units and individuals. The model checks each party’s own burden independently. Both text checks reconstruct the primary quotation in order and verify the values assigned to each phrase and their overall order. | `recovery_terms_exact` |
| Source locations | Check the opening clause, four items and second paragraph. | `provision_locations` |

Test each possible relationship separately for the same worker. Identifiers distinguish units. Keep uncertain relationships open for each candidate. Failure under one item does not compel annulment. The model does not establish employment, classify the injury, identify recovery targets, calculate awards or authorize double recovery.
