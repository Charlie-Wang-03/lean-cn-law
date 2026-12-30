# Appraisal applications, advance fees and failure of proof

Module CnLaw.Semantics.Procedural.CivilProcedure.AppraisalApplication, namespace CnLaw.Semantics.CivilProcedure.AppraisalApplication.

A party applies for an appraisal and pays the fee in advance within the period set by the court. After the deadline, the party refuses without justification to provide the relevant materials. The refusal prevents the court from ascertaining a fact that requires appraisal and that the party bears the burden of proving. The application is not deemed abandoned. Whether the party incurs the consequences of failure of proof turns on whether the time limit also qualifies refusal.

## What Articles 30 and 31 address

The model follows Articles 30 and 31 of the Supreme People's Court's [civil evidence provisions](https://www.court.gov.cn/fabu/xiangqing/212721.html) (2019 revision, effective 1 May 2020). Article 30(2) refers to Article 96(1) of the Court's [interpretation of the Civil Procedure Law](https://www.court.gov.cn/fabu/xiangqing/353651.html) (2022 revision, effective 10 April 2022).

`rules.expected` returns seven results in order for one party, one fact to be proved, one appraisal and a single court-specified period.

1. Under Article 30(1), when the court considers an appraisal opinion necessary to prove the fact, it must explain this to the parties and specify a period for applying. Performance of these duties is outside the model.
2. Under Article 30(2), the court must commission an appraisal of its own motion when Article 96(1) applies. An external assessment covers the five listed circumstances. This duty does not depend on the party having failed to apply.
3. Under Article 31(1), once the court has set a period and it has expired, failure to apply or to pay in advance entails deemed abandonment. This result requires no separate finding on justification, the burden of proof or causation.

Results 4–7 address failure of proof under Article 31(2). None of the first three results is a prerequisite. The fact must require appraisal, the party must bear the burden of proving it, and the fact must remain unascertained. Given those conditions, any one of the following grounds suffices. Each requires a causal link between the conduct in question and the inability to ascertain the fact.

- Failure to apply and failure to pay in advance each require a period set by the court. For each omission, check the conduct, whether it falls within that period, lack of justification and causation separately. The timing of one omission does not establish the timing of the other. Expiry alone establishes neither.
- Refusal requires a finding that the party refused to provide relevant materials. Missing materials alone do not establish refusal. The table varies only the additional conditions for this ground. A timing condition requires the court to have set a period and the refusal to fall within it. It does not require expiry.

## Four readings of refusal

Article 31(2) lists refusal after a comma. We can separately test whether the preceding phrases about the court-specified period and lack of justification extend to refusal. The last column uses the opening example throughout.

| Result | Candidate | Additional conditions for refusal | Failure of proof |
| --- | --- | --- | --- |
| 4 | `independent` | Neither | Established |
| 5 | `reasonOnly` | No justification | Established |
| 6 | `periodOnly` | Within the specified period | Negated |
| 7 | `both` | Within the specified period and without justification | Negated |

All four readings await legal review. The period-only reading has weaker textual support and isolates the effect of timing. The model neither chooses a reading nor combines the four results. Each candidate's `applies` requires all three common conditions to be established. Its `holds` means that the corresponding failure-of-proof result is established, including through either omission.

Facts and legal assessments are external inputs. Under strong Kleene logic, a conjunction is negated if any part is negated and established if all are established. A disjunction is established if any part is established and negated if all are negated. Otherwise the result is undetermined. In the opening example, if only the timing of refusal is unknown, results 6 and 7 are undetermined. If refusal itself is uncertain, even the first two readings cannot establish failure of proof on that ground. Computing or extending periods, other grounds for commissioning an appraisal, case-specific remedies and the overall outcome require separate assessment.

## Proofs and interface

| Theorem | What it checks |
| --- | --- |
| `rules_spec` | Universal three-valued equations for all seven results in terms of the inputs. |
| `refusal_readings_spec` | Links the four unverified candidates to the actual results and fixes their common domain, source, date, identifiers and status. |
| `refusal_period_disagreement` | Exhibits a disagreement between results 4 and 7 where both apply and both results are determinate. Also checks changes to timing, justification and refusal. |
| `source_identity` | Fixes the source, edition, provision and quotation for Article 30(1). |
| `supporting_source_identities` | Fixes the same details in order for Article 30(2), both paragraphs of Article 31 and Article 96(1) of the Civil Procedure Law interpretation. |
| `status_or_assoc` | Associativity of three-valued disjunction. |

Both judicial interpretations have pending identifiers. The quotation checks establish internal consistency only. They do not certify national-law registration or projection from a pinned corpus. Subsequent validity requires review.

`Facts` grows from 17 fields to 19. The former fifth field `withinPeriodFailure` splits into `applicationWithinPeriodFailure` and `prepaymentWithinPeriodFailure`, followed by the new `refusalWithinPeriod`. Reuse one value only if both timing assessments agree. Use `.undetermined` for unknown refusal timing. The output grows from five components to seven. Assigning the old value to both omission timings preserves the first five results. The fifth projection changes from `.2.2.2.2` to `.2.2.2.2.1`.
