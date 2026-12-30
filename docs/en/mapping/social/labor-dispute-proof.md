# Burdens of proof in labor disputes

Module `CnLaw.Semantics.Social.LaborContract.DisputeProof`; namespace `CnLaw.Semantics.Social.LaborContract.DisputeProof`.

Articles 42 and 44 of the Supreme People's Court's Interpretation (I) on Labor Disputes (Interpretation No. 26 of 2020, promulgated December 29, 2020, effective January 1, 2021): [official text](https://www.court.gov.cn/fabu/xiangqing/282121.html). `labor_dispute_interp1` is the corpus key for this judicial interpretation, not a national statute coverage identifier.

Under Article 42, `overtimeRule` separately assesses the worker's burden concerning overtime and the conditions for adverse consequences for the employer. Evidence proving employer control and nonproduction are separately assessed. Under Article 44, `namedDecisions` and `decisionTerms` map the six named decisions to the text. `decisionScope` leaves other decisions to independent assessment: the list is open. `decisionRule` also requires an employer decision and a dispute arising from it.

`overtime_spec`, `decision_spec`, `combined_established`, `combined_negated`, and `combined_pending` characterize the outputs for all inputs; `named_scope` covers every named decision. Both rules can apply together. Fact finding, classification of other decisions, the particular adverse consequences, and the ultimate judgment remain external. A negative output only means that the conditions of the relevant modeled rule are not met.

The model uses the promulgated edition. Article 21 of Interpretation (II) repeals Article 32(1) of Interpretation (I) and provides a rule for inconsistency. Temporal application and later amendments require further review. These proofs do not replace independent legal review or source projection verification.

| Public theorem | Description |
| --- | --- |
| `overtime_spec` | Conditions for overtime proof burden and adverse consequences. |
| `decision_spec` | Conditions for the employer burden in a dispute arising from a decision. |
| `combined_established` | Conditions for established outputs under both rules. |
| `combined_negated` | Conditions for negated outputs under both rules. |
| `combined_pending` | Conditions for undetermined outputs under both rules. |
| `named_scope` | Each named decision falls within the enumerated scope. |
