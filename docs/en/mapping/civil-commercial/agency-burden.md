# Burdens of proof in unauthorized and apparent agency

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyBurden`; namespace `CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyBurden`.

The source is Articles 27 and 28(1)–(2) of the [Supreme People's Court interpretation](https://www.court.gov.cn/fabu/xiangqing/347221.html) on the General Provisions of the Civil Code, Fashi [2022] No. 6, adopted 30 December 2021 and effective 1 March 2022. Its identity `civil_code_general_interp` is registered; no complete article projection is claimed.

These are articles of the interpretation, not identically numbered articles of the [Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html): Article 27 concerns unauthorized agency under Civil Code Article 171, while Article 28(1) expressly refers to Article 172. Web-page indentation is omitted from the quotations; the three parts of Article 28(1) are separated by newlines. `quotation28_line_breaks` checks the actual characters.

- If unauthorized agency has not been ratified and the counterparty asks the actor to perform the obligation or compensate for loss, `burden27` assigns the actor the burden of proving that the counterparty knew or should have known of the lack of authority. Under those conditions, `rule27` distinguishes judicial support of the claim according to law when proof fails from allocation according to fault when proof succeeds. `proofKnowledge` is a completed litigation proof outcome; negated means failure to prove, not proof of ignorance. Undetermined means the outcome remains unresolved.
- `rule28` records the conjunction of appearance, ignorance at the time of the act and absence of fault as conditions for a discretionary finding of reasonable belief. Facts and judicial assessment remain external.
- `burden27` records the actor’s burden to prove that the counterparty knew or should have known of the lack of authority. Its three-state applicability depends on lack of authority, non-ratification and the claim.
- When apparent authority is disputed, `burden28` represents the concurrent burdens concerning appearance (counterparty) and failure to meet the second condition (principal). Each `Burden` records the party, proof object and three-state applicability; `burden_assignment` checks their assignments. Standards of proof and consequences of failure are external.
- `combined_established`, `combined_negated`, and `pending_iff` classify outputs; `exact_sources` fixes the three quotations, locations and edition. The model does not decide the order or intersection of remedies, the amount, or the judgment.

- `parties27`, `parties28`, `objects27`, and `objects28` map the parties and proof objects in each paragraph; `burden_enumerations` connects these lists to the burden outputs.

A burden’s applicability status is not the proof status of its object. Fact-finding, discretion, standards and consequences of failure to prove under Article 28 remain external; legal validity and temporal application require further review.
