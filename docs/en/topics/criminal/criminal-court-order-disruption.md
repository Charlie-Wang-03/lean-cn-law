# Disrupting court order: the four items, elements and fixed-term bounds under Criminal Law Art. 309

[中文](../../../topics/criminal/criminal-court-order-disruption.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CourtOrderDisruptionCrime.lean) · [Mapping](../../mapping/criminal/criminal-court-order-disruption.md)

Article 309 of the Criminal Law provides: whoever commits one of the following acts disrupting court order is punished with fixed-term imprisonment of up to three years, criminal detention, public surveillance or a fine: (1) gathering a crowd to make noise at or storming the courtroom; (2) beating judicial personnel or participants in litigation; (3) insulting, defaming or threatening judicial personnel or participants in litigation, failing to heed the court's intervention, and seriously disrupting court order; (4) damaging court facilities, seizing or destroying litigation documents or evidence or other acts disrupting court order, where the circumstances are serious. This topic separates the conditions of items 1 to 4, the overall elements of Article 309 and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 309; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “gathering a crowd to make noise”, “storming the courtroom”, “beating”, “judicial personnel”, “participants in litigation”, “insulting”, “defaming”, “threatening”, “failing to heed the court's intervention”, “seriously disrupting court order”, “damaging court facilities”, “seizing or destroying litigation documents or evidence”, “other acts disrupting court order” and “serious circumstances”; criminal detention, public surveillance and fines; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Item 1**: gathering a crowd to make noise at the courtroom ∨ storming the courtroom → item 1 established.
- **Item 2**: beating judicial personnel ∨ beating participants in litigation → item 2 established.
- **Item 3**: (insulting ∨ defaming ∨ threatening judicial personnel or participants in litigation) ∧ failing to heed the court's intervention ∧ seriously disrupting court order → item 3 established.
- **Item 4**: (damaging court facilities ∨ seizing litigation documents or evidence ∨ destroying litigation documents or evidence ∨ other acts disrupting court order) ∧ serious circumstances → item 4 established; “other acts disrupting court order” is kept as a residual category.
- **Overall elements of Article 309**: item 1 ∨ item 2 ∨ item 3 ∨ item 4 → elements established.
- **Fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive).

## Examples and boundaries

- Item 1: gathering a crowd to make noise established or storming the courtroom established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Item 2: beating judicial personnel established or beating a participant in litigation established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Item 3: one of the three conducts established, failing to heed the court's intervention and seriously disrupting court order all established → established; all three conducts negated → negated; failing to heed the court's intervention negated → negated; seriously disrupting court order negated → negated; one conduct undetermined with the other two established → undetermined; seriously disrupting court order undetermined with a conduct established but failing to heed the court's intervention negated → negated.
- Item 4: one of the four conducts established and serious circumstances established → established; all four conducts negated → negated; serious circumstances negated → negated; a conduct undetermined with serious circumstances established → undetermined; a conduct established with serious circumstances undetermined → undetermined; a conduct undetermined with serious circumstances negated → negated.
- Overall: any of the four items established → established; all four items negated → negated; only an undetermined item with the rest negated → undetermined; an established item makes the overall elements established even if another item is undetermined (e.g. item 3 established while another item is undetermined); overall negated requires each item's negation or exception in parallel.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Item 1**: whether “gathering a crowd” modifies both “making noise” and “storming”, and the assessment of the two acts.
2. **Item 2**: the scope of “judicial personnel” and “participants in litigation”, and the assessment of “beating”.
3. **Item 3**: the assessment of “insulting, defaming or threatening”, of “failing to heed the court's intervention” and of “seriously disrupting court order”.
4. **Item 4**: the residual scope of “other acts disrupting court order” in “damaging court facilities, seizing or destroying litigation documents or evidence and other acts disrupting court order”, and the assessment of “serious circumstances”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 309 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CourtOrderDisruptionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CourtOrderDisruptionCrime.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第309条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-court-order-disruption.json`](../../../../data/semantic_coverage/criminal-court-order-disruption.json).
