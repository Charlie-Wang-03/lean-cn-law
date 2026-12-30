# Illegal debt collection: elements and fixed-term bounds under Criminal Law Art. 293-1

[中文](../../../topics/criminal/criminal-illegal-debt-collection.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalDebtCollectionCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-debt-collection.md)

Article 293-1 of the Criminal Law provides: in any of the following circumstances, collecting an illegal debt arising from usurious lending or the like, where the circumstances are serious, is punished with up to three years of fixed-term imprisonment, criminal detention or public surveillance, and concurrently or solely with a fine: (1) using violence or coercion; (2) restricting another person's personal freedom or intruding into another person's residence; (3) intimidating, stalking or harassing another person. This topic separates the elements from the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 293-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violence”, “coercion”, “restricting another person's personal freedom”, “intruding into another person's residence”, “intimidation”, “stalking”, “harassment”, “an illegal debt arising from usurious lending or the like” and “serious circumstances”; the relationship with concurrence under Articles 238, 245 and 293; criminal detention, public surveillance and fines; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 293-1 (elements)**: (violence ∨ coercion ∨ restricting personal freedom ∨ intruding into a residence ∨ intimidation ∨ stalking ∨ harassment) ∧ collecting an illegal debt arising from usurious lending or the like ∧ serious circumstances → elements established; negated where all three items are negated, the debt collected is not an illegal debt arising from usurious lending or the like, or the circumstances are not serious.
- **Article 293-1 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and fines not modeled here.

## Examples and boundaries

- Any one of the seven methods established, together with collecting an illegal debt and serious circumstances → established; all seven negated, or the debt is not an illegal debt arising from usurious lending or the like, or the circumstances are not serious → negated; one element undetermined with the rest established → undetermined; violence undetermined while coercion is established → established (one established disjunct suffices).
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“An illegal debt arising from usurious lending or the like”**: the interest-rate threshold for usurious lending and the scope of other illegal debts covered by “or the like”; whether gambling debts or proceeds used for drugs fall within this article.
2. **“Serious circumstances”**: the criteria concerning the number of collections, amounts and consequences, and their elaboration in judicial interpretations.
3. **Concurrence**: the boundary with Articles 238 (illegal detention), 245 (unlawful entry into a residence) and 293 (picking quarrels and provoking trouble).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 293-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalDebtCollectionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalDebtCollectionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第293条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-debt-collection.json`](../../../../data/semantic_coverage/criminal-illegal-debt-collection.json).
