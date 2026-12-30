# Prison escape and armed jailbreak: elements and penalties under Criminal Law Art. 317

[中文](../../../topics/criminal/criminal-prison-escape-crimes.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PrisonEscapeCrimes.lean) · [Mapping](../../mapping/criminal/criminal-prison-escape-crimes.md)

Article 317 of the Criminal Law provides: the ringleaders and active participants in organizing prison escape are punished with fixed-term imprisonment of not less than five years; other participants are punished with fixed-term imprisonment of not more than five years or criminal detention. The ringleaders and active participants in riot escape or gathering a crowd for armed jailbreak are punished with fixed-term imprisonment of not less than ten years or life imprisonment; where the circumstances are especially serious, death; other participants are punished with fixed-term imprisonment of not less than three years and not more than ten years. This topic separates the elements, penalty tiers and fixed-term bounds of organizing prison escape under paragraph 1 and of riot escape and gathering a crowd for armed jailbreak under paragraph 2.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 317 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “organizing prison escape”, “riot escape”, “gathering a crowd for armed jailbreak”, “ringleader”, “active participant”, “other participant” and “especially serious circumstances”; life imprisonment, death and criminal detention; supplementary penalties; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: organizing prison escape ∧ (ringleader ∨ active participant ∨ other participant) → elements of organizing prison escape established.
- **Paragraph 1 two penalty tiers**: organizing prison escape ∧ (ringleader ∨ active participant) → fixed-term imprisonment of not less than five years; organizing prison escape ∧ ringleader negated ∧ active participant negated ∧ other participant → fixed-term imprisonment of not more than five years or criminal detention; the two tiers are mutually exclusive.
- **Paragraph 1 fixed-term bounds**: not less than five years is 60–180 months; not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.
- **Paragraph 2 elements**: (riot escape ∨ gathering a crowd for armed jailbreak) ∧ (ringleader ∨ active participant ∨ other participant) → elements of riot escape and gathering a crowd for armed jailbreak established.
- **Paragraph 2 three penalty tiers**: (riot escape ∨ gathering a crowd for armed jailbreak) ∧ (ringleader ∨ active participant) ∧ especially serious circumstances negated → fixed-term imprisonment of not less than ten years or life imprisonment; (riot escape ∨ gathering a crowd for armed jailbreak) ∧ (ringleader ∨ active participant) ∧ especially serious circumstances → death; (riot escape ∨ gathering a crowd for armed jailbreak) ∧ ringleader negated ∧ active participant negated ∧ other participant → fixed-term imprisonment of not less than three years and not more than ten years; the three tiers are mutually exclusive.
- **Paragraph 2 fixed-term bounds**: not less than ten years is 120–180 months; not less than three years and not more than ten years is 36–120 months (Article 99 “not less than” and “not more than” inclusive); life imprisonment is outside this model.

## Examples and boundaries

- Paragraph 1 elements: organizing prison escape ∧ any one of the three roles → established; organizing prison escape negated → negated; all three roles negated → negated; organizing prison escape undetermined with a role established → undetermined; organizing prison escape established with the roles undetermined → undetermined; one role established with another undetermined → established.
- Paragraph 1 tiers: [organizing prison escape established, ringleader established] → tier 1 established and tier 2 negated; [organizing prison escape established, ringleader and active participant negated, other participant established] → tier 2 established; [organizing prison escape negated] → both tiers negated; [ringleader undetermined, active participant negated, other participant negated] → tier 1 undetermined and tier 2 negated; [organizing prison escape established, ringleader negated, active participant negated, other participant undetermined] → tier 2 undetermined.
- Paragraph 1 month bounds: not less than five years 59 negated / 60 and 180 established / 181 negated; not more than five years 5 negated / 6 and 60 established / 61 negated.
- Paragraph 2 elements: (riot escape ∨ gathering a crowd for armed jailbreak) ∧ one of the three roles → established; both conducts negated → negated; all three roles negated → negated; conduct undetermined with a role established → undetermined; conduct established with the roles undetermined → undetermined.
- Paragraph 2 tiers: ringleader/active participant with especially serious circumstances negated → the not-less-than-ten-years tier established and the death tier negated; especially serious circumstances established → the death tier established and the not-less-than-ten-years tier negated; other participant (ringleader and active participant both negated) → the three-to-ten-years tier established and the first two tiers negated; both conducts negated → all three tiers negated; a role undetermined with conduct established and especially serious circumstances negated → the not-less-than-ten-years tier undetermined and the other-participant tier negated.
- Paragraph 2 month bounds: not less than ten years 119 negated / 120 and 180 established / 181 negated; not less than three years and not more than ten years 35 negated / 36 and 120 established / 121 negated.

## Questions for legal review

1. **Paragraph 1 “other participants”**: the scope of persons other than the ringleaders and active participants; the manner and object of “organizing prison escape”.
2. **Paragraph 2 “where the circumstances are especially serious, death”**: whether this tier is confined to the ringleaders and active participants in the preceding clause (the model adopts that systematic reading), and the criteria for “especially serious circumstances”.
3. **Paragraph 2 conducts**: the assessment of “riot escape” and “gathering a crowd for armed jailbreak” and their concurrence with escape under Article 316 and rescuing detained persons.
4. **“Ringleader” and “active participant”**: assessment under Article 97 and the rules of joint crime.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 317 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrisonEscapeCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrisonEscapeCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第317条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-prison-escape-crimes.json`](../../../../data/semantic_coverage/criminal-prison-escape-crimes.json).
