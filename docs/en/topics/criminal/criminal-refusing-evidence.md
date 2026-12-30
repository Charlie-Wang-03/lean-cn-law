# Refusing to provide evidence of espionage, terrorism or extremism crimes: elements and fixed-term bounds under Criminal Law Art. 311

[中文](../../../topics/criminal/criminal-refusing-evidence.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RefusingEvidenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-refusing-evidence.md)

Article 311 of the Criminal Law provides: knowingly, when a judicial organ investigates relevant circumstances or collects relevant evidence from the person, refusing to provide evidence of another person's espionage crime or terrorism or extremism crime, under serious circumstances — up to three years, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 311; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “knowingly”, “espionage crime”, “terrorism or extremism crime”, “judicial organ”, “investigates relevant circumstances or collects relevant evidence”, “refuses to provide” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 311 (elements)**: (knows of another's espionage crime ∨ knows of another's terrorism or extremism crime) ∧ during a judicial organ's investigation of relevant circumstances or collection of relevant evidence ∧ refuses to provide ∧ serious circumstances → elements established.
- **Article 311 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here.

## Examples and boundaries

- Knows of espionage crime + refuses during judicial investigation + serious circumstances → established; knows of terrorism/extremism crime (espionage negated) → established; both kinds of knowledge negated → negated; any of judicial investigation, refusal or serious circumstances negated → negated; one requirement undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Knowingly” and predicate offences**: the content and assessment of knowledge; the scope of espionage crime and terrorism or extremism crime.
2. **“Investigation/collection” and “refuses to provide”**: procedural requirements for judicial investigation; whether refusal includes acts and omissions.
3. **“Serious circumstances”**: the assessment standard; the interface with Article 310 (harbouring or shielding).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 311 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RefusingEvidenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RefusingEvidenceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
