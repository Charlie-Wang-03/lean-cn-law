# Using false identity documents and impersonation: elements and penalties under Criminal Law Arts. 280-1 and 280-2

[中文](../../../topics/criminal/criminal-identity-document-impersonation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IdentityDocumentAndImpersonationCrimes.lean) · [Mapping](../../mapping/criminal/criminal-identity-document-impersonation.md)

Article 280-1 (using false or stolen identity documents): in activities where identity proof is required by state regulation, using forged, altered or another's stolen resident identity card, passport, social security card, driving licence or other document lawfully usable to prove identity, under serious circumstances — criminal detention or public surveillance, plus fine. Article 280-2 (impersonation): misappropriating or impersonating another's identity to take over the other's higher-education admission qualification, civil service recruitment qualification or employment placement benefit — up to three years, criminal detention or public surveillance, plus fine; organizing or directing others to commit the preceding act is punished under the preceding paragraph with a heavier punishment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 280-1 and 280-2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “activities requiring identity proof”, “forging, altering”, “misappropriating”, “identity documents”, “serious circumstances”, “misappropriating or impersonating another's identity”, “taking over”, “qualifications/benefits”, “organizing, directing” and “state functionary”; the heavier-punishment rule in Art. 280-1(2), the combined-punishment rule in Art. 280-2(3); surrender, meritorious service and sentencing discretion.

## Boundaries proved by the model

- **Article 280-1 (elements)**: activities requiring identity proof ∧ use of forged/altered or stolen identity documents ∧ serious circumstances → established; the penalty is criminal detention or public surveillance only, so no month-bound model.
- **Article 280-2(1) (elements)**: misappropriates or impersonates another's identity ∧ (higher-education admission qualification ∨ civil service recruitment qualification ∨ employment placement benefit) → established.
- **Article 280-2 fixed-term bounds**: 6–36 months.
- **Article 280-2(2) (organizing or directing)**: organizes others ∨ directs others to commit the preceding act → punished under the preceding paragraph with a heavier punishment.

## Examples and boundaries

- Art. 280-1: identity-proof activity + using false documents + serious circumstances → established; any one negated → negated.
- Art. 280-2: misappropriating or impersonating identity + taking over any qualification/benefit → established; all three negated → negated; one undetermined → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Organizing or directing others → paragraph 2 established; both negated → not established.

## Questions for legal review

1. **Article 280-1**: the assessment of “activities requiring identity proof”, “identity documents” and “serious circumstances”; the boundary with Article 280 (forging, altering, trading identity documents).
2. **Article 280-2**: the assessment of “misappropriating or impersonating another's identity” and “taking over”; the scope of the higher-education admission qualification and other items.
3. **Concurrence and combined punishment**: the heavier-punishment rule in Art. 280-1(2) and the combined-punishment rule in Art. 280-2(3).

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 280-1 and 280-2 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IdentityDocumentAndImpersonationCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IdentityDocumentAndImpersonationCrimes.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第280条之一.md`, `第280条之二.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-identity-document-impersonation.json`](../../../../data/semantic_coverage/criminal-identity-document-impersonation.json).
