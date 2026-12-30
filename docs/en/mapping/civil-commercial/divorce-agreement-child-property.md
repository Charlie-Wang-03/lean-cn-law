# Divorce agreements giving marital property to children

Module `CnLaw.Semantics.CivilCommercial.Family.DivorceAgreementChildProperty`, namespace `CnLaw.Semantics.Family.DivorceAgreementChildProperty`.

Source: [Supreme People's Court interpretation (II) on the Civil Code's marriage and family section](https://www.court.gov.cn/zixun/xiangqing/452771.html), Article 20(1)–(4), Fa Shi [2025] No. 1, adopted 2024-11-25, effective 2025-02-01. This models the original published edition; current validity and temporal application require separate review. The corpus key `civil_code_family_interp2` is registered in the corpus manifest and used by all seven entries; this does not assert completed national-statute NormVerify verification.

| Entry | Path and principal conditions |
| --- | --- |
| `ordinaryRefusal` | After divorce and before transfer, a revocation request ordinarily is not supported when the other party does not consent, under paragraph 1. |
| `parentPerformance`, `parentDamages` | Nonperformance and the other parent's respective requests for performance or losses caused by inability to perform; damages require established inability. |
| `childPerformance`, `childDamages` | An express agreement allowing direct claims by the child, nonperformance, and the child's respective request for performance or losses caused by inability; paragraph 3 refers to Civil Code Article 522(2). |
| `defectRevocation` | An independently assessed paragraph 4 request after divorce, with proven fraud, coercion or similar circumstances when the agreement was made. |
| `divisionReferral` | A simultaneous division request under paragraph 4 is handled under Civil Code Article 1087; shares are not calculated. |

Each entry has `_established`, `_negated`, and `_undetermined` theorems for its three states and a `_source_exact` theorem binding the paragraph text, identity, date and location. A negated path does not settle other legal grounds or the final outcome; unknown facts remain undetermined. `agreement` includes external assessment of the property agreement and applicability. Evidence, inability, loss, other liabilities, limitation periods and discretion require independent legal assessment. Consent does not entail automatic revocation; the paragraph 1 and 4 paths can coexist and their interaction requires legal review. Paragraph 2 does not depend on an express direct right for the child. Articles 522 and 1087 and other forms of liability are not fully modeled.

## Theorems and paths

| Path | Established, negated, undetermined and source-binding theorems | Meaning |
| --- | --- | --- |
| `ordinaryRefusal` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_source_exact` | Conditions and exception for ordinary refusal of revocation |
| `parentPerformance` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_source_exact` | Conditions for the other parent to request performance |
| `parentDamages` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_source_exact` | Conditions for the other parent to request damages for inability |
| `childPerformance` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_source_exact` | Conditions for direct performance claims by the child |
| `childDamages` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_source_exact` | Conditions for direct damages claims by the child |
| `defectRevocation` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_source_exact` | Conditions for revocation where fraud or coercion is proven |
| `divisionReferral` | `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_established`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_negated`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_undetermined`, `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_source_exact` | Conditions for referral of a simultaneous division request |

Each universal specification theorem binds the actual public entry to an independently stated three-state rule: all required conditions established gives established; any refuted condition gives negated; otherwise undetermined.

- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.ordinaryRefusal_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentPerformance_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.parentDamages_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childPerformance_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.childDamages_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.defectRevocation_specification`
- `CnLaw.Semantics.Family.DivorceAgreementChildProperty.divisionReferral_specification`
