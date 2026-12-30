## Immunity of foreign central bank property from judicial compulsory measures (Articles 1–4)

[Official Chinese text](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=11106) of the Law on Immunity of the Property of Foreign Central Banks from Compulsory Judicial Measures, cn_02_038, edition 2005-10-25, in force on promulgation.

Module `CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty`, namespace `CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty` (source: [CentralBankProperty.lean](../../../../CnLaw/Semantics/Constitutional/Immunity/CentralBankProperty.lean)).

The Law has four articles. For one item of property facing one contemplated measure, the module uses three-valued facts (established, negated, undetermined) to decide whether Article 1 immunity holds and whether Article 3 reciprocity is triggered; unverified facts stay undetermined. Existing [StateProperty.lean](../../../../CnLaw/Semantics/Constitutional/Immunity/StateProperty.lean) separately compares this Law with the Foreign State Immunity Law using boolean inputs (its `cn_02_052` declarations and [state-property-immunity.json](../../../../data/semantic_coverage/state-property-immunity.json) register are left undisturbed); the Gregorian calendar test for Article 4 is in [CentralBankImmunityAndCrossStatute.lean](../../../../CnLaw/Semantics/Constitutional/Immunity/CentralBankImmunityAndCrossStatute.lean) and [foreign-relations-treaties.json](../../../../data/semantic_coverage/foreign-relations-treaties.json).

| Provision | Model and proof | Scope |
|---|---|---|
| 1 | `coveredMeasure_iff`, `writtenWaiver_iff`, `waived_iff`, `immune_iff`, `either_written_waiver`, `unwritten_waiver_ineffective`, `designation_excludes` | The People's Republic of China grants property of a foreign central bank immunity from judicial compulsory measures of property preservation and enforcement. A written waiver by the bank or by the government of its state, or designation of the property for preservation and enforcement, each removes immunity. A non-written waiver has the same result as no waiver |
| 2(1) | `foreignCentralBank_iff`, `kinds_and_exclusions` | A central bank, or a financial authority performing central-bank functions, of a foreign state or of a regional economic integration organization: four combinations. China's own central bank and commercial banks are excluded |
| 2(2) | `centralBankProperty_iff` | Cash, bills, bank deposits, securities, foreign-exchange reserves, gold reserves, immovable property and a catch-all "other property". Only ownership by the bank matters, not category or location |
| 3 | `literalCounterpart_iff`, `reciprocity_iff`, `reciprocityRoute_iff`, `defaultImmunity_iff`, `regional_organization_text_gap` | If a foreign state denies immunity to property of China's central bank or of a special administrative region's financial authority, or grants less immunity than this Law, China acts on reciprocity. Once reciprocity applies, the Article 1 result no longer decides the outcome; the model does not presume the content of reciprocal treatment |
| 4 | `art4Projection` | The Law takes effect on promulgation (25 October 2005); calendar boundary tests remain in `CentralBankImmunityAndCrossStatute` |

`enforcement_boundary` uses deposits owned by a foreign central bank facing enforcement: immunity holds with no waiver and no designation; an oral waiver changes nothing; a written government waiver, designation, or a measure other than preservation or enforcement defeats immunity; unknown ownership leaves the result undetermined; lower immunity granted to China triggers reciprocity.

### Textual difference referred for legal review

Article 2 includes central banks of regional economic integration organizations, but Article 3 names only a "foreign state" as the party whose treatment triggers reciprocity. `regional_organization_text_gap` proves that, for the same denial of immunity to China's central bank, only a foreign state triggers reciprocity on the literal text; a regional organization does not. This may be a gap awaiting interpretation or a deliberate design. The model follows the text and records the assumption; whether reciprocity extends by analogy is left to legal review. The Article 1 reference to "the government of its state" likewise presupposes a state, so the waiving party for a regional organization's central bank must be verified case by case.

### Article-by-article text verification boundaries

- **Articles 2, 3, and 4 (complete verification)**: Article 2(1) decodes the statutory definition into the four institution combinations; Article 2(2) decodes all eight property categories across the three connectives in the text, failing on any dropped or altered term; Article 3 verifies the PRC as active actor and both reciprocity conditions verbatim; Article 4 verifies the timing "from the date of promulgation".
- **Article 1 (honest partial verification)**: The upstream national norm record (`S038.i_0`) omits the granting sovereign phrase ("中华人民共和国对") from all structured fields and places the beneficiary object ("外国中央银行财产") as the actor of the active verb "grant immunity". To avoid masking an upstream extraction defect, this module provides a full 76-character verbatim mapping for Article 1 without attaching a misleading `@[norm_projection]`, leaving Article 1 honestly partial until the upstream extraction is corrected.

### Reproduction

```sh
lake env lean CnLaw/Semantics/Constitutional/Immunity/CentralBankProperty.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty --articles 1 2 3 4
python scripts/semantic_coverage.py --law-id cn_02_038
```
