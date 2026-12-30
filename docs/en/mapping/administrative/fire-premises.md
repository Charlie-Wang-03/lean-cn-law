## Fire Protection Law, Articles 19 and 61 — shared buildings, separation and combined sanctions

[Official Chinese text](https://yjglj.gz.gov.cn/zwgk/zcfgk/yjgl/flfg/content/post_11081988.html), cn_04_034, edition 2021-04-29, effective 2021-04-29.

Module `CnLaw/Semantics/Administrative/FireProtection/MixedPremises.lean`, namespace `CnLaw.Semantics.FireProtection.MixedPremises`.

Use one production, storage or trading site and one residential site. Establish the goods category, shared building, separation and compliance independently. Missing facts stay unresolved. A negative result is local to one rule.

| Provision | Model and proof | Test |
|---|---|---|
| 19(1) | `dangerous`, `separate_breaches` | Separate buildings can still fail the safety distance requirement for flammable or explosive goods |
| 19(2) | `ordinary`, `shared_standard` | For other goods, the national construction fire standard matters when sharing a building. Comparison to 61(2) uses a common finding only when supplied |
| 61(1) | `hazardousOrder`, `hazard_trigger`, `hazardous_proposal` | Co-location or insufficient separation suffices |
| 61(2) | `ordinaryOrder`, `ordinary_proposal` | Co-location and failure of the applicable fire standard are both necessary |

`package_status` checks the proposed order to suspend production and business together with a mandatory fine. The two outputs distinguish applicability from proposal validity. Both endpoints, 500000 and 5000000 fen, are included. Zero means omitted. An out-of-band proposal can be rejected while applicability remains unresolved. Overlapping sanctions and individual relief are outside scope.

### Reproduction

```sh
lake env lean CnLaw/Semantics/Administrative/FireProtection/MixedPremises.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.FireProtection.MixedPremises --articles 19 61 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_034
```
