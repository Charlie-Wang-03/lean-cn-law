## Anti-Food Waste Law, Articles 22 and 30 — platform response and direct violations

[Official Chinese text](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html), cn_04_074, edition 2021-04-29, effective 2021-04-29.

Module `CnLaw/Semantics/Administrative/FoodWaste/MediaDuties.lean`, namespace `CnLaw.Semantics.FoodWaste.MediaDuties`.

Evaluate a single subject and programme or audiovisual item. The user's conduct and the provider's own conduct have separate evidence. Unresolved facts stay distinct from negative findings.

| Provision | Model and proof | Output |
|---|---|---|
| 22(1) | `journalism`, `journalism_criteria`, `quality` | Five media tasks over the review period, with truth and fairness assessed separately |
| 22(2) | `prohibited`, `content_criteria` | Producing, publishing or disseminating material promoting food waste. Reporting on waste alone does not establish promotion |
| 22(3) | `intervention`, `response_order`, `user_only` | A provider detecting a user violation must immediately stop transmission. Serious circumstances also require stopping the information service |
| 30 | `enforcement`, `authority_and_escalation`, `fine_band` | Direct conduct by a radio station, television station or online audiovisual provider, within the proposed department's remit |

The three outputs cover correction and warning, mandatory fine with discretionary power to suspend activities or close for rectification, and acceptance of a proposed fine. Refusal to correct or serious circumstances suffices. The inclusive band is 1000000 to 10000000 fen. Zero represents omission. Responsibility of individuals is assessed separately.

A user violation can require immediate intervention without establishing a direct provider violation. If the provider's own dissemination remains unknown, the model preserves that uncertainty.

### Reproduction

```sh
lake env lean CnLaw/Semantics/Administrative/FoodWaste/MediaDuties.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.FoodWaste.MediaDuties --articles 22 30 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_074
```
