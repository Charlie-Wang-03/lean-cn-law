---

## Anti-Food Waste Law · Canteens and food business operators

Module `CnLaw.Semantics.Administrative.FoodWaste.Enforcement`, namespace `CnLaw.Semantics.FoodWaste`.

The [PRC Anti-Food Waste Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html)
(`cn_04_074`) was adopted and promulgated on 2021-04-29 and took effect that day under Article 32.
The [module](../../../../CnLaw/Semantics/Administrative/FoodWaste/Enforcement.lean)
uses `CnLaw.Semantics.FoodWaste`. Each query concerns one party, one act and one prospective
enforcement department. Facts may be established, negated or undetermined.

| Provision | Test and limits | Theorems |
|---|---|---|
| Art. 8(1) | An entity with a canteen must both adopt and implement measures. Either confirmed omission breaches this duty. | `measures_breach_iff` |
| Art. 8(3) | The canteen may post or place signs in a conspicuous location. Wasteful conduct calls for both timely reminders and timely correction. | `canteen_breaches_iff` |
| Art. 29 | A department designated by a local government at or above county level orders correction and issues a warning. Given the entity and designation, adoption with unknown implementation leaves the result open. Confirmed non-implementation suffices even if adoption is unknown. | `warning_iff`, `implementation_boundary` |
| Art. 28(3) | If a food operator causes serious food waste during production or business operations, the market regulator or a designated department of a local government at or above county level orders correction. Only refusal triggers a fine of CNY 5,000 to 50,000. | `correction_iff`, `fine_iff`, `fine_edges` |

Synthetic Article 28(3) tests use fen. With designation alone and all fine conditions met, 0 (omission), 1, 499999 and 5000001 fail, while 500000, 500001, 4999999 and 5000000 pass. With market-regulator status alone and the underlying violation established, unknown or negated refusal leaves the minimum proposal undetermined or negated respectively. The correction order stands in both cases.

**Review limits** Whether a signage or intervention lapse shows failure to implement measures depends on the measures and evidence of execution. Severity, causation and refusal require external findings. Separate results do not settle cumulative penalties or relief. All three paragraphs of Article 8 and Article 29 are mapped to the statutory text. The model does not decide compliance with procurement and meal planning under Article 8(2) or other untested duties. The existing [Articles 10 and 28 lead](../../../../reports/national_300_semantic_audit/04_administrative.md#L992) and [Articles 22 and 30 lead](../../../../reports/national_300_semantic_audit/04_administrative.md#L416) remain open for review.

### Can a restaurant that reminded customers to order moderately receive a warning for missing menu details?

The [promulgation order](https://wb.flk.npc.gov.cn/flfg/PDF/7855f9007baf46bdafa3cdfae32039a4.pdf#page=1) and [official text](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html) identify the 2021-04-29 edition. Each sentence of Article 10 and each paragraph of Article 28 has its own projection.

| Provision | Test | Theorems |
|---|---|---|
| Art. 10(1), sentences 1 and 2 | Platforms must conspicuously prompt moderate ordering. Restaurants serving through a platform must give customers information on the page. Under the alternative reading used here, portion, specification, suggested party size or other adequate information suffices. Adequacy is assessed externally. | `delivery_criteria` |
| Art. 28(1) | A market regulator or designated department of a local government at or above county level orders correction and warns a restaurant for failing to give an active reminder. A platform acting solely as such falls outside both readings even if it breaches sentence 1. Check any restaurant role separately. | `reminder_routes`, `page_effect`, `reminder_disagreement` |
| Art. 28(2) | The same authority test applies. Inducing or misleading customers into excessive orders causing obvious waste triggers correction and a warning. Refusal triggers a mandatory fine of 100000 to 1000000 fen inclusive. | `excess_action`, `excess_range` |
| Art. 28(3) | The production rule above lists correction without a warning. Refusal triggers a fine of 500000 to 5000000 fen inclusive. | `production_first`, `production_status` |

Article 7(1)(2) addresses active reminders. Whether a particular message qualifies is assessed separately. The platform’s prompt does not establish that the restaurant gave a reminder.

Replay the final examples with an online restaurant that actively reminded customers and a designated department. With all four information categories absent, the separate reading yields no warning under paragraph 1. The reading requiring page information as part of online reminders yields a warning. If only other information remains unresolved, the latter result stays open. Providing suggested party size clears both tests. Both readings await review. Missing details alone do not establish inducement, causation or severity.

With misleading conduct alone, designation alone and the other underlying facts established, unresolved refusal leaves a 100000-fen proposal open and rules out 99999 fen. Both cases require correction and a warning. Zero represents omission. Selection within the band, procedural remedies and mitigation remain outside scope. Compare the five records with `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_074 --articles 10,28`.

### Existing amount test for Article 28(2)

Module `CnLaw.Semantics.Administrative.FixedFines.Administrative`, namespace `CnLaw.Semantics.FixedFine.FoodWaste`.

[Existing proofs](../../../../CnLaw/Semantics/Administrative/FixedFines/Administrative.lean) from [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771).

| Provision | Scope | Theorems |
|---|---|---|
| Art. 28(2), backfill | Inducing or misleading consumers into excessive orders causing obvious waste, followed by refusal to correct, carries an ordinary fine of CNY 1,000 to 10,000. | `admissible_iff`, `edges1` |
