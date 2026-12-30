---

## Fisheries Law · Fishing restrictions, juvenile catch and penalty bands

[Fisheries Law of the PRC](https://www.mee.gov.cn/ywgz/fgbz/fl/202609/t20260908_1165306.shtml), revised 2025-12-27 and effective 2026-05-01. The national catalogue uses the effective date for `cn_07_004`. The quotations and Art. 76(1) match the wording and punctuation of `lexifina/china-law@8cfb75cf`. New module `CnLaw.Semantics.Ecology.Fisheries.Catch`, theorem prefix `CnLaw.Semantics.Fisheries`.

| Provision | Test for a single fishing operation | Theorems |
| --- | --- | --- |
| Art. 44(2), fishing clause | Breaching either an area or season restriction suffices. Check the applicable operations and exceptions before finding a breach. | `closure_iff` |
| Art. 45(2)–(3) | Using banned gear is an independent ground. Mesh size must fall strictly below the applicable minimum. Lists and standards require external verification. No net rules out undersizing. Missing measurements leave it open. | `gear_iff`, `mesh_boundary`, `undersized_status` |
| Art. 45(4) | Cross-multiply shares with positive denominators. Equality is within the cap. Missing measurements or standards leave the result open. | `juvenile_iff`, `juvenile_equal` |
| Art. 78(1), items 1–3 | Any ground triggers confiscation of catch, illegal proceeds and gear plus a fine. Serious cases also require licence revocation and permit vessel confiscation. | `confiscation_iff`, `outside_iff`, `aggravated_iff` |
| Art. 78(1), fines | Ordinary cases require a positive fine up to CNY 200,000. Serious cases carry CNY 200,000–2,000,000 inclusive. Only CNY 200,000 fits both bands when severity is unresolved. | `fine_iff`, `unresolved_band` |
| Art. 84 | Check referrals for lighter, mitigated or no punishment separately using externally verified Administrative Penalty Law grounds. | `referral_iff`, `noPenalty_pending` |

The source mappings cover the three grounds and mandatory confiscation objects in Art. 78(1) and the three referral conditions in Art. 84. Mesh measurements are external inputs. Anonymous examples retain the denominator, fine and catch regressions.

Synthetic tests compare mesh sizes 39 and 40 against 40 units and juvenile shares 20/100 and 21/100 against 1/5. Zero fen denotes omission and one fen is the computational unit. One fen below or above CNY 200,000 excludes the serious or ordinary band respectively. Discretion, final outcomes, aggregation and other paragraphs on navigation, berthing and angling remain outside scope.

**Legal review pending**　[National audit item 46](../../../../reports/national_300_semantic_audit/07_ecological_environment.md#L573) (`10ebf933f47e`) asks who sets the cap. Art. 45(3) does not list juvenile shares. A [Fujian powers and responsibilities list](https://bb.fujian.gov.cn/xxgk/wjgk/202108/W020210825571046661231.pdf#page=5) cites Art. 35(2) of the provincial implementing measures on same-species weight. With 15 kg of juveniles and a hypothetical cap of 1/4, a denominator of 100 kg is within bounds while 50 kg exceeds the cap. Check waters, species, measurement basis and continuing validity locally. No nationwide threshold or legislative defect is inferred.

| Provision | Existing result | Theorems |
| --- | --- | --- |
| [Art. 76(1)](https://github.com/lean-cn-law/lean-cn-law/pull/1771) | Unapproved fishing for listed targets or in a reserve carries CNY 10,000–200,000 or, in serious cases, CNY 200,000–2,000,000. | `CnLaw.Semantics.FixedFine.Fishery.admissible_iff`, `CnLaw.Semantics.FixedFine.Fishery.edges1`, `CnLaw.Semantics.FixedFine.Fishery.edges2`, `CnLaw.Semantics.FixedFine.Fishery.common_positive_iff` |
