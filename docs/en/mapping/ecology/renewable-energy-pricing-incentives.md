---

## Renewable Energy Law · Pricing, economic incentives, and supervision (Articles 19, 22, 23, and 25–27)

[Renewable Energy Law of the PRC](https://www.nea.gov.cn/2011-11/21/c_131260380.htm) (`cn_07_014`), amended on 2009-12-26, [amendment effective](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml) on 2010-04-01. Module [`CnLaw.Semantics.Ecology.RenewableEnergy.PricingAndIncentives`](../../../../CnLaw/Semantics/Ecology/RenewableEnergy/PricingAndIncentives.lean), namespace `CnLaw.Semantics.Ecology.RenewableEnergy.PricingAndIncentives`.

| Article | Rule and public theorems | Effect of changing the facts |
| --- | --- | --- |
| 19 | `evaluateTenderTariff` · `art19_tender_cap_iff`, `art19_applicable_tariff_never_exceeds_benchmark` | The State Council pricing authority determines, adjusts, and publishes feed-in tariffs; projects tendered under Article 13(3) execute the winning bid tariff capped at the paragraph 1 benchmark for the same category (e.g., against a 50-fen benchmark, 45 fen is valid and 51 fen is prohibited). |
| 22 | `evaluateIndependentSystemCost` · `art22_positive_deficit_iff` | State-invested or subsidized public independent renewable power systems charge the same-region classified retail tariff; reasonable operating and management costs exceeding retail revenue yield a positive deficit compensated under Article 20 (e.g., 120 fen minus 100 fen gives 20 fen; no excess gives 0). |
| 23 | `art23HeatGasPricingRule` · `art23_pricing_iff` | Urban-network renewable heat and gas prices are set per pricing jurisdiction following renewable-promotion and economic-reasonableness principles. |
| 25 | `art25PreferentialLoanRule` · `art25_loan_requires_both` | Financial institutions may offer fiscally interest-subsidized preferential loans only when a project is both listed in the national guidance catalog and satisfies credit conditions. |
| 26 | `art26TaxIncentiveRule` · `art26_tax_incentive_iff` | Projects listed in the guidance catalog qualify for statutory tax incentives, with concrete relief governed by State Council implementing rules. |
| 27 | `art27SupervisionRule` · `art27_supervision_duties_iff` | Power enterprises must truthfully and completely record and preserve generation data and accept supervision; power regulators must inspect per prescribed procedures and protect commercial and other secrets. |

All six articles carry verified NormVerify projections. Upstream extraction notes: Article 19(1) merges the publication duty into the pricing authority record; Articles 25–27 populate upstream `scope` with topical labels rather than territorial bounds, matched verbatim in projections.
