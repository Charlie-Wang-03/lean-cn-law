---

## Yellow River Protection Law · Deep groundwater for agricultural irrigation

[PRC Yellow River Protection Law](https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml), adopted on 2022-10-30 and effective from 2023-04-01 under Article 122. The text and punctuation of Article 55(1) and Articles 111 and 116 match the pinned mirror `lexifina/china-law@8cfb75cf`. Module `CnLaw.Semantics.Ecology.YellowRiver.Irrigation`, theorem prefix `CnLaw.Semantics.YellowRiver.Irrigation`.

| Provision | Question and boundary | Theorems |
| --- | --- | --- |
| Article 55(1), last sentence | The same withdrawal must occur in the basin, draw deep groundwater and serve agricultural irrigation. A disproved element rules out this prohibition. An unknown aquifer leaves the result open if the other elements hold. | `ban_iff` |
| Article 116 | A violation requires an order to rectify within a time limit. Serious cases also require revocation of the water withdrawal permit without waiting for the deadline to pass. | `orders_iff` |
| Article 116, both tiers | The ordinary tier allows omission of a fine or a fine up to CNY 100,000. Serious cases require CNY 100,000 to 500,000. An amount within range still requires the underlying violation. | `omission_iff`, `bands_iff`, `proposed_iff` |
| Article 116, shared endpoint | For an established violation of unknown severity, only CNY 100,000 fits both tiers. That amount alone cannot settle revocation. Zero and amounts above CNY 500,000 fail both tiers. | `pending_iff`, `shared_endpoint` |

`authorities` and `authorityMapping` identify local government water departments at county level or above, the Yellow River basin management agency and its subordinate management agencies. Jurisdiction, basin location under Article 2, aquifer, purpose and severity require external findings. The reading that rectification applies across both tiers awaits review. The model does not assume a permit exists or address enforcement without one, general mitigation or exemptions, or concurrent rules.

Amounts use fen. `none` means no fine. `some 0` fails the positive amount check. One fen satisfies the ordinary numerical constraint as a computational test only. 9999999 fen falls below the serious tier, 10000001 exceeds the ordinary cap, 50000000 meets the serious cap and 50000001 exceeds it. The shared endpoint alone gives no evidence of a penalty inversion.

**Backfill**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) supplied four unchanged proofs under `CnLaw.Semantics.FixedFine.YellowRiver` in `CnLaw.Semantics.Administrative.FixedFines.Ecology`. Article 111 concerns water projects on the main stem or important tributaries that omit ecological water scheduling from routine operating rules. These proofs cover fines only, leaving correction orders and warnings outside their scope.

| Provision | Fine amount check | Theorems in `CnLaw.Semantics.FixedFine.YellowRiver.*` |
| --- | --- | --- |
| Article 111 | For a covered omission, the ordinary range is CNY 10,000–100,000 and the serious range is CNY 100,000–500,000, both inclusive. | `admissible_iff` |
| Article 111, ordinary tier | Check an omitted fine, both endpoints and amounts one fen outside the range of CNY 10,000–100,000. | `edges1` |
| Article 111, serious tier | Check an omitted fine, both endpoints and amounts one fen outside the range of CNY 100,000–500,000. | `edges2` |
| Article 111, shared endpoint | Only CNY 100,000 satisfies both fine ranges. | `common_positive_iff` |

## Yellow River Protection Law · Ecological water scheduling and proposed sanctions

Module `CnLaw.Semantics.Ecology.YellowRiver.EcologicalDispatch`, Namespace `CnLaw.Semantics.YellowRiver.EcologicalDispatch`.

The [PRC Yellow River Protection Law](https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml) was adopted on 30 October 2022 and took effect on 1 April 2023 under Article 122. All facts concern the same project. Classify the waters separately under Article 121(1)–(3). The main stem includes the course to the sea. An unlisted first-order tributary may still qualify as important.

| Provision | Scope | Theorems |
| --- | --- | --- |
| Article 37, paragraph 3 | A water project on the main stem or an important tributary must omit ecological water scheduling from routine operating rules for this breach to arise. A major lake alone falls outside the duty. Confirmed inclusion rules out the breach even when the waters remain unclassified. | `breach_iff`, `breach_pending_iff` |
| Article 111 | Ordinary fines range from CNY 10,000 to 100,000 and serious fines from CNY 100,000 to 500,000, inclusive. Comparison with the existing model uses fen. Zero records a known omission. | `amount_route`, `amount_iff` |
| Article 111 | Check the breach, the department’s competence, a correction order, a warning and one fine. Any failed check rules out the proposal. Otherwise any unresolved check leaves it pending. Use `none` for missing amount evidence. | `assessment_iff`, `missing_amount` |
| Article 111 | Both tiers admit CNY 100,000. At that amount unresolved competence still matters, and omitting either measure defeats the proposal. With all other requirements met, the two severity findings give different outcomes exactly within CNY 10,000–500,000 excluding CNY 100,000. | `common_endpoint`, `severity_decisive` |

The three sentences of Article 37, paragraph 1 distinguish central and provincial consultation and consideration of views, two provincial filings and scientific assessment. Paragraph 2 assigns responsibility for organizing preparation and implementation of the plan. These projections identify requirements only. A failure under either paragraph or a shortfall in discharge cannot establish omission from the operating rules.

The extracted actor in Article 111 identifies only the relevant departments. The projection restores the allocation of responsibilities from the quotation. Actual competence needs separate evidence. Applying both measures in serious cases while replacing only the fine range remains subject to legal review. The check excludes local discretion standards, mitigation, procedure and enforcement. Rejecting a proposal leaves liability open.
