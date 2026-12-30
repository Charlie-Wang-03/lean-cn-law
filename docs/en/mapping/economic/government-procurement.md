# Government procurement in China

Which bids enter the price benchmark, who may be recommended, and when must the evaluation stop? This topic follows the same procurement from method selection to remedies and liability. Amounts and scores are exact. Each function states its unit. Convert yuan to fen before comparing with an existing fen-based ledger.

The [article record](../../../../data/government_procurement/coverage.csv) lists 500 rows across 17 instruments. It distinguishes 92 modeled rows, 352 partial rows and 56 context rows. [National evidence](../../../../data/semantic_coverage/government-procurement.json) lists proofs for 81 articles of the Government Procurement Law, including partial models. The original table lists Articles 1, 3, 9, 13, 14, 39 and 87 as context. See the [four proofs on Articles 31 and 39](../../../../data/semantic_coverage/procurement-single-source.json) discussed below and the [principles and duties](gov-procurement-completion.md). Supplementary instruments do not add national statutes.

## Sources and review entry points

- [Government Procurement Law](https://guangdong.chinatax.gov.cn/gdsw/czsw_zfcg/2019-06/14/content_7b3cd6a08023458ba310e5664c752cea.shtml) (GPL, amended 31 August 2014) and [Implementing Regulations](https://www.mof.gov.cn/zhengwuxinxi/zhengcefabu/201502/t20150227_1195516.htm) (GPR, effective 1 March 2015).
- [Ministry of Finance Order 87](https://www.mof.gov.cn/gp/xxgkml/tfs/201707/t20170718_2652766.htm) (effective 1 October 2017), [Order 94](https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm) (effective 1 March 2018) and [low-price notice](https://gks.mof.gov.cn/guizhangzhidu/202601/t20260121_3982332.htm) (CK26002, effective 1 February 2026).
- [Code, version and official URL for each instrument](../../../../data/government_procurement/sources.csv). The 24 entries include seven additional sources for linked procedures. The Chinese evidence retains official titles and distinguishes clauses within a notice from numbered articles.

| Source | What changes the outcome? | Lean proof |
|---|---|---|
| GPL 2, 4, 26–32 · GPR 7, 25, 28 | Two additions can each fall below the tender threshold but jointly exceed it. Check category, fiscal year, authorization and budget adjustments. | [`topUp_meets_split`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Route/Methods.lean) |
| GPL 22–25 · GPR 18, 20 | Only the designer’s subsidiary bids. The narrow exclusion does not reach it on that fact alone. Check affiliation and other restrictions independently. | [`designer_affiliate_gap`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Party/Joint.lean) |
| GPL 34–35 · MOF87 27, 47 | Committee size, odd membership and the minimum number of experts are separate conditions. The expert floor rounds up. | [`feasiblePanel`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Tender/Panel.lean) |
| MOF87 31, 54–55, 57, 59 | On the same screened roster, exact scores on a positive common scale give the existing brand pool when no preference applies. A tie still requires a decision. | [`brand_pool_iff`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Agreement.lean) |
| MOF87 60 · CK26002 II | Compare the mean, second-lowest price and ceiling separately. A committee finding is a separate input. A trigger starts review. | [`trigger_iff`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/LowPrice.lean) |
| CK2046 9 · CK2219 II · GB2534 III | Once eligibility and the product are established, overlapping identities do not duplicate one preference. Contract amounts stay separate. | [`multi_identity_single`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Policy/Stack.lean) |
| GPL 36–37, 77 · GPR 74 · MOF87 37 | Objective bid links and independently established conduct are distinct inputs. Links alone do not entail a fine in this model. | [`penalty_ignores_links`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Collusion/Effect.lean) |
| GPL 31(3), 46–50 | Separate the two routes. For supplements compare the same original amount against all chargeable entries in that ledger. | [`supplement_ledger`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Agreement.lean) |
| GPL 52–58 · GPR 53–58 · MOF94 17, 26–28, 42 | Signing, challenge, complaint, handling and suspension use different clocks. Check delivery, working days and rollover assumptions. | [`pause_cannot_span`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Cross/Timeline.lean) |
| GPL 71–82 · GPR 68 · MOF94 36 | With no reply and no aggravation, the warning conditions differ. Review both readings. | [`unanswered_two_routes`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Formal/ContestCore.lean) |
| GPL 36 · GPR 25 · MOF87 31 · CO 3 | Three witnesses compare counts, warnings and permitted procurement methods. Each theorem specifies its domain. | [`brand_count`](../../../../CnLaw/Semantics/Economic/GovernmentProcurement/Readings.lean) |

## Evidence limits

Read the definitions together with the hypotheses. An agreement theorem only covers the common domain of two models. Judgments about evidence, unlawfulness, the seriousness of conduct, calendar exceptions and policy eligibility remain inputs. [Examples and replication](../../topics/economic/government-procurement.md) · [Legal review queue](../../topics/economic/government-procurement-review.md) · [Case checks](../../topics/economic/government-procurement-cases.md).

## Grounds for single-source procurement and duties when using it

Module `CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh3To4`, namespace `CnLaw.Semantics.Economic.GovernmentProcurement.NormVerifyCh3To4`.

[Government Procurement Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_47b5807c40c040368eb5f13b489d6c43.html), Articles 3, 31 and 39, while the 31 August 2014 revision applies. Check statutory scope and party status first. Prior approval under Article 27 and other procedures require separate checks.

| Articles | Checks for the same transaction | Theorem |
|---|---|---|
| 31, 39 | For goods or services, cumulative additions in fen exceeding 10% of the original contract amount rule out only the third ground. Check sole supply or an unforeseeable emergency preventing purchase elsewhere. Given actual use, compliance with principles, quality assurance and a reasonable price, the implementation result tracks bilateral agreement on that price in all three states. | `art31_over_cap_art39_agreement` |
| 3, 31, 39 | With emergency and additions excluded, sole supply and actual use remain separate. Given the other three principles, quality assurance and price reasonableness, the strict reading also checks fair competition. The adapted reading omits that factor. Both check actual use and agreement. Both await legal review. | `art31_ground_art39_readings` |
| 39 | The purchaser and supplier share the duty. Removing bilateral agreement prevents decoding. With the text intact, insufficient evidence leaves agreement undetermined. | `art39_duty_fields` |
| 39 | Under either reading, evaluating principles, project quality assurance, agreement and reasonableness of the same price together with actual use matches the existing three-state result. A negative result due to non-use implies no finding of illegality. | `art39_decoded_compliance` |

The threshold introduction in Article 27 falls outside the extracted quotations. In Article 37 the quotation names the approving authorities, but the structured approval requirement omits them. Both passages remain mapped to the source and await verification. The Article 39 checks do not establish prior approval.
