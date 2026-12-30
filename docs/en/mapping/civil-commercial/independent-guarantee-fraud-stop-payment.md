# Fraudulent demand under independent guarantees (incomplete candidate)

Module CnLaw.Semantics.CivilCommercial.IndependentGuarantee.FraudStopPayment, namespace CnLaw.Semantics.CivilCommercial.IndependentGuarantee.FraudStopPayment.

The Supreme People's Court Provisions on Several Issues Concerning the Trial of Independent Guarantee Disputes, Fa Shi [2016] No. 24, took effect on 1 December 2016. This model cites the 23 December 2020 revision. `spc-fashi-2016-24` is a pending custom key, not a national statute registration or NormVerify projection. Current validity and temporal application need independent review.

- `fraud` models the five alternative article 12 situations; their factual and legal elements are determined externally.
- `application` represents article 13's applicant, discovery, stage and jurisdiction requirements; it does not grant the application.
- `stop` returns article 14 paragraph 1's necessary conditions, paragraph 3's good-faith payment and same issuer recourse guarantee exception, paragraph 2's breach-only ground, and article 20's final judgment condition. Necessary conditions do not guarantee an order. Unknown is not false; the two evidentiary standards are distinct.
- `procedure` represents article 16's written ruling after acceptance, immediate enforcement, discharge after the period without a lawful claim or arbitration, and article 17's examination and inquiry after receiving a review request. Expiration is externally assessed; the separate review model is described below.

`fraud_spec`, `application_spec`, `necessary_spec`, `exception_spec`, `breach_spec`, `judgment_spec` and `procedure_spec` specify complete three-valued expressions. Examples distinguish unknown from false and the guarantee relationship; they do not replace independent legal review or repository-wide checks. Courts retain their legally assigned assessment of evidence and facts.

Sources: [2016 Supreme People's Court text](https://www.court.gov.cn/zixun/xiangqing/31291.html); [official government reproduction of the 2020 revision](https://www.quanzhou.gov.cn/zfb/xxgk/zfxxgkzl/fgwj/sfjs/202110/t20211022_2638134.htm). See also the [Supreme People's Court revision and republished text](https://www.court.gov.cn/fabu/xiangqing/282631.html); subsequent amendments and temporal application still need review.


## Partial follow-up

`procedure` now requires a timely, lawful fraud claim or arbitration for the 30-day exception to discharge; a late filing does not establish that fact, and an unknown filing time remains unknown. Its individual projections have specifications. `review` separately models the party's objection, same court and timeliness, non-suspension during review, and examination after receipt. Outputs describe normative triggers, not actual judicial acts. `procedure.reviewPending` itself remains unused.

The 48-hour period follows acceptance; the 30-day period follows the stop order; the ten-day review application period runs from service, and the ten-day examination period follows receipt. `withinCount` only compares already legally counted units. It is not connected to the article 16 procedure and does not compute calendar dates, inclusion of the starting day, holidays, or extensions. The source specifications fix the complete identity, edition, article, paragraph and quotation for each primary and supporting source, including supporting order. They are separate from the universal output specifications and do not establish that a quotation matches the official text. Full deadline modeling, comprehensive mutation tests, legal review, current-version verification, live deduplication and the formal pipeline remain outstanding.

`reviewCounted` supplies the legally counted application ordinal to `review`. Its first output retains the examination-and-inquiry obligation trigger (receipt); its separately reported second output means only that the application was received and the supplied examination time is within ten days. For receipt established, day 11 gives an established trigger and a negated time status; an unknown day gives an established trigger and an undetermined time status. Neither time status says that the obligation has expired or that the court actually performed it. The model does not calculate dates, starting-day treatment, holidays, or extensions. Article 17 paragraph 2 is the supporting source for these outputs; `review_counted_obligation_spec`, `review_counted_late_distinction`, and `review_counted_unknown_distinction` specify the distinctions.
