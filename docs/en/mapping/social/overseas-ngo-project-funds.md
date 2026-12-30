## What else must be checked when funds pass through a Chinese partner’s account?

Module `CnLaw.Semantics.Social.OverseasNGO.ProjectFunds`, namespace `CnLaw.Semantics.Social.OverseasNGO.ProjectFunds`.

The [Law of the People’s Republic of China on Administration of Activities of Overseas Non-Governmental Organizations in the Mainland of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9b8ae77c383e4756b8e221995d85d375.html) (`cn_06_025`) was adopted on 2016-04-28 and took effect on 2017-01-01 under Article 54. The [amendment reproduced by the Ministry of Public Security](https://ngo.mps.gov.cn/ngo/portal/view.do?p_articleId=270012), adopted on 2017-11-04 and effective on 2017-11-05, removed the accountant qualification requirement from Article 24. Checked on 2026-12-26 against the 2017-11-04 edition in `corpus/national/cn_06_025/source.json`.

A temporary project uses the Chinese partner’s account and spends the funds solely for the agreed purpose. Its books are mixed with another project’s. The transaction clears the account check in Article 22(3) but fails Article 22(2). A subsequent police query of a connected account requires cooperation by the relevant financial institution. Neither mixed books nor a query alone establishes suspected crime or a court freeze.

| Article | Test | Theorem |
| --- | --- | --- |
| 22(1–2) | The office account must be on file with the registration authority. Temporary projects require the Chinese partner’s account, separate books and dedicated use. | `management_paths`, `unresolved_management` |
| 22(3) | The restriction covers domestic project receipts and payments by the NGO, its Chinese partner and individuals. If the route is unknown and only one account qualifies, bypass remains unresolved. | `payment_identity`, `unresolved_account` |
| 23 | Check both registered business scope and area for the office route. Check the cooperation agreement for temporary activities. | `use_paths`, `unresolved_use` |
| 22–23 | Combine management and use within each route. An unknown route fails only when both alternatives fail. | `project_paths`, `unresolved_project` |
| 24 | The office must apply China’s unified accounting system and have its financial reports audited by an accounting firm in China. | `accounting_requirements` |
| 42 | Police may query accounts of entities and individuals connected to the investigation. A query triggers cooperation by relevant financial institutions and financial regulators. | `inquiry_and_cooperation` |
| 42 | For suspected unlawful activity, requesting a court freeze requires approval from the head of the public security organ of a city divided into districts or a higher level of government. Suspected crime invokes criminal procedure. | `approval_boundary`, `freeze_routes` |
| 44 | The State Council’s anti-money laundering authority oversees compliance with anti-money laundering and counter-terrorist financing law during account opening and use. Receipt of NGO funds matters for other domestic entities or individuals, independently of the office and partner categories. | `supervision_scope` |

Evaluate each transaction within one project. The model reads Article 22(3) by the applicable account route and Article 23 by the corresponding basis for use. Split mixed projects by transaction. Missing or conflicting evidence remains unresolved. A definite failure defeats a conjunction. One established alternative suffices for a disjunction. With an unknown route, retain only results shared by both alternatives.

Article 42 confers discretion to query and petition. When criminal suspicion is unresolved the procedure remains open, with the unlawful-funds threshold separately available. Giving the criminal referral display priority is a routing convention. The model leaves competing procedures, freeze decisions, liability and remedies open. Each Article 42 record uses its own quotation. Article 24 retains the full stop between sentences.

A query alone gives police no power under Article 42 to freeze the funds directly. If suspected unlawful activity and qualifying approval are established while criminal suspicion is unresolved, the petition threshold is met but the procedure remains open. Missing approval records leave approval unresolved. Confirmed absence of approval defeats that threshold. A confirmed wrong signer also defeats it even if unlawful activity is still under review.

Run the text precheck from the repository root. Formal whole-article verification requires NormVerify.

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_06_025 --articles 22-24,42,44 --file CnLaw/Semantics/Social/OverseasNGO/ProjectFunds.lean
```
