# Shareholder inspection: improper purpose and charter restrictions

Module `CnLaw.Semantics.CivilCommercial.Company.InspectionPurposeBoundary`, namespace `CnLaw.Semantics.CompanyLaw.InspectionPurposeBoundary`.

Articles 8–9 of the [2020 amended Interpretation IV](https://ayzy.hncourt.gov.cn/public/detail.php?id=17729): the original, Judicial Interpretation No. 16 of 2017, was adopted December 5, 2016, published August 25, 2017 and effective September 1, 2017; the [amending decision, No. 18 of 2020](https://www.court.gov.cn/fabu/xiangqing/282631.html), adopted December 23, 2020, took effect January 1, 2021. The model uses the existing pending identity `spc-company-interp4-2020` and edition key `2021-01-01`; it is neither a national-law registration nor complete NormVerify coverage. Later changes and temporal application require separate verification.

The four grounds in article 8 are assessed separately. Competition combines operating for oneself or others with a substantial competitive relationship to the company's main business; charter and unanimous exceptions apply only to that ground. The second ground combines the purpose of informing others with inspection of accounting books, and possible harm is separate. The third separately represents the three-year window, past inspection of books, communication to others, and harm to the company's lawful interests. Timing, causation and evidentiary weight are assessed externally; same-day and leap-year boundaries are not resolved. Other improper purposes require independent assessment. Article 9 separately addresses substantive deprivation of the statutory right and the company's reliance on it to refuse; rejecting this defense does not decide the entire claim or other defenses. Company type and evidence constrain only the article 8 output.

`established_components` and `negated_components` characterize both outputs in order for all facts; `pending_components` describes the remaining states. `prior_harm_controls` and `exception_is_local` check unknown harm, inspection and evidence and the scope of exceptions. Strong three-valued conjunction and disjunction are modeling assumptions, not determinations in individual cases. The interpretation refers to old Company Law articles 33 and 97; the amended [Company Law](https://cicc.court.gov.cn/html/1/380/385/12910.html) article 57, temporal transition and accounting vouchers require separate legal review; no complete national-law coverage is asserted.

| Provision | Boundary | Theorems |
| --- | --- | --- |
| Articles 8–9 | Established, negated and undetermined outputs are assessed separately; neither decides the final claim. | `established_components`, `negated_components`, `pending_components` |
| Article 8(3) | Unknown harm and inspection separately affect this ground. | `prior_harm_controls` |
| Article 8(1) | The charter exception affects competition only; other grounds may still apply. | `exception_is_local` |
| Sources | Edition, provision, quotation and supporting source. | `source_identity`, `source_mismatch`, `source_quotations`, `supporting_identity` |
