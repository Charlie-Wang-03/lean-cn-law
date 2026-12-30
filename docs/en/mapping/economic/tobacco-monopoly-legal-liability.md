---

## Tobacco Monopoly Law | Legal Liability, Administrative Remedies and Supplementary Provisions

[PRC Tobacco Monopoly Law](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html) (`cn_05_010`, third amendment promulgated and effective 2015-04-24). [Semantic module](../../../../CnLaw/Semantics/Economic/TobaccoMonopoly/LegalLiabilityAndProcedures.lean) `CnLaw.Semantics.Economic.TobaccoMonopoly.LegalLiabilityAndProcedures`, namespace `CnLaw.Semantics.Economic.TobaccoMonopoly.LegalLiabilityAndProcedures`.

| Provision | Executable Model and Verified Conclusion | Public Theorems |
| --- | --- | --- |
| Art. 28 | Unauthorized leaf purchase triggers tobacco authority fine plus mandatory 70% purchase (exact integer cents) at seizure-province prior-year average price; huge quantities escalate to confiscation of leaf and illegal gains. | `art28_penalty_and_price_iff` |
| Art. 29(1)–(2) | Para. 1 covers unpermitted or over-quota transport (fine plus discretionary 70% purchase, escalating to confiscation when serious); para. 2 carrier penalty requires subjective knowledge (`明知`), unlike Art. 21 (para. 3 remains in `QuantityLimits`). | `art29p1_transport_penalty_iff`, `art29p2_carrier_scienter_iff` |
| Art. 30 | Proves statutory penalty asymmetry: unlicensed tobacco product manufacturing triggers mandatory closure and mandatory fine, whereas unlicensed auxiliary-good manufacturing triggers cessation and discretionary fine. | `art30_product_vs_auxiliary_asymmetry` |
| Art. 31 | Unlicensed wholesale of tobacco products triggers tobacco authority closure/cessation, confiscation of illegal gains, and mandatory fine. | `art31_unlicensed_wholesale_iff` |
| Art. 32 | Unlicensed retail of tobacco products triggers AIC cessation, confiscation of illegal gains, and mandatory fine. | `art32_unlicensed_retail_iff` |
| Art. 33 | AIC penalties for unregistered-trademark production/sales (para. 1) and counterfeit-trademark infringement cessation, damages, discretionary fine, and criminal liability (para. 2). | `art33_trademark_liability_iff` |
| Art. 34 | Printing tobacco trademark labels without provincial AIC designation (violating Art. 20) triggers AIC destruction of labels, confiscation of illegal gains, and mandatory fine. | `art34_illegal_printing_iff` |
| Art. 35 | Reselling monopoly goods splits into criminal liability vs. minor non-criminal AIC confiscation and discretionary fine; staff abusing office receive aggravated punishment. | `art35_reselling_liability_iff` |
| Art. 36 | Forging, altering, or trading monopoly licenses or transport permits triggers criminal liability, with aggravated punishment for staff abusing office. | `art36_document_forgery_iff` |
| Art. 37 | Smuggling monopoly goods splits into smuggling crimes vs. minor non-criminal Customs confiscation and discretionary fine; staff abusing office receive aggravated punishment. | `art37_smuggling_liability_iff` |
| Art. 38 | Tobacco authority inspection power and strict split between violent/threatening obstruction (criminal liability) and non-violent refusal/obstruction (public security penalties). | `art38_inspection_obstruction_iff` |
| Art. 39 | Court and case-handling staff privately dividing confiscated tobacco products face criminal liability (para. 1), while purchasing them triggers return orders and discretionary administrative sanctions (para. 2). | `art39_confiscated_misconduct_iff` |
| Art. 40 | Staff malfeasance (abuse of power, favoritism, neglect of duty) triggers administrative sanctions and, when serious and criminal, criminal liability. | `art40_staff_malfeasance_iff` |
| Art. 41 | Literal 15-day reconsideration/suit, 60-day reconsideration decision, 15-day post-reconsideration suit boundaries, and conjunctive compulsory-enforcement triggers (cross-statute 15-day vs. 60-day tension remains in `NationalZ3Discoveries`). | `art41_remedy_deadlines_and_enforcement_iff` |
| Art. 42 | State Council rulemaking authority to formulate implementing regulations based on this Law. | `art42_implementing_regulations_iff` |
| Art. 43 | Exact Gregorian effective-date boundary `1992-01-01` and simultaneous repeal of the `1983-09-23` State Council Regulations. | `art43_effective_and_repeal_boundary` |

### Provision-to-Rule Verification (NormVerify) Status

All 16 articles covered here (15 full articles plus Art. 29(1)–(2)) are registered in `scripts/norm_verify_registrations/cn_05_010.json` (projecting 31 faithful records out of 33 corresponding records in `CnLawNational.N.Economic.S010`, while preserving 100% verbatim text mappings across all 16 articles):

- **Complete verification** (10 articles): Arts. 30–32, 34, 36–40, and 43 pass full verbatim text mapping and typed projection verification.
- **Honestly reported as partial** (6 articles due to upstream extraction ceilings or actor/exception defects):
  - **Art. 28 and Art. 29(1)**: Upstream action fields omit `"查获地省级烟草专卖行政主管部门出具的"`; projected mappings narrow to the extracted clauses while retaining the issuer phrase as an unprojected text mapping.
  - **Art. 33(2)**: Upstream extraction merges judicial criminal prosecution (`构成犯罪的，依法追究刑事责任`) under `who = "工商行政管理部门"`; para. 1 is verified while para. 2 stays as an unprojected verbatim text mapping.
  - **Art. 35(1)**: Upstream extraction merges judicial criminal prosecution under `who = "工商行政管理部门"` and places AIC's positive condition (`情节轻微，不构成犯罪`) in `except` (inverting the condition); para. 2 is verified while para. 1 stays as an unprojected verbatim text mapping.
  - **Art. 41(1)**: Upstream quotes truncate the leading 36-character condition and omit `"也可以在"`; both are preserved as unprojected text mappings.
  - **Art. 42**: Upstream action field omits `"根据本法"`; the projected mapping narrows to `"国务院"` and `"制定实施条例"`, leaving `"根据本法"` unprojected.
