# Patent cessation and public-interest alternative

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentCessationPublicInterest`, namespace `CnLaw.Semantics.PatentCessationPublicInterest`.

`CnLaw.Semantics.PatentCessationPublicInterest` models Article 26 of the Supreme People's Court Interpretation (II) on application of law in patent infringement disputes, in the [2020 amended text](https://ipc.court.gov.cn/zh-cn/news/view-6238.html). The original Fa Shi [2016] No. 1 was adopted on 25 January 2016 and took effect on 1 April 2016; the [amendment decision Fa Shi [2020] No. 19](https://www.court.gov.cn/xinshidai/xiangqing/282641.html) was adopted on 23 December 2020 and took effect on 1 January 2021. The edition key `2020-12-23` records adoption of the amendment, not its effective date. Later changes and case-specific temporal application require further verification.

The interpretation is not registered in the baseline corpus. `patent_infringement_interpretation_2` is a pending key shared with the pending procedure topic, not a national statute identifier. No national statutory coverage or complete NormVerify projection is claimed.

Facts about infringement, request, national and public interests, and the court's choice are external inputs. The ordered pair expresses the conditional grounds for supporting cessation and ordering corresponding reasonable fees. `components` and `negated_components` characterize each status; `output_pair` fixes the complete ordered result. Undetermined facts are not negated. An established public interest alone does not compel the court to select the alternative. The model does not calculate fees, decide other liability, or determine actual judgments.

Article 25's lawful-source and paid-consideration exception is treated separately in `PatentLawfulSource`. This model does not resolve priority or interaction where both provisions apply. Legal interpretation, facts, temporal application and fee reasonableness require independent review.
