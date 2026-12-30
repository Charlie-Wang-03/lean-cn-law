---

## Education Law · Who acts on a defective certificate?

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), instrument `cn_04_024`. The third amendment was adopted on 29 April 2021 and [took effect](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) on 30 April 2021. Article 82 covers degree certificates, academic qualification certificates and other certificates of academic achievement.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.CertificateConsequences`. Each row concerns one certificate. Missing evidence remains unresolved unless other facts settle the question.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 82(1) | If a school or another educational institution issues the certificate in violation of the Education Law, the education authority or another competent administrative authority must declare it invalid. | `declaration_iff` |
| Art. 82(1) | The authority must also order recall or confiscate the certificate. If invalidity has been declared and confiscation ruled out, an unknown recall order leaves a possible gap unresolved. | `disposition_gap_iff`, `missing_recall_record` |
| Art. 82(1) | Unlawful proceeds, if any, must be confiscated. Disciplinary measures concern each directly responsible supervisor or other directly liable person. | `proceeds_iff`, `discipline_iff` |
| Art. 82(1) | Serious cases trigger measures concerning qualifications. Suspension of the relevant admissions eligibility lasts one to three years inclusive. Revocation of admissions and certification qualifications needs separate assessment. Seriousness and unlawful proceeds are tested independently. | `qualification_iff`, `suspension_bounds`, `separate_measures` |
| Art. 82(2) | For organisations or individuals outside paragraph 1, making, selling or issuing counterfeit certificates qualifies. A public security violation and a crime are separate external findings for a police penalty and criminal liability respectively. | `supply_iff`, `supplier_consequences_iff` |
| Art. 82(3) | The issuer revokes a certificate obtained through fraud or other improper means. Fraud by the recipient alone does not settle whether the issuer violated the law. | `revocation_iff`, `fraud_does_not_settle_issuance` |
| Art. 82(3) | Buying or using a counterfeit certificate incurs a police penalty under this provision if the conduct constitutes a public security violation. | `buyer_or_user_iff` |
| Art. 82(1)–(3) | All nine models point to the applicable instrument, edition, article and paragraph. | `certificate_sources` |
