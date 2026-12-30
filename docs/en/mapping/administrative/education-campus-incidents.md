---

## Education Law · Campus incidents and unsafe facilities

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html) (`cn_04_024`), amended on 29 April 2021 and [effective 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html). Assess conduct, causation, individual responsibility and other legal requirements separately.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.CampusIncidents`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 72(1) | Check whether a group fight or troublemaking disrupted teaching or damaged school premises, grounds or other property. Other conditions for a police penalty and criminal liability require separate findings. | `incident_iff`, `incident_consequences_iff` |
| Art. 72(2) | Unlawful occupation of premises, grounds or other property of a school or another educational institution gives rise to civil liability. | `occupation_iff` |
| Art. 73 | For the same person and hazard, check knowledge of danger, failure to act and resulting casualties or major property loss. Check direct responsibility for that hazard. | `danger_iff` |
| Art. 73 | Criminal liability requires the applicable elements of a crime. Major property loss alone cannot establish a particular offence. | `criminal_conditions_iff`, `property_loss_alone` |
| Art. 73 | At least one complete match is necessary for a positive result. Ruling out the statutory conditions across all sites requires a complete inventory with each row ruled out. | `one_record_required`, `exclusion_requires_complete` |
| Art. 73 | An unconfirmed inventory with no established row leaves the question open. Knowledge at one site cannot be transferred to a different site. | `unconfirmed_inventory`, `separate_sites` |
| Art. 83 | Civil liability requires a breach of the Education Law infringing the lawful interests of a teacher, learner, school or other educational institution and causing loss or harm. | `civil_liability_iff` |
| Arts. 72 and 83 | An established occupation of school grounds can meet Article 72(2) while evidence of loss or harm remains necessary under Article 83. | `occupation_and_harm` |
| Arts. 72, 73 and 83 | Check the article, paragraph and edition cited by each of the seven tests. | `incident_sources` |
