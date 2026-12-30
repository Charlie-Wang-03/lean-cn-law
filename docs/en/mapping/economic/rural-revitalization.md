---

## Rural Revitalization Promotion Law · Government reporting and inspections

[PRC Rural Revitalization Promotion Law, Chapter IX, Arts. 70–71](https://wb.flk.npc.gov.cn/flfg/PDF/52371e4997b84dfb8cc8deb27a5c40a9.pdf#page=9) (adopted and promulgated on 2021-04-29, effective from 2021-06-01). All three quoted paragraphs match `lexifina/china-law@8cfb75cf`. Module `CnLaw.Semantics.Economic.RuralRevitalization.Reporting`, theorem prefix `CnLaw.Semantics.RuralRevitalization`.

| Provision | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Art. 70 | Reporting to the same-level people's congress suffices. Reporting only to its standing committee qualifies at county level and above, fails for a township government and remains unresolved for an unknown tier. Reporting to both qualifies. | `local_iff`, `unknown_tier_iff`, `check_local_status` |
| Art. 71(1) | Each local government must report to the government immediately above it at least once each year. A missed year requires complete records with every recipient ruled out. An incomplete empty file leaves the result open. | `year_iff`, `unreported_iff` |
| Art. 71(1) | Two qualifying reports in 2023 cannot offset a missed report in 2024. One confirmed missed year defeats compliance across the years under review. | `annual_iff`, `missed_year` |
| Art. 71(2) | Governments at county level and above periodically inspect governments immediately below them. Skipping a level fails the recipient test. Adjacency alone cannot establish periodicity. | `inspection_iff`, `inspection_status` |

All tests concern work to promote rural revitalization. Same-level reporting cannot replace annual upward reporting. External evidence determines local government status, applicable years (at least one), report attribution and adjacent levels. The annual requirement in Art. 71(1) does not carry over to Art. 70 or Art. 71(2). The inspection cycle and the first reporting year after enactment await legal review. No finding of illegality, liability or legislative defect follows.
