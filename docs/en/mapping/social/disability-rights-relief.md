## Complaints, remedies and assistance for persons with disabilities

[Law of the PRC on the Protection of Persons with Disabilities](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html) ([amendment effective 2018-10-26](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm), `cn_06_004`). Module and namespace `CnLaw.Semantics.Social.DisabilityRehabSecurity.RightsRelief`.

| Provision | Conditions and limits | Theorems |
| --- | --- | --- |
| 59.1 | A person with a disability whose lawful rights or interests are infringed may complain to a disability organization. The organization must safeguard those rights and may request investigation by a relevant department or unit. An unsuitable recipient leaves the duty intact. | `complaint_iff`, `complaint_negated`, `advocate_negated`, `protection_iff`, `individual_request_iff` |
| 59.1 | For a matter before a relevant department or unit, both lawful investigation and handling, and a reply, are required. If handling is complete but the reply is unverified, any shortfall remains unresolved. | `outstanding_iff`, `handling_negated`, `response_pending` |
| 59.2 | The organization must support a person with a disability who needs help protecting their rights through litigation. Financial hardship is no additional condition here. | `support_iff`, `support_negated` |
| 59.3 | For harm to a specific group of persons with disabilities, the organization may request action by a relevant department. Being a relevant unit alone is insufficient under this paragraph. | `group_iff`, `group_negated`, `unit_only` |
| 60.1 | Requests for departmental handling, arbitration applications and court actions each have their own legal conditions. They share the infringement condition with complaints. No prior complaint is required here. One established route suffices. | `access_iff`, `access_negated`, `direct_negated`, `direct_exists` |
| 60.2 | Financial hardship or another reason must be linked to actual need. Check legal aid and judicial relief separately, including the duties and performance of the local legal aid institution or court. Organizational support is assessed independently. | `assistance_iff`, `aid_excluded`, `support_without_aid`, `unmet_iff`, `unmet_negated` |

Missing or conflicting evidence remains unresolved. The model checks current performance and leaves deadlines, liability, interaction between proceedings, admissibility and outcome open.
