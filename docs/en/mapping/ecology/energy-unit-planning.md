## Industrial energy policy and restrictions on new generating units

Module `CnLaw.Semantics.Ecology.EnergySaving.UnitPlanning`, namespace `CnLaw.Semantics.EnergySaving.UnitPlanning`.

The [Energy Conservation Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html) (`cn_07_011`) as [amended for the second time](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html) was promulgated and took effect on 2018-10-26.

Each test concerns a single matter and period. Conflicting or missing evidence on a fact leaves it unresolved. The procedure test requires a confirmed lead department and industry scope. Failure to trigger the construction ban grants no permission to build.

| Provision | Question and boundary | Proof |
| --- | --- | --- |
| 30(1) | Any of the seven named industries qualifies unless contrary evidence calls for review. Without a name match, separate evidence of major energy consumption can establish coverage. Adoption by the State Council department responsible for energy conservation without participation of the relevant State Council departments fails the procedure test. | `energy_industry_named`, `energy_industry_open`, `energy_policy_procedure`, `energy_policy_joint_required` |
| 33(1) | Any one of the three categories suffices. For an oil-fired generating unit, the ban applies to new construction that fails national requirements. Unknown compliance leaves new construction unresolved. A confirmed absence of new construction rules out this ban. | `energy_generator_scope`, `energy_generator_ban`, `energy_generator_oil` |

Industry classification, departmental remit and participation, and compliance with national requirements need independent evidence. Article 30 efforts to promote technical upgrades are outside this test.
