## 工业节能技术政策与机组新建禁令

模块 `CnLaw.Semantics.Ecology.EnergySaving.UnitPlanning`，命名空间 `CnLaw.Semantics.EnergySaving.UnitPlanning`。

[《中华人民共和国节约能源法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html)（`cn_07_011`）按[第二次修正决定](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)于2018-10-26公布施行。

每次核对同一事项和考察期。单项事实缺证或证据冲突时记为待核。确认主管部门与行业范围后才判断制定程序。未命中新建禁令不能推导建设许可。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 30(1) | 七类明列行业中任一类即可确立范围，另有相反认定时待核。未匹配名称仍可凭主要耗能行业认定纳入。国务院管理节能工作的部门已制定政策，未会同国务院有关部门时程序仍不齐备。 | `energy_industry_named`、`energy_industry_open`、`energy_policy_procedure`、`energy_policy_joint_required` |
| 33(1) | 燃煤发电、燃油发电、燃煤热电任一分类成立即可。以燃油发电机组为例，新建且不符合国家规定才命中，合规性不明则待核。明确非新建即不命中本条。 | `energy_generator_scope`、`energy_generator_ban`、`energy_generator_oil` |

行业认定、主管部门职责与会同事实、机组是否符合国家规定均需另行核实。未评价第30条推动企业节能技术改造的工作。
