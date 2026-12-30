## 测绘法下基准站未报备案和技术不达标，哪些后果要等逾期？

[《中华人民共和国测绘法》及主席令第67号](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201704/t20170427_780686.html)，2017-04-27 第二次修订，2017-07-01 施行（第68条）。`cn_04_018`，模块与命名空间 `CnLaw.Semantics.Administrative.SurveyingMapping.ReferenceStation`。

某地面固定站长期连续观测卫星导航信号，只经通信设施定时向数据中心传送观测数据。建设单位确认未报备案，建设又确认不符合国家要求。两项整改决定的期限是否已满尚待核实。此时两项警告和限期改正均已触发。第53条罚款待核，第54条罚款区间已能确定，相关设备没收待核。见 `unresolved_deadline`。

| 条款 | 判断 | 公开定理 |
| --- | --- | --- |
| 13(1) | 建设单位向国务院或省级主管部门按国家有关规定备案。程序有瑕疵时保留是否未报的问题。 | `filing_required_iff`, `filing_compliant_routes`, `missing_iff`, `missing_negated_iff`, `filing_routes`, `defective_submission` |
| 13(1) | 国务院主管部门须汇总全国备案并定期向军队测绘部门通报。 | `notification_iff` |
| 13(2) | 地面固定站长期连续观测卫星导航信号，经通信设施向数据中心实时或定时传送观测数据。 | `station_iff`, `station_negated_iff`, `transmission_boundary` |
| 14(1) | 标准与要求均须满足。危害国家安全单独判断，不能据此自动推断技术不合格。 | `breach_iff`, `breach_negated_iff`, `security_breach_iff`, `security_independent` |
| 14(2) | 建设和运维单位均须建立数据安全保障制度并遵守保密法律、行政法规。 | `safeguards_iff` |
| 14(3) | 县级以上主管部门会同本级其他有关部门加强规范和指导。 | `guidance_iff` |
| 53(1) | 未报触发警告、责令限期改正。逾期不改才罚 10 万至 30 万元。没有决定不能从时间流逝推导逾期。 | `filing_fine_iff`, `no_order`, `unresolved_deadline` |
| 54(1) | 仅运维也适用。不达标即警告、责令限期改正、没收违法所得和测绘成果，并罚 30 万至 50 万元。逾期不改再没收相关设备。 | `technical_fine_iff`, `equipment_iff`, `timely_correction`, `maintenance_only` |
| 54(1) | 与第53条分别适用时，两档唯一共同金额为30万元，外侧差一分即出界。 | `common_endpoint`, `cent_limits`, `compared_fines` |
| 13(1)、14(2)–(3) | 汇总与通报、安全制度与保密、会同规范与指导分别核实。每组中任一项确认未履行，该组即未全部履行。 | `compliance_negated_iff` |
| 53(1)、54(1) | 首轮措施与人员责任分别核对。无整改决定、尚未届满或按期改正，均排除相应的逾期后果。 | `initial_and_personal_measures`, `consequences_negated_iff` |
| 53(1)、54(1) | 报送情况待核，技术标准已满足但是否符合国家要求待核时，两项首轮措施均待核，两档金额均无法判断。 | `unresolved_evidence` |

每项决定分别输入下达、期限届满、是否按期改正。是否按期由外部核定。第53、54条处分按独立分句理解，须核直接负责的主管人员或其他直接责任人员身份。第54条刑责另须外部确认构成犯罪。只判断法条触发，未裁断处分分句是否承接逾期条件的其他读法、违法竞合、具体罚额、执行和救济。区间沿用同目录 `PenaltyTiers` 的施行日键和整数分闭区间。无区间时须另看触发三态。

逐款投影按修订日键核对固定语料。第13条第一款第一句抽取记录 i_18[0] 的原引文含“按照国家有关规定”，结构化行为字段缺此限定。`filing` 单独核对合规性，精确解码只证明与现有字段匹配。第14条第一款的义务记录引文包含禁令，禁止记录只引禁令。各按自身引文定位，不能把两段相接当作原文。

在仓库根目录复现叶模块和文本预检，正式整条结论另由 NormVerify 生成。

```sh
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_04_018 --articles 13 14 53 54 --file CnLaw/Semantics/Administrative/SurveyingMapping/ReferenceStation.lean
lake env lean CnLaw/Semantics/Administrative/SurveyingMapping/ReferenceStation.lean
```
