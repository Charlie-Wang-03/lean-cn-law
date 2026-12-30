## 特种设备使用现场如何配置人员、检查设备和报告风险

模块 `CnLaw.Semantics.Social.SpecialEquipment.OperationalChecks`，命名空间 `CnLaw.Semantics.Social.SpecialEquipment.OperationalChecks`。

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（`cn_06_022`）于 2013-06-29 通过并公布，2014-01-01施行。

每次核同一设备、同一事项。首项事实核主体及场景，明确不适用或尚未核实均返回待核，不据此认定免责。并列必备条件有一项明确缺失即不满足，其余证据不足时待核。第 36 条公众服务属性不明时，两种配置判断一致才采用。第 41 条分别输出两项义务是否触发，只在报告义务确定触发后判断报告履行。

| 条款 | 条件与对照 | 定理 |
| --- | --- | --- |
| 36.1 | 为公众服务的设备不限于例示的电梯、客运索道和大型游乐设施。其运营使用单位须设安全管理机构或配专职人员。其他使用单位还可配兼职，配置须适合实际情况。仅有兼职且情况允许时，公众服务属性为是、否、待核，配置判断依次为不满足、满足、待核。 | `equipment_public_examples`, `equipment_staff_routes`, `equipment_part_time_only` |
| 37.1 | 使用时须同时具备规定的安全距离和防护措施。距离达标而防护未核，结论待核。 | `equipment_site_safeguards` |
| 39.1 | 使用单位须经常性维护保养、定期自行检查并记录。两项工作完成但缺记录仍不满足。 | `equipment_care_records` |
| 39.2 | 逐件核安全附件和安全保护装置的定期校验、检修及记录。有记录但明确未检修仍不满足。 | `equipment_device_records` |
| 41.2 | 作业中发现事故隐患或其他不安全因素，作业人员须立即向安全管理人员和单位有关负责人报告。只报一方不满足。运行不正常独立触发按操作规程采取有效措施的义务，即使两项发现均为否。 | `equipment_worker_triggers`, `equipment_both_recipients` |
| 43.1 | 客运索道和大型游乐设施的运营使用单位每日投用前须试运行、例行安全检查，并检查确认安全附件和安全保护装置。投用后才补做不能满足该次要求。电梯不在本款明列范围，履行判断待核。 | `equipment_passenger_scopes`, `equipment_preopening_steps` |
| 43.2 | 电梯也在本款范围。安全使用说明、安全注意事项和警示标志均须置于乘客易注意的显著位置。少一项即不满足。 | `equipment_notice_visibility` |

适用的技术规范、配置适合性、检查周期、即时性和投用先后均由外部核实。未判断建筑物及附属设施、管理人员停用权限、公众撤离、处罚或设备能否继续使用。各款分工和证据不足均不据以认定法律漏洞。
