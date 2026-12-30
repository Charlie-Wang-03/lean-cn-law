## 节能违法的改正程序与后续责任

第69至72条。模块 `CnLaw.Semantics.Ecology.EnergySaving.MarketUseAndQuotaLiability`，命名空间 `CnLaw.Semantics.EnergySaving.MarketUseAndQuotaLiability`。

第73条第2款、第74、77、78、81、84条。模块 `CnLaw.Semantics.Ecology.EnergySaving.CorrectionAndLiability`，命名空间 `CnLaw.Semantics.EnergySaving.CorrectionAndLiability`。

[《中华人民共和国节约能源法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html)（`cn_07_011`）按[第二次修正决定](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)于2018-10-26公布修正并施行。

| 条款 | 改变结果的事实与责任界限 | 证明 |
| --- | --- | --- |
| 69 | 生产、进口、销售国家明令淘汰的用能产品或设备，任一行为可触发产品质量法转致。使用伪造的节能产品认证标志或冒用该标志也可独立触发。仅伪造不等于使用。被引法的处罚另核。 | `energy_referral_ground` |
| 70 | 产品或设备不符合强制能效标准，生产、进口、销售任一成立，市场监督管理部门责令停止相应行为，没收违法物及违法所得，并处罚款。情节严重还须吊销营业执照。按分计算，罚款在核定违法所得的一至五倍之间，含两端。所得未核则幅度待核，基数为零时无正额满足区间，零元处罚是否合法另核。 | `energy_market_measures`, `energy_multiple_limits`, `energy_positive_fine`, `energy_multiple_edges` |
| 71 | 使用明令淘汰的用能设备或生产工艺，管理节能工作的部门责令停用，没收只及淘汰设备。情节严重才可提请。对象类别不明但已排除淘汰时，三项事由均排除。抽取记录把使用者写成单位，原文未明列这一限制，计算不加此条件。 | `energy_use_objects`, `energy_use_exclusion` |
| 72 | 对适用限额的生产单位，单位产品能耗严格超限、情节严重且实际经限期治理，再查逾期不治理或未达治理要求。若期限前可有效认定治理失败，逾期仅限定不治理时可提请，限定两支时不能提请。一致才照录，分歧待核。期限已过时两读法相同。 | `energy_proposal_conditions`, `energy_proposal_agreement`, `energy_deadline_difference`, `energy_expired_agreement`, `energy_order_evidence` |
| 73.2 | 应备案未备案或使用不合规标识，任一违反即应由市场监督管理部门责令限改。逾期不改罚1万至3万元。 | `energy_label_conduct`, `energy_label_grounds` |
| 74 | 用能单位配备或使用能源计量器具不合规，市场监督管理部门应责令限改。逾期不改罚1万至5万元。 | `energy_meter_conduct`, `energy_meter_grounds` |
| 77 | 违法向本单位职工免费供能或实行能源消费包费制，节能主管部门应责令限改。逾期不改罚5万至20万元。与第74条仅在5万元这一点重合。 | `staff_energy_conduct`, `staff_energy_grounds`, `energy_meter_supply_intersection` |
| 78 | 电网企业未依法安排合规机组并网或未执行国家上网电价规定，国家电力监管机构应责令改正。即使没有造成发电企业经济损失，改正要求仍在，赔偿事由不成立。 | `grid_energy_conduct`, `grid_energy_order`, `grid_energy_loss` |
| 81 | 公共机构采购用能产品、设备，未按名录优先采购或采购明令淘汰品，政府采购监督管理部门应警告，可并处罚款。对直接负责的主管人员和其他直接责任人员处分并通报。同一人两类身份均肯定时个人结论待核。 | `energy_purchase_conduct`, `energy_purchase_warning`, `energy_purchase_personnel`, `energy_remedies_scope` |
| 84 | 重点用能单位的岗位管理违法成立，节能主管部门应责令改正。责令后拒不改正罚1万至3万元。仅知逾期且拒改未核，罚款待定。 | `energy_key_conduct`, `energy_key_correction`, `energy_refusal_required`, `energy_delay_vs_refusal` |
| 73.2、74、77、84 | 分别核对行为、应责令、实际责令和后续违抗。金额按整数分独立核对，“以上”“以下”按含本数理解，任一端点外1分即越界。 | `energy_default_routes`, `energy_correction_scope`, `energy_correction_bands` |

第73条第2款和第74、77、78、81、84条每次核对同一主体、同一事项。主体不适用或身份未核时，单列行为判断，责任待核。事实分成立、否定和未定，单项证据冲突记未定。未责令却记录针对该命令的违抗，或行为已否却记录相应责令或违抗，罚款待核。第78条两种违反均否却归因于该违反的损失，赔偿待核。

期限是否已过且仍未改由外部核定，条文未给统一天数。第84条由外部核定设岗、聘任及向两类部门备案的整体违法性，不从单项缺失直接推出处罚。第73条只查第2款。主管机关按条文固定，不判断具体机构权限、处罚竞合、实际金额或个案免责。

第69至72条按同一主体、同一对象逐项查事由。第17条的淘汰与能效不达标可以并存，不能据此累加罚款。第71、72条的提请指管理节能工作的部门可提出意见，报请本级人民政府按国务院规定的权限责令停业整顿或关闭。是否实际提请、政府权限和最终决定另核。

第72条只接受已确认适用限额的生产单位，身份或适用性待核时暂缓代入。模型沿用第16条第2款的超限比较，同单位同正分母，不可比时缺省。应责令不证明实际有效责令。延期后的期限和治理结果均须另核，阶段性超限不足以认定失败。两种读法只是待核的语法假说。汇总肯定须两种读法均成立，否定须均排除。逾期待核而其余条件均成立时，汇总待核。缺少可比数值但已确认未经限期治理时，两种读法均排除提请事由。候选只比较有数值的情形，未进入比较或未证成均不能据此推断否定。四条的原文分句与抽取记录对照仍须独立核验。
