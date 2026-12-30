## 机动车申请登记时免检，登记后还要定期检验吗？

模块 `CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration`，命名空间 `CnLaw.Semantics.Administrative.RoadTraffic.VehicleRegistration`。

[《中华人民共和国道路交通安全法》](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html)（`cn_04_044`），2021-04-29 施行的第三次修正文本。

免检只针对申请登记时的检验。该车登记后上路，仍须按规定定期检验。下表按同一机动车所处阶段分别核对。

| 条款 | 条件、效果与边界 | 定理 |
| --- | --- | --- |
| 8(1) | 未登记且需要临时上路时应取得临时通行牌证。已经取证时，义务成立，缺证状态为否。 | `temporary_permit_trigger`、`temporary_permit_missing` |
| 9(2) | 公安机关交通管理部门自受理申请起应在5个工作日内完成登记审查。“内”含本数，计入4、5日均合限，6日超期，日数未知则待核。 | `registration_review_window`、`registration_review_unknown` |
| 10(1) | 申请登记时原则上须检验。生产企业经国家机动车产品主管部门依国家安全技术标准认定、属该车型新车、出厂检验达标、已取得检验合格证，四项齐备才免检。前三项成立时，缺证须检，证书情况未知则待核。 | `registration_exemption_iff`、`registration_inspection_required` |
| 11(2) | 号牌须按规定悬挂并保持清晰、完整。即使悬挂合规，号牌破损致不完整仍不合要求。不能据此推断故意。 | `motor_plate_compliance` |
| 13(1) | 已登记且平时上道路行驶的机动车，即使申请登记时免检，仍须定期检验。在此范围内，提供行驶证和机动车第三者责任强制保险单，检验机构应予检验。用平板车送检或送检方式不明，两项义务均成立。仅保险单是否提供待核时，定期检验义务仍成立，机构义务的材料条件待核。 | `periodic_vehicle_scope`、`inspection_station_trigger`、`exempt_new_car_later_inspection` |
| 14(3) | 达到报废标准即禁行，实际上路才出现本句所禁行为。即使登记尚在、号牌合规，禁行仍成立。 | `retirement_road_use`、`registered_vehicle_still_barred` |
| 8 | `roadEntry` 登记制度适用于机动车，普通上路须先登记，临时通行另查牌证。首项只标识登记制度下未登记的机动车，不把静置未登记认定为违法。登记指公安机关交通管理部门登记。 | `road_entry_results` |
| 9 | `registrationFile` 五类材料共同决定发证发牌或说明理由，另查审查期限、越权发牌和式样监制。已受理申请，第一项核整体齐备，分项依次核缺身份、缺来历、合格或进口、完税或免税、缺其他材料。材料指相应有效凭证，无法定其他材料时视为齐备。审查日数沿用已完成口径。式样逐件核国务院公安部门规定、监制及其他主体越权。 | `registration_file_results` |
| 10 | `safetyAdmission` 登记准入的安全标准独立于申请时免检。在申请登记场景中核准予登记与国家安全技术标准的冲突，不由检验豁免推定达标。 | `safety_admission_results` |
| 11 | `plateUse` 核上路四项随车要求、号牌状态、故意遮挡污损及收缴扣留。第一项的悬挂指实际悬挂，第二项另核规定方式。故意作用于遮挡和污损。收缴扣留不限单位或个人。 | `plate_use_results` |
| 13 | `inspectionPractice` 区分检验周期、受检、发标、社会化、指定场所限制及收费标准。周期依法律、行政法规，核用途、载客载货数量和年限等因素，不自定周期。交管发标沿用首句车辆范围。办法核国务院，收费以国务院价格主管部门核定的本次应收额（分）比较。维修保养指要求到指定地点。 | `inspection_practice_results` |
| 14 | `scrapProcess` 强制报废标准须区分安全技术状况和用途，另查及时注销、禁行与监督解体。标准制度与单车分开核实。大型客车、大型货车及其他营运车辆实际报废后须在交管部门监督下解体。 | `scrap_process_results` |

第9条以已受理并完成审查为前提，起算规则和工作日历由外部核定，不计算发证时间。第13条在首句范围内理解第二句，材料未齐不能据此推断可以拒检或附加条件。检验周期和报废标准另核。

各项事实分成立、否定和未核定。必要条件中一项明确为否即可否定该组合，其余条件均成立而一项待核则保留未定。模型不判断全部上路条件、处罚或个案责任。
