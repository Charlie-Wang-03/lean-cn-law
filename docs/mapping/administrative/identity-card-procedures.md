## 居民身份证申领、换补、发放、查验与信息泄露责任

[《中华人民共和国居民身份证法》及修改决定](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/203777/index.html)记载，该法于 2011-10-29 修正（法源登记版别 `2011-10-29`），修改决定自 2012-01-01 施行。[2026-08-28 现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列为 2011 年修正版，此后未检出新修改决定。北京交管局网页所用引句与固定镜像 `lexifina/china-law@8cfb75cf/法律/居民身份证法` 一致。

全国编号 `cn_04_042`，模块 `CnLaw.Semantics.Administrative.IdentityCard.Procedures`，命名空间 `CnLaw.Semantics.IdentityCard.Procedures`。每次核同一人、同一事件，证据相互抵触的事实记未定。

| 条款 | 判定与边界 | 证明 |
| --- | --- | --- |
| 2、7(2) | 境内居住的中国公民年满 16 周岁应申领。未满可自愿申领，选择申领时由监护人代办。主体范围或年龄不明时两项均未定。 | `filing_routes`、`filing_status` |
| 7(1) | 从年满 16 周岁当天至 3 个公历月后的对应日，含两端。无对应日取月末，例如 2023-11-30 至 2024-02-29。无效日期或提前申请不判逾期。 | `filing_end_spec`, `window_limits` |
| 11(1)–(3) | 新一代换发、有效期满、姓名变更或严重损坏触发换领；登记项目错误由公安机关及时更正换发；领取新证必须交回原证；遗失应补领；未满 16 周岁均适用可以申请的特别规定；户口迁移时公安机关须在机读项目记载住址变动并告知本人。 | `renewal_duty_iff`, `error_correction_iff`, `return_old_card_iff`, `loss_routes`, `hukou_migration_record_iff` |
| 3(3) | 申领、换领、补领都须登记指纹。登记情况未知时，欠缺也未定。 | `fingerprint_omission` |
| 12(2) | 上述任一办证期间还须急需用证，才满足申请临时证的条件；公民提出申请后公安机关须按规定及时办理。 | `temporary_iff`、`temporary_status`、`temporary_handling_iff` |
| 12(1) | 三类申请触发公安机关依规及时办理；自提交登记表起应在 60 日内发放。延长须交通不便且适当，最多再加 30 日。延长 29 日不能覆盖第 90 日。 | `timely_handling_iff`, `cap_limits`, `timely_iff`, `unknown_extension`, `extension_limits` |
| 15(1)–(2) | 嫌疑、依法现场管制、严重危害社会治安突发事件、特定场所均须对相应人员有查明身份的需要。第 5 项须有其他法律规定。人民警察须依法执行职务并先出示执法证件。存在第一款情形且拒绝查验的依法分别处理，无第一款情形不触发拒查处置。 | `venue_iff`, `grounds_iff`, `inspection_iff`、`inspection_status`、`refusal_measures_iff`、`refusal_without_ground_negated` |
| 15(3) | 查验许可不解除扣押禁令。例外限公安机关依刑事诉讼法执行监视居住，例外本身不授予扣押权。 | `seizure_exception`, `inspection_without_seizure` |
| 19(1)–(3) | 工作人员与单位泄露证载个人信息按是否构罪分流刑责与行政处罚；单位责任人员尚不构罪时处 10 至 15 日拘留并处 10 万至 50 万元罚款，严格高于工作人员 5000 元定额罚款。构罪未明时两路未决，前两款行为任一成立且致人损害即触发民事责任。 | `breach_iff`, `liability_routes`, `missing_classification`, `unit_liability_iff`, `unit_fine_strictly_above_staff_fine`, `civil_iff`、`breach_status`、`civil_status`、`unified_civil_iff` |

### 如何使用这些结论

- 复用公共服务专题的 `ResidentCard.application`。第 7 条按不计起日的对应日算法求原始末日，不判断受理地点或假日顺延。第 11 条已覆盖换领、更正换发、交回原证、丢失补领及户口迁移机读住址记载。
- 第 12 条输入已核定的发放日数。超过 30 日的延长不符合上限。第 61 至 90 日，交通不便和适当性均未被否定时，延长量未知或超过 30 日则未决，不自行截短。超过 90 日必超期。未判断指纹采集困难或临时证发放速度。
- 第 15 条第 1 款第 4 项的 5 类交通场所无需重大活动。另一场所路径须同时处于重大活动期间且场所由设区的市级人民政府规定。主体不符或未核定时不判断查验权限；拒查处置严格以存在第一款法定情形为前提。
- 第 19 条的单位范围开放，工作人员资格及单位直接负责主管人员、其他直接责任人员身份由外部核实。其余条款（总则、签发、使用与其余法律责任、附则）见同目录 `identity-card-general.md` 与 `identity-card-liability-and-final.md`。
