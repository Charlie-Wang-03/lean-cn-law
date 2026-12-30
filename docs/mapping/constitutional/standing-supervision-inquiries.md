## 普通询问派员到会能否满足专题询问要求，谁可决定提请审议处理报告？

模块 `CnLaw.Semantics.Constitutional.StandingSupervision.Inquiries`，命名空间 `CnLaw.Semantics.StandingSupervision.Inquiries`。

[《中华人民共和国各级人民代表大会常务委员会监督法》](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3737349.html)第46至50条，`cn_02_039`。依[主席令第三十九号](https://www.12371.cn/2024/11/09/ARTI1731114953795757.shtml)，修改决定于2024年11月8日公布施行。采用仓库固定的该日修正版。

常委会审议议案和有关报告时，机关已派有关负责人员到会、听取意见并回答询问，符合第46条要求。另看实际举行的专题询问。已知受派人员并非机关负责人。若查明负责人本人缺席，则不符合第47条第2句的要求。若本人是否到会、听取意见和回答询问均未查清，结论未定。仅补证本人到会，结论仍未定。三项均有证据证实，才符合要求。

| 条款 | 核验与边界 | 定理 |
| --- | --- | --- |
| 46、47 第2句 | 分别核实适用场景。普通审议核本级相应机关派有关负责人员到会，专题询问核负责人本人到会。两种场景均核相应到会人是否听取意见、回答询问。`dispatch_alone` 假设派员到会已证实，且两种场景的听答均已证实。仅凭受派人员听答，不能认定负责人本人也已听答。 | `attendance_criteria`, `attendance_failure`, `ordinary_attendance_complete`, `special_attendance_complete`, `dispatch_alone` |
| 47 第1、2句 | 议题整体符合重大问题要求才支持全体、联组或分组会议。会议形式未核有别于已知未列。实际专题询问的到会义务独立核验。 | `meeting_iff`, `meeting_excluded`, `unresolved_scope`, `special_attendance_complete` |
| 48 第1、2款 | 问题导向、增强针对性、实效性和积极回应社会关切分别核。可单独进行，也可结合专项工作报告、执法检查报告或其他报告。 | `standards_iff`, `standards_failure`, `report_choices`, `agenda_complete` |
| 49 第1款 | 调研可选。选用时核常委会组织调研、深入了解和广泛听取。事件序号须严格在询问之前，同序和较晚均不合。 | `prior_iff`, `study_and_materials_failure`, `study_boundary`, `prior_unknown_complete` |
| 49 第2款 | 办事机构须将有关调研报告和汇总意见及时发给常委会组成人员。每项分别核发送对象及及时性。 | `both_materials` |
| 50 第1句 | 核意见交办、有关国家机关研究处理、向常委会报告和及时性。漏交办使流程不完整，此时不评价承办机关履行。 | `follow_up_iff`, `recipient_cases`, `handling_failure` |
| 50 第2句 | 必要时相应委员长会议或主任会议可决定提请审议。办事机构不能代替决定，报告完成不推出已作决定。 | `referral_iff`, `referral_excluded` |

到会完整等式区分适用范围三态并分别核验各行为。报告列表按条文列举次序规范化并去重，这是数据表示约定，不表示法律要求按此顺序审议。调研先后未明时，已否定的调研分项仍否定合取，否则结果未定。

两个对照项用于检验明列范围。已核实的其他会议形式（`Venue.unlisted`）不在第47条第1句所列三类之内。第49条第2款负责发材料的办事机构（`Body.office`）也不在第50条第2句所列决定主体之内。即使议题或必要性仍待核，也能排除相应路径，但不能据此认定行为一概违法。会议形式或决定主体未核时输入 `none`。

若已确认报告未及时提交，交办事实仍待核，则流程整体未满足要求，对该机关的履行评价仍待核。

每次核同一事项，本级政府及有关部门、监察委员会、法院或检察院的具体适格性按各条分别外核。缺证或冲突填未定，合取中一项明确不符足以否定合取。条件义务输出 `none` 表示场景不适用，触发事实未明输出 `some .undetermined`。报告空列表只用于已核实单独进行。事件序号可区分同日先后。“及时”不折算天数，重大问题、实效和必要性另核。不推导制裁或救济。第51条起的质询案另查。

用 `lake env lean CnLaw/Semantics/Constitutional/StandingSupervision/Inquiries.lean` 复现例证。用 `python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_02_039 --articles 46 47 48 49 50 --lean-file CnLaw/Semantics/Constitutional/StandingSupervision/Inquiries.lean` 对照固定语料预检九个投影，正式结果以 NormVerify 核验为准。
