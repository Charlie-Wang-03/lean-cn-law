## 残疾人权益受侵害后如何投诉、寻求处理和获得帮助

[《中华人民共和国残疾人保障法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html)（[2018-10-26 修正并施行](https://www.xinhuanet.com/politics/2018-10/27/c_1123620808.htm)，`cn_06_004`）。模块及命名空间 `CnLaw.Semantics.Social.DisabilityRehabSecurity.RightsRelief`。

| 条款 | 条件与边界 | 定理 |
| --- | --- | --- |
| 59.1 | 残疾人本人合法权益受侵害时可向残疾人组织投诉。组织须维护权益，可要求有关部门或单位查处。请求对象不符不消灭维护义务。 | `complaint_iff`, `complaint_negated`, `advocate_negated`, `protection_iff`, `individual_request_iff` |
| 59.1 | 就已交办事项，有关部门或单位须依法查处并答复。已查处但答复待核时，履行缺口待定。 | `outstanding_iff`, `handling_negated`, `response_pending` |
| 59.2 | 残疾人通过诉讼维权需要帮助时，组织应支持，无须另证经济困难。 | `support_iff`, `support_negated` |
| 59.3 | 特定残疾人群体利益受侵害，组织可要求有关部门依法查处。仅属有关单位不满足本款所列对象。 | `group_iff`, `group_negated`, `unit_only` |
| 60.1 | 有关部门处理、申请仲裁、起诉分别核依法行使条件。与投诉共享权益受侵害条件，无须先投诉。任一途径成立即有可用途径。 | `access_iff`, `access_negated`, `direct_negated`, `direct_exists` |
| 60.2 | 经济困难或其他原因须关联确需。分别核法律援助、司法救助以及当地法律援助机构或人民法院的职责和履行。组织的诉讼支持另核。 | `assistance_iff`, `aid_excluded`, `support_without_aid`, `unmet_iff`, `unmet_negated` |

事实不明或证据冲突保留未定。只查当前履行，不判断逾期、责任、程序竞合、受理或胜诉。
