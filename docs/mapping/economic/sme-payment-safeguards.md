## 采购资金、支付工具和履约担保限制

[《保障中小企业款项支付条例》](https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml)（国务院令第 802 号，版本日 2025-03-17，2025-06-01 施行）。

模块 `CnLaw/Semantics/Economic/SmePayments/PaymentSafeguards.lean`，命名空间 `CnLaw.Semantics.SmePayments.PaymentSafeguards`。

未超预算不排除要求施工单位垫资，接受保函也不能补正违法收取保证金。第 8、11 至 13 条分别核验资金、非现金支付、强制审计和保证金。限已核定适用本版的普通采购，中小企业和大型企业按签约时规模认定。

| 条款 | 核验问题与边界 | Lean 证明 |
| --- | --- | --- |
| 8(1) | 机关、事业单位使用财政资金采购时，无预算或超过批准的可用预算即命中金额禁令。金额以分计，预算存在性未知时待核。 | `budget_breach_iff`、`budget_one_fen` |
| 8(2) | 分列政府投资项目所需资金未按规定落实与施工单位垫资建设。 | `project_funding_iff`, `contractor_advance_iff` |
| 11 | 先核使用非现金方式而合同约定不明确或不合理，再核强制接受该方式或借此变相延长期限。 | `instrument_terms_iff`, `instrument_abuse_iff` |
| 12 | 机关、事业单位或国有大型企业强制以审计机关的审计结果结算且无法律、行政法规特别规定时命中禁止。 | `audit_breach_iff` |
| 13(1) | 第一项核收取不属依法设立的投标、履约、工程质量、农民工工资四类之一的保证金。第二项核收取比例或方式不符。 | `construction_kind_iff`, `construction_terms_iff` |
| 13(2) | 要求保证金只能使用现金，或者不接受中小企业以金融机构保函等提供的保证，任一成立即命中。 | `security_breach_iff` |
| 13(3) | 对已经收取且保证期限届满的保证金，分别判断未及时核算与未及时退还。 | `accounting_late_iff`, `refund_late_iff` |

`accounting_without_refund` 证明已核算仍可能违反退还义务。预算金额判断仅核无预算或超额。已知事实足以决定某项结果时不受其他未知事实影响，其余证据不足时待核。团体组织参照适用、军队采购、具体担保比例、付款期限和责任另核。

原文核对见模块末尾的 `Clause` 分项映射（如 `a8p1Map`）。每款沿用对应规则的法源，各片段按顺序拼回后与原引文逐字一致。表内定理另行核验条件和后果。
