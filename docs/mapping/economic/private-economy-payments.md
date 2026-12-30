---

## 民营经济促进法 · 账款支付与责任

[《中华人民共和国民营经济促进法》](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202506/t20250609_1960123.html)（2025-04-30 通过，依第78条自 2025-05-20 施行）。下列四款正文含标点与固定镜像 `lexifina/china-law@8cfb75cf` 一致。模块 `CnLaw.Semantics.Economic.PrivateEconomy.Payments`，定理前缀 `CnLaw.Semantics.PrivateEconomy`。

| 条款 | 同一笔账款的核验边界 | 定理 |
| --- | --- | --- |
| 第67条第1款 | 国家机关、事业单位或国有企业向民营经济组织付款，不限中小规模。人员变更或内部流程不能成为拒付、拖延理由。等待竣工验收批复、决算审计分别查对应约定，约定未查明保留未定。 | `public_account_iff`、`barred_reason_iff`、`process_always_barred`、`audit_wait_contract` |
| 第67条第1款 | 强制以审计结果结算另查法律、行政法规例外。合同约定本身不能替代该例外。 | `forced_audit_iff` |
| 第68条第1款 | 大型企业向中小民营经济组织采购货物、工程、服务等，设置第三方回款条件即触及禁令，无须已拖欠。 | `third_party_iff` |
| 第73条第1款账款部分 | 违法或违约的拒付、拖延触发有权机关纠正。致损关联依法赔偿，造成不良后果或影响关联对负有责任的领导人员和直接责任人员依法处分，两项可分别成立。 | `independent_breach`、`correction_iff`、`consequences_iff`、`payment_breach_status` |
| 第73条第2款及两款衔接 | 大型国企以内部流程拖延向中小民营经济组织付款，可同时符合两款。仅改为非中小规模，第一款仍可适用。没有拒付或拖延，两款的账款路径均不触发。 | `large_liability_iff`、`soe_overlap`、`no_refusal_or_delay` |

模型以本版适用为前提。第77条民营资格、双方规模、开放列举中的其他事项、其他违法或违约依据及因果关系均由外部核定。否定仅排除该路径。未建模审计监督、法院程序、政府失诺、具体期限及赔偿数额。两款并列命中不推导重复赔偿，责任如何衔接待法学复核。另参[保障中小企业款项支付条例](https://www.miit.gov.cn/xwfb/gxdt/sjdt/art/2025/art_2610a93b60554b9c81d6e37c2bc8232f.html)及[最高法第三方付款前提条款效力批复](https://www.court.gov.cn/zixun/xiangqing/441281.html)，不将中小企业与中小民营经济组织直接等同，不从禁令单独推断合同效力。
