## 仲裁和解撤回、调解书签收与反悔后的程序分流

[仲裁法（2025-09-12 修订，2026-03-01 施行）第62–65条](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html) · [源码](../../../CnLaw/Semantics/Procedural/Arbitration/Settlement.lean)

模块 `CnLaw/Semantics/Procedural/Arbitration/Settlement.lean`，命名空间 `CnLaw.Semantics.Arbitration.Settlement`。

限普通境内机构仲裁中的同一争议。和解与仲裁庭调解分别核查，外部证据负责协议效力、事件先后和程序阶段。没有证据时保留待核。

| 条款 | 判断入口和范围 | 关键证明 |
|---|---|---|
| 62 | `settlement` 区分申请后自行和解、和解成立后请求制作裁决书或撤回。两个选项表示可选，不代表同时行使。逐款投影只核验上游记录已提取的请求裁决区间，遗漏的撤回分句另作字符映射。 | `settlement_exact`、`settlementChoicesMap_decode_pinned`、`settlementWithdrawalGapMapping_decode_pinned` |
| 63 | `renewal` 另查撤回后反悔和可据以申请的仲裁协议。 | `renewal_iff`、`renewal_pending` |
| 64 | `mediationDuties` 区分先行调解的许可、自愿调解时的义务和调解不成后及时裁决。`missingInstrument` 查达成协议后是否两种文书都未制作。 | `mediation_iff`、`mediation_outcome` |
| 65 | `formalities` 核对内容和签章送达。`effectiveness` 在依法制成且签收前未反悔的前提下核双签。`awardAfterChange` 另核签收前反悔。 | `formalities_iff`、`receipt_iff`、`one_signature`、`prior_repudiation`、`distinct_routes` |

上游逐条规范记录中，第 62 条第二句的引文包含请求裁决与撤回申请两项选择，但结构化「具体事项」栏只填写了请求仲裁庭根据和解协议作出裁决书，遗漏了「也可以撤回仲裁申请」。本模块将带投影核验的映射限定在已提取的请求裁决区间；被遗漏的撤回分句由不附投影核验的独立映射补齐原文字符覆盖，因此第 62 条在整条核验中如实显示为部分覆盖，并提示上游抽取漏项待复核。手写可执行规则 `settlement` 在逻辑层完整保留两项可选权限；上游记录补齐撤回事项前，不把文本字符覆盖当作撤回权已获结构化字段验证。

和解撤回后反悔，仲裁协议仍需单独核实。调解书仅一方签收，另一方明确未签时未达双签，若另一方签收情况不明则待核。反悔已经证实但先后不明时，不直接认定应及时裁决。
