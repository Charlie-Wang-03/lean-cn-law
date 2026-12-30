# Lean 内核专项清单

> **仅当 PR 改动 `.lean`、`lakefile.toml`、`lean-toolchain` 或 `CnLawNormVerify/` 时读取本文件。**

## 一、数学核验与证明强度边界

按 PR **明确声明的核心性质**定位业务函数与支撑定理（附固定提交行链接），核清三点：

1. **命题与前提**：量词、变量类型与单位、固定参数、前提与结论方向，核对前提可达性，排除空真与循环假设。
2. **证明覆盖范围**：区分全称、有限穷举与单点算例；若 PR 宣称全称性质却只写算例、或遗漏已承诺的关键状态区分，属实质证明缺口，按[审查协议](../protocol.md#证明义务与阻塞项的完成条件)给出编号、受破坏承诺、可达见证与终止条件判 `阻塞`。

### 三态证明何时足够

若接口承诺区分三态（肯定/否定/待核），需同时具备肯定与否定的充要刻画（三值穷尽即推出待核）或完整返回值等式；若已有等强证明，或接口仅承诺筛出肯定项且未作其余否定承诺，完整三态/更强完备性延伸一律记为 `[后继增强]` 放行。**严禁在当前函数计算正确且已履行本次声明承诺时，借范围外假想反模型无限退修**。

### 按输出寻找可区分的反模型

| 承诺与证明形态 | 需核查的替代错实现 | 足以排除错误的证据 |
|---|---|---|
| 承诺区分三态，但只证“成立当且仅当” | 保持成立集合不变，把“待核”错改为“否定” | 肯定与否定各具充要式（三值穷尽即推出待核），或完整返回值等式 |
| 多分量输出只证同时成立或只看末项 | 互换两分量，使（是，否）变为（否，是） | 从独立输入逐分量证后果，或证等强的整体等式 |
| 只证所有条件同真时通过 | 删去一项必要条件或备选路径，检查误通过/漏通过 | 从通过反推必要条件、从每条充分路径推出通过 |
| 数值/金额门槛只证单调或比值 | 把 `≥` 改为 `>`，或篡改下限保留上限比值 | 按整数“分”核对全域充要式与独立端点、零分母/缺值边界 |
| 用输出作前提，命题可能空真 | 一律拒绝也能满足“通过则合规” | 承诺符合即通过时从独立输入证该方向；仅主张必要性时有可达正例即可 |
| 仅证明中间函数 | 保留内部判定，在公开返回值上篡改投影 | 已有定理在全适用域把公开返回与中间结果相连 |

**变异结果使用原则**：存活变异只是核查线索，不自动构成阻塞。仅当变体在**可达输入**上违反本次核心承诺、且仍满足全部相关定理时，才据此判 `阻塞`。

## 二、纯内核与架构门禁逐项核查

1. **纯 Lean 4.36.0 内核纯净度**：
   - 严格对齐 `lean-toolchain`（纯 Lean 4 `v4.36.0`，零 Mathlib），零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、零编译告警；
   - 全部公开定理公理依赖限于 `{propext, Classical.choice, Quot.sound}`（由 `CnLaw/AxiomAudit.lean` 与 CI 核验）。
2. **精确算术与时间期间**：
   - 金额用整数“分”（`Nat` / `Int`），比例用正分母有理数，杜绝浮点；
   - 法定自然月/年期间优先用 `CnLaw.Kernel.TimePeriod`（不静默硬编码 `90`/`180`/`365`/`730`/`1095`/`1825` 天，带 `-- time-period-approx-ok:` 须核查理由）；
   - 返回 `Option` 的规则函数须 fail-closed 拦截非法输入，并覆盖 `none` 与关键临界点。
3. **语义架构门禁与人工核验项**：
   - 变更进入本地 `HEAD` 后须通过 `python scripts/check_semantics_conformance.py --base "<base-sha>"`；
   - `CnLaw/Semantics/` 普通模块不得导入 `CnLawNational.*`、`CnLawNormVerify.*` 或 `CnLaw.Generated.*.NormVerify`；禁用旧双字段 `ArticleId.mk`、已弃用 `ArticleKey` / `ArticleId.numbered` / `DatedReference`；
   - 人工核查 `@[legal_auxiliary "理由"]` 未滥用逃避规则绑定、`@[legal_action]` / `@[legal_non_action]` 及 `Shared.ActionVocabulary` 适配器忠实原文、`scripts/**/*.lean` 未新增或改写；
   - 若 PR 主张适用过渡豁免，核对 `scripts/repo_rsi_digest.py` 的 `TRANSITION_WINDOW_FILES` 与 `scripts/verification/` 下实际在册且未过期的清单文件；未在有效清单内、路径外或已过期的 PR 必须严格全过，到期清单按高影响清单第 4 项整份清退。
4. **NormVerify 与 `verify-advisory` 审阅**：
   - 核对 PR CI 中 `build_norm_verify.py` 与 `CnLawNormVerify` 诊断日志，不因 `continue-on-error` 忽略真实差异；改动 `@[norm_projection]` 或登记输入时确认已重生成并通过 `lake build CnLaw.Generated.NormVerify CnLawNormVerify`。
5. **可选强化校验**：关键边界断言可运行 `python scripts/semantic_mutation_check.py --file <Module.lean> --check-downstream`；涉及全仓同步时核验 `python scripts/sync_registry.py --check-semantics-imports`。
