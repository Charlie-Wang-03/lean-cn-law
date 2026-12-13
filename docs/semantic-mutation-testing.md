# Lean 4 法律语义证明变异测试指南（Semantic Proof Mutation Testing）

[变异测试引擎](../scripts/semantic_mutation_check.py) · [8 大法律部门实测报告](../reports/semantic_mutation_benchmark.md) · [机器基准数据](../results/semantic_mutation/benchmark.json) · [单元测试](../scripts/tests/test_semantic_mutation_check.py) · [English](en/semantic-mutation-testing.md)

在 [Discussion #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739) 中，社区贡献者 `@zaenzhang` 提出了一个直击法律形式化验证核心的问题：**当法律语义模型中的关键条件被错误改写、甚至已经改变最终法律计算结果时，现有的 Lean 4 定理能否及时发现？**

以《劳动合同法》第 19 条试用期上限函数 `maxProbationMonths` 为例：在固定期限劳动合同恰满 3 个月的边界上，仅将 `if m < 3 then 0` 改成 `if m ≤ 3 then 0`，下游《劳动合同法》第 83 条超期试用赔偿就会从 0 元跳变为 8,000 元，而原有模块与下游模块的全部定理仍能编译通过。原因并不神秘——既有定理锁住了 35/36 个月的断崖，却没有锁住 3 个月的起点；下游赔偿定理又直接复用上游函数，导致变化沿依赖链条无声传播。

为了把这一洞察转化为常态化、可复现的质量防线，仓库内置了确定性 **Lean 4 法律语义证明变异测试框架** [`scripts/semantic_mutation_check.py`](../scripts/semantic_mutation_check.py)，并在中国现行法律体系全部 **8 大法律部门**的旗舰模块上完成了真实 Lean 4.36.0 实测。

## 一、核心设计原则：只动模型、不动定理、零污染隔离

1. **严格作用域隔离**：词法掩码器完整屏蔽单行注释（`--`）、嵌套块注释（`/- ... -/`）、文档注释（`/-- ... -/`）以及字符串与字符字面量（同时保留 `x'`、`sv'` 等带撇号标识符），再按顶层声明边界将文件切分为模型定义与证明命题。引擎**只允许修改 `def` / `abbrev` 的定义体**（位于顶层 `:=` 或首条模式匹配 `|` 之后），绝不触碰 `theorem`、`lemma`、`example`、`structure`、`inductive`、类型签名或纯展示 `IO`/`String` 辅助函数。
2. **四类法律领域语义变异算子**：
   - `comparison_flip`（边界比较符翻转）：互换 `<`↔`≤`、`>`↔`≥`，专门检验法条“以上/以下/不满/超过”的端点含否是否被定理锁死。
   - `threshold_perturb`（法定阈值扰动）：对法定天数、月数、金额门槛施加 `+1`/`-1` 偏移，对比例/税率/加罚系数（如 `80%`、`3%`）施加比例偏移，并对 `gainFen = 0` 等零值守卫测试 `0 → 1`。
   - `guard_branch_swap`（守卫与分支互换）：互换布尔/命题连接词 `&&`↔`||`、`∧`↔`∨`，并对配平的 `if ... then ... else ...` 条件表达式互换真假分支。
   - `option_branch_omit`（返回值与枚举分支省略）：将 `some <expr>` 退化为 `none`、在带兜底分支的或模式（如 `| .stateCouncil | .militaryCommission | ... => true`）中逐个删除单一法定主体或文书类型，或将模式匹配臂塌缩至默认返回值。
3. **零污染临时目录编译与下游 `.olean` 覆盖检验**：引擎从不在仓库内原地修改任何文件。所有变异源码均写入系统临时目录编译；开启 `--check-downstream` 时，引擎仅在临时目录构造只读符号链接镜像覆盖单个变异模块的 `.olean`，再通过 `LEAN_PATH` 隔离复编所有直接下游模块，完全不触动仓库的 `.lake/build`。
4. **诚实的三分法分类（杜绝虚增击杀率）**：
   - `KILLED`：变异后的模型作为替代法律规则通过自身类型与终止性检查，随后被本模块定理（`local`）或直接下游模块定理（`downstream`）拒绝，并记录精确的拦截定理名。
   - `SURVIVED`：变异后的模型在原模块及全部已检查下游模块中编译通过——发出**弱证明覆盖预警**，提示需要补充独立边界锚定理。
   - `INVALID`：变异导致被改写的 `def` 自身语法错误、类型失配、递归终止失败、编译超时或环境缺包。`INVALID` 一律移出有效分母 `valid_total = KILLED + SURVIVED`，确保击杀率（`KILLED / valid_total`）不被无效编译报错虚高。

## 二、8 大法律部门真实 Lean 4.36.0 实测洞察

在 Lean 4.36.0（提交 `3c7ceb62ab78`）下，引擎对全部 8 大法律部门的 8 个旗舰模块执行确定性分层抽样（每模块上限 24 个变异，从 708 个候选中选取 167 个单点变异并开启直接下游复编），取得如下实测结果（完整明细见[实测基准报告](../reports/semantic_mutation_benchmark.md)）：

- **总体有效击杀率**：**`135 / 167`（`80.8%`）**，`SURVIVED = 32`，**`INVALID = 0`**（167 个变异全部为良构替代法律语义）。
- **鲜明的实证分水岭**：
  - 严格贯彻**「反空洞具体数字锚定理 + 双向充要边界刻画」**写作纪律的 4 个模块全部达到 **100.0% 击杀率（`71 / 71`）**：民法商法 [`Bankruptcy/Basic.lean`](../CnLaw/Semantics/CivilCommercial/Bankruptcy/Basic.lean)（`24/24`）、行政法 [`LateSurcharge.lean`](../CnLaw/Semantics/Administrative/AdministrativePenalty/LateSurcharge.lean)（`11/11`）、刑法 [`SentenceMerge.lean`](../CnLaw/Semantics/Criminal/Sentencing/SentenceMerge.lean)（`21/21`）与程序法 [`AppealPeriods.lean`](../CnLaw/Semantics/Procedural/CivilProcedure/AppealPeriods.lean)（`15/15`）。
  - 其余 4 个模块精确暴露出 **32 处真实弱覆盖预警**：宪法相关法 [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean)（`17/24`, `70.8%`）、经济法 [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean)（`13/24`, `54.2%`）、社会法 [`LaborContract/Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean)（`19/24`, `79.2%`）与生态环境法 [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean)（`15/24`, `62.5%`）。
- **自动复现与新发现的代表性幸存变异**：
  1. **直接复现 Discussion `#1739` 原例（`social-03`）**：[`LaborContract/Basic.lean#L43`](../CnLaw/Semantics/Social/LaborContract/Basic.lean#L43) `maxProbationMonths` 中 `<` → `≤` 幸存，且 3 个直接下游模块（含 `ProbationOverrun.lean`）全部通过编译。
  2. **新发现的法定主体/情形遗漏（`social-05`、`constitutional-01`、`constitutional-03`）**：删除无固定期限合同 6 个月试用期分支（`.openEnded => 6 → 0`）、删除《立法法》第 110 条备案审查对象中的行政法规（`.admin`）或请求主体中的国务院（`.stateCouncil`），现有证明均未报警。
  3. **新发现的边界与系数弱覆盖（`social-11`、`economic-01..05, 16`、`ecology-05, 09–12`）**：《劳动合同法》第 47 条第 1 款工龄满 6 个月按 1 年计的 `rem ≥ 6 → rem > 6`、个税劳务报酬 80% 折算系数 `80 → 85`、住房租金三档扣除归零、6 万元年减除费用 `6_000_000 → 6_000_001`，以及仅证单调性或零基数坍缩而未配正数锚点的生态罚则系数，均被引擎自动标红。

## 三、在完整防线中的分工：变异测试能做什么、不能做什么

正如 `@zaenzhang` 在 Discussion `#1739` 第三节所指出的，变异测试回答的是**「已有定理是否真正锁住了已有模型中的每个法律条件」**；但如果建模者从一开始就在模型定义和证明命题中**共同遗漏**了某项法定要件（例如共同漏掉《民事诉讼法》第 165 条的“争议不大”前提），单靠变异测试无法凭空变出缺失字段。

因此，在仓库的多层质量体系中，各项工具各司其职、互为补充：

| 验证层级 | 解决的核心问题 | 对应仓库机制 |
|---|---|---|
| **语义变异测试（本文）** | 已有 Lean 定理是否真正约束了模型里的边界、阈值、守卫、主体与枚举分支？ | [`scripts/semantic_mutation_check.py`](../scripts/semantic_mutation_check.py) |
| **反空洞锚定理规范** | 防止下游定理因复用上游函数而“同错同过”，直接用独立法条数值锁死关键中间结论 | 各模块具体边界 `decide` 锚定理 + 双向 `iff` 刻画 |
| **批量 Norm 对照与盲测** | 发现模型与证明命题共同遗漏的法定要件或跨条文口径偏差 | [`NormVerify`](norm-verify-pilot.md)、[五类要件盲评](element-evaluation.md)、[`RulePair`](rule-pairs.md) |
| **独立法学复核** | 校验官方法条原文理解、解释口径分歧与立法留白定性 | [独立三维审查与法学复核](../CONTRIBUTING.md) |

## 四、快速上手与扩展新算子

要比较本地模型和二分法如何利用已证反例修正阈值，可按[语义 Agent 运行时与留出评测](semantic-agent-runtime.md)离线复验三组轨迹。

在仓库根目录执行以下命令，即可离线核验基准一致性、对任意单个模块跑变异测试，或复现完整 8 部门基准：

```sh
# 1. 离线逐字节核验 benchmark.json 与 8 部门报告一致（无需 Lean 工具链）
python3 scripts/semantic_mutation_check.py --check

# 2. 对任意单个 Lean 语义模块预览确定性变异清单（干跑，不调用 Lean）
python3 scripts/semantic_mutation_check.py \
  --file CnLaw/Semantics/Social/LaborContract/Basic.lean --dry-run

# 3. 对单个模块运行真实 Lean 4.36.0 变异测试（含隔离下游复编）
python3 scripts/semantic_mutation_check.py \
  --file CnLaw/Semantics/Social/LaborContract/Basic.lean \
  --max-mutants-per-module 24 --jobs 4 --check-downstream

# 4. 重跑全部 8 大法律部门实测基准并刷新产物
python3 scripts/semantic_mutation_check.py \
  --benchmark --max-mutants-per-module 24 --jobs 4 --check-downstream --write

# 5. 运行完整离线单元测试
python3 -m unittest discover -s scripts/tests -p test_semantic_mutation_check.py -v
```

欢迎社区协作者在 [`scripts/semantic_mutation_check.py`](../scripts/semantic_mutation_check.py) 基础上继续扩展更多法律领域算子（例如 `min`↔`max` 封顶/保底互换、除数/取整方向切换、日期起算点 `±1` 偏移，以及针对幸存变异的自动边界锚定理补全）。
