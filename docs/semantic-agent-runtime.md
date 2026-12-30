# 语义 Agent 运行时与留出评测

[English](en/semantic-agent-runtime.md) · [运行时](../scripts/semantic_agent_runtime.py) · [任务与判分](../scripts/semantic_boundary.py) · [冻结计划](../scripts/tests/fixtures/semantic_agent/plan.json)

在已有的布尔规则中，哪些输入恰好满足条件？本实验让本地模型或二分法选择一个阈值，由 Lean 证明或反驳它，再把经核验的反例交回提案者。可在不启动模型的情况下复查每一轮。

## 离线复验

在本次提交的可信检出根目录，用项目指定的 Lean 4.36.0 和 Python 运行。首次构建需备齐项目依赖。

~~~sh
lake build CnLaw.Semantics.CivilCommercial.Company.CompanyDeregistration \
  CnLaw.Semantics.Administrative.AdministrativePenalty.LateSurcharge \
  CnLaw.Semantics.Social.WorkInjury.FortyEightHours \
  CnLaw.Semantics.CivilCommercial.Contracts.ContractorPaymentRetention \
  CnLaw.Semantics.Social.WagePayment.ListCreditRepair \
  CnLaw.Semantics.Social.LaborContract.OvertimeHoursCap \
  CnLaw.Semantics.Social.Pension.ShanghaiResidentPensionDeath \
  CnLaw.Semantics.Social.Pension.PensionFifteenYearThreshold
python -m unittest discover -s scripts/tests -p test_semantic_agent_runtime.py
python scripts/evaluate_semantic_agents.py
~~~

[评测入口](../scripts/evaluate_semantic_agents.py)核对计划摘要和全部三组记录，按原次序重新计算观测值、提示摘要、反例和证明，再统计通过数。缺题、超预算、协议漂移、判定不符或 Lean 故障会使评测报错。日常单测只检查结构和故障恢复，完整回放需单独执行。

原始计划和三份记录保留协议 `921417e1`。协议绑定实际调用的公理审计函数源码、任务源码、运行时、证明模板和工具链声明。执行器读取 Lean 结构化诊断，允许模块弃用警告和唯一一条结果信息，遇到其他警告或错误则停止。

[审计解析器优化](https://github.com/lean-cn-law/lean-cn-law/pull/2735)改变了函数源码，旧目标摘要 `67ada3ba` 随之失效。离线整组回放只允许从原始计划到 `53348d70` 这一对完整摘要，在内存中重建运行配置并重新检查证明和公理。普通 `evaluate` 和断点续跑仍要求摘要完全一致。复验旧版单份记录请使用原提交 `8c0e2568`。

## 固定条件与结果

开发组用 `reviewOnTime` 和 `capReached`。调试时发现数字示例会诱发照抄，最终提示移除了示例数字，并从观测推算方向和可行区间。开发组验证过暂停与恢复。其余六个模块与开发组及 [#1915](https://github.com/lean-cn-law/lean-cn-law/pull/1915) 的八个模块分离。作者已读源码并用已知正反例测试判分器，留出指策略调试时未在这六题上调用模型。计划先在本地固定，未做第三方盲测或公开预注册。

每题有 4 次机会。起始样本为 0 和 1 至 4096 的二次幂。两个模型仅见匿名观测、修正记录、方向和闭区间，输出形如 `{"op":"ge","cut":180}`。二分法取同一区间的向下取整中点。每题独立开始。格式错、重复、请求失败和中断均消耗轮次。首轮通过和限额内通过都以全部六题为分母。

| 提案者 | 首轮 | 最终 | 提案次数 | 已证反例 | 输入 / 输出 token | 请求耗时合计 |
|---|---:|---:|---:|---:|---:|---:|
| Coder 1.5B | 1/6 | 6/6 | 15 | 9 | 2792 / 342 | 12.757 s |
| 通用 0.5B | 1/6 | 6/6 | 14 | 8 | 2575 / 319 | 6.895 s |
| 二分法 | 1/6 | 6/6 | 15 | 9 | 0 / 0 | 无模型调用 |

例如，`meetsFifteenYearRequirement` 的 Coder 提案依次为至少 256、150、180 个月。Lean 先证明 180 满足，再证明 179 不满足，最后证明对所有自然数恰好以 180 为界。反例搜索优先返回真实边界附近的分歧点，反馈信息很强。三组共 26 个反例和 18 次全称证明，涉及六个不同目标。两种模型均未表现出通过率优势。每种方法只跑一次，不能据此排序模型或推论法律正确性。

## 运行、恢复与信任边界

~~~sh
mkdir -p .cache
rt=scripts/semantic_agent_runtime.py
fp=$(python "$rt" freeze)
python "$rt" run .cache/bisect.json --protocol "$fp" --split dev --adapter midpoint --model midpoint
python "$rt" run .cache/local.json --protocol "$fp" --split dev --model coder-1.5b --port 18763 --stop-after 1
python "$rt" run .cache/local.json --protocol "$fp" --split dev --model coder-1.5b --port 18763
python "$rt" evaluate .cache/local.json
~~~

前两条模型命令演示同一路径暂停和恢复，需要自备回环服务。实测用 llama.cpp b13171 CPU，`llama-server -m FILE -a ALIAS --host 127.0.0.1 --port 18763 -c 4096 -t 8 -np 1 --no-webui`，温度 0，上限 64 个输出 token。模型摘要见计划。

- `coder-1.5b` · [Qwen2.5-Coder-1.5B-Instruct Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-Coder-1.5B-Instruct-GGUF/tree/f86cb2c1fa58255f8052cc32aeede1b7482d4361)
- `general-0.5b` · [Qwen2.5-0.5B-Instruct Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67)

- 两套实测均用 OpenAI 兼容接口。Ollama 的 `--adapter ollama` 经模拟响应测试。只允许回环地址，禁止重定向。使用公开别名，每次新实验换新文件，不要在恢复期间替换服务或权重。
- 先持久化轮次预约，再保存结构化提案，最后保存判定。SQLite 互斥锁限制同一路径的并发写入，记录以临时文件原子替换。恢复时重验已有判定，已保存的回答不会重新请求。只有预约的轮次标为中断。耗时按客户端计，排除 Lean，缺失的用量由 `unknown_usage` 单列。离线回放无法认证模型身份、耗时、token 或记录的来源，校验和仅用于发现损坏。
- 只把校验过的运算符和自然数嵌入固定 Lean 模板。有限搜索范围为 0 至 4096，找不到差异仍须证明对所有自然数成立。每次判定在当前模块源码后追加证明并审计公理，不执行轨迹中的证明文本。仅在可信检出上运行。实验不改变法律模型、公开定理或 CI，不提供法学复核结论。
