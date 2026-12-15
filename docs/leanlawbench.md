# LeanLawBench 任务输入与执行记录（讨论稿）

[English](en/leanlawbench.md) · [分工与讨论 #2000](https://github.com/lean-cn-law/lean-cn-law/issues/2000) · [运行时](semantic-agent-runtime.md) · [法源参考集](element-reference.md)

从可信检出根目录执行，使用 Python 3.11+、仓库固定的 Lean 4.36.0 及已构建的依赖。输出存入本地，勿提交生成的 JSON。以下命令使用 UTF-8 重定向。最后一条无需模型，会重新运行 Lean。

```sh
python scripts/leanlawbench_tasks.py export paragraph > paragraph.json
python scripts/leanlawbench_tasks.py check paragraph paragraph.json
python scripts/leanlawbench_tasks.py export mutation > mutation.json
python scripts/leanlawbench_tasks.py check mutation mutation.json
python scripts/leanlawbench_tasks.py export holdout > public.json
python scripts/leanlawbench_agents.py frozen holdout public.json --workers 3 > runs.json
```

## 题面与版本

`taskspec/0.1-draft` 按完整批次交换 JSON 数组。`task_id` 稳定定位一道题，`task_version` 从 1 起。事实、法源版本、验证目标、指定推导链或题目本身的作答限制改变，应升题版。只修链接可放在题外。更换执行器不改题。协议单独固定预算、搜索策略、提示与验证器。首次发布均为 `public_regression`，不作盲测。

| 批次 | 输入与边界 |
| --- | --- |
| paragraph | 从核心样本重建 1,800 款，核对部门、法律、版本、条款位置、原文与精证语料出处。只给出六个字段名，排除初标答案、Lean 预测和规则实现。只验证题面，未判分。 |
| mutation | 从可信源码重建 32 个历史存活变异。固定基准、模块、声明、行、编辑前后内容、指纹与两版摘要。只比较模块内行为。 |
| dev / holdout | 两个开发题和六个已公开的历史留出题。按函数及源码摘要绑定，目标为所有自然数上的阈值等价。 |

所有题的 `law_binding.status` 均为 `unreviewed`。后两类的 `refs` 为空。法条核对不代表已有独立法学双标，模型内的证明也不证明法律适用正确。

单题摘要取 Python `json.dumps` 的排序键、ASCII 转义、无空白分隔符、禁止非有限数的 UTF-8 编码再算 SHA-256。批次摘要对按题号索引的对象同样处理。重复 JSON 键、重复题、未知题、缺题及各字段漂移均拒绝，顺序可变。更新固定摘要前应复核题版与输入差异。

## 同题对齐

将 [#1891](https://github.com/lean-cn-law/lean-cn-law/pull/1891) 的历史组默认 JSON 报告另存为 `search.json`。本工具不依赖其代码。

```sh
python scripts/semantic_survivor_feedback.py > probe.json
python scripts/leanlawbench_tasks.py join probe.json search.json
```

`inputs_only` 只校验输入，单列排除物业对照。保留各自报告的结果和证据行摘要，不执行报告中的代码，不采信其汇总或认证证明。`social-24` 的全称等价与有限搜索未命中可以并存。未附下游证据的 `downstream_ref: null` 不能计作扫描通过。后续由下游执行器另存提交、计划、基线、实际检查和拒绝位置，区分无下游、未完成、已检查未检出和新增拒绝。

## 有界调度与复验

以下示例假定本机回环地址上已有兼容 OpenAI 的服务。也支持 `ollama`。仅显式命令行参数选择端口。不同模型用不同别名，变更权重后用新目录和新别名，别名不证明模型身份。

```sh
python scripts/leanlawbench_tasks.py export dev > dev.json
python scripts/leanlawbench_agents.py run dev dev.json --directory runs --agent openai coder 23861 --agent midpoint midpoint 0
python scripts/leanlawbench_agents.py replay dev dev.json --directory runs --agent openai coder 0 --agent midpoint midpoint 0
```

最多 8 个独立执行器，1–3 路并行，各自独占检查点，单题最多四轮。相同命令可续跑，已预留但无回复的一轮仍计费。结果按指定顺序输出。任务摘要关联逐题记录，协议摘要、首轮和末轮状态、实际轮次、模型耗时、已知用量与未知用量次数分列。耗时和用量来自记录，离线只重建提示、提案裁决和证明。实时运行完成后也会再次离线检查。任何一路失败均不输出完整批次汇总，保留已有检查点。

`frozen` 只接受仓库原有三份公开轨迹，沿用指定的历史协议迁移。开发组弃用导入已替换，原始计划与轨迹保持不变。重复执行时可用 `--workers 1` 对照并行结果。测试命令为 `python -m unittest discover -s scripts/tests -p test_leanlawbench.py`。
