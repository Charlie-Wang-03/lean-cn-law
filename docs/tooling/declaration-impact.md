# 哪些 Lean 验证任务需要重跑？

[English](../en/tooling/declaration-impact.md) · [LeanLawBench 任务和执行记录](../leanlawbench.md)

先用编译后的声明提出重跑清单，再独立跑完同一批任务，逐项查漏。工具只做离线对照，不写结果缓存，也不判定法律适用或沿用人工意见。请只在可信检出中运行。Lake 和 Lean 会执行项目代码。

## 从声明变化追到验证任务

在仓库根目录使用 Python 3.11+ 和固定的 Lean 4.36.0。以下 Bash 示例以稿酬取整模块为例。任务文件把稳定的任务号映射到一个或多个完整声明名。先在同一份源码上跑两次，预期 `selected` 为空。比较两版时，在第二份干净检出中用同版工具生成第二份快照，保留同一个输出目录。

```sh
OUT=$(mktemp -d)
MOD=CnLaw.Examples.IncomeTaxRoyaltyRounding
printf '{"gap":["%s.tax_gap"]}\n' "$MOD" > "$OUT/jobs.json"
python scripts/declaration_impact.py snapshot "$MOD" > "$OUT/before.json"
# For a no-change control, repeat against the same checkout.
python scripts/declaration_impact.py snapshot "$MOD" > "$OUT/after.json"
python scripts/declaration_impact.py diff "$OUT/before.json" "$OUT/after.json" "$OUT/jobs.json"
python -m unittest discover -s scripts/tests -p test_declaration_impact.py
python scripts/tests/declaration_impact_e2e.py
```

仓库的固定提交覆盖检查按改动路径触发这组端到端测试。提取器与其他核验模块一起接受审计，命令行入口只在单次提取时生成。重跑清单不参与 CI 跳过决策。

读取 `paths.before` 和 `paths.after` 中的路径时，从任务目标沿引用走向变更声明。每条边依次给出调用方、引用位置和被引用方。空路径表示目标本身改变。每个命中的目标在每侧保留一条最短路径。比如 `tax_gap` 的证明引用 `taxable_gap` 和 `tax_step`，两条引用都标为 `proof`。原有的法学复核提取器继续只追踪命题与定义。

- 快照保留项目内部的类型、定义体和证明体引用。表达式按子项编号共享，去掉源位置和局部绑定名，保留绑定方式、常量、字面量和构造子顺序。指纹反映编译后的结构差异，不能判断语义等价。
- `delta` 分列新增、删除、同名变化。相同模块内指纹和边均相同的新增项仅列为重命名候选，可能一对多，旧名和新名都参与分析。
- 快照摘要用于核对本地文件，无法验明来源。版本标识取图中模块的源码摘要，不能当作 Git 提交号。工具链、Lake 输入、提取脚本或模块范围变化，快照损坏或引用缺失时，比较器建议全跑。单个任务没有可解析的目标时保留该任务。构建或采集失败时停止使用该次计划。
- 声明图不覆盖所有解析、宏展开、实例搜索、属性和编译器行为。结论限于本次采样，不能凭没有路径就跳过正式核验。

端到端测试另有一组可证伪的对照。定理的命题固定为 `3 ≤ 4`，只有证明用到 `limit`。把它从 4 改成 2 后，下游实际编译失败，保留证明边能选中该文件，删去这条边就会漏选。只改同模块无关定义时，文件仍通过且未被选中。这组构造样例不计入历史样本。

## 32 道变异题

在 Linux 或 WSL2 原生文件系统的干净检出运行，源码须与 Git 索引一致。默认串行。以下两次交换顺序，便于观察预热影响。

```sh
python scripts/benchmark_declaration_shadow.py --workers 3 --full-first > "$OUT/full-first.json"
python scripts/benchmark_declaration_shadow.py --workers 3 > "$OUT/shadow-first.json"
```

两组共用依赖构建和原版验证，分别重新编译每个变体。增量组从新编译的目标提取声明，替换原图中的目标模块，利用旧下游的边预测应编译哪些直接导入方。预测时尚未编译变更后的下游。独立脚本缺少库模块声明时保留调用。全量组实际编译所有计划项，包括首次拒绝后的其余项。这与直接下游采集协议的首拒停跑规则分开计数。没有直接导入方的题只运行局部验证。

每个变体与直接导入方的组合算一次。正例要求原版通过且变体引发下游证明拒绝。两组对已选调用的分类、归属声明和行号必须一致。目标加载未证、环境错误或基线失败时中止，不把缺证当作通过。

## 六道冻结回放题

在包含下列历史提交的可信仓库执行。三个版本对分别涉及共享依赖、单题依赖和无关文件变化。每对沿用同一套三份公开提案轨迹。

```sh
for rev in 635c0004 991d56a1 778fd15a 46558977 e4124c09 f22dbdf7; do
  mkdir "$OUT/$rev"
  git archive "$rev" CnLaw lean-toolchain lakefile.toml lake-manifest.json | tar -x -C "$OUT/$rev"
done
for pair in 635c0004:991d56a1 778fd15a:46558977 e4124c09:f22dbdf7; do
  python scripts/benchmark_declaration_holdout.py "$OUT/${pair%:*}" "$OUT/${pair#*:}" > "$OUT/${pair#*:}.json"
done
```

先复验旧版与冻结记录，再根据题目函数的新旧声明路径选择新版提案。新版另行全跑，与旧版逐条比较完整证明或反例。每次提案算一次，重复提案仍属于原题。题面源码或固定协议漂移时拒绝比较。历史组与变异组分开统计。

如果新旧裁决全部相同，即使完全不选也会得到零次漏选。此时不能据此声称选择器能发现变化，请另看实际拒绝样本和上述证明边对照。

## 如何阅读结果

- `miss_rate` 为漏选数除以实际变化数。`false_positive_rate` 为选中但未变化数除以未变化数。保守回退也计入选择。`fallback_rate` 为回退次数除以全部调用数。分母为零时返回 `null`。漏选会保留报告并以非零状态退出。
- `prepared_ns` 是两组共用的准备耗时。变异组含计划、构建和原版调用，历史组含两端构建和旧版回放。`full_ns`、`incremental_ns` 分别计时，后者含图提取与选择。各自的 `*_total_ns` 加回一次共用准备，表示从准备到该组完成的墙钟耗时，排除解释器启动与最终报告序列化。不要把两组总时长相加作为实际运行时间。
- 输出、运行日志和构建产物都保存在本地。实跑顺序、机器负载与工具链预热均影响耗时，调用数减少不保证总时间按比例下降。
