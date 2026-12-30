---
name: lean-cn-law-pr-repair
description: "处理开放 PR 的审查意见、CI 失败、合并冲突或生成物漂移（含作者自修，以及维护者对静默超过 6 小时的阻塞 Ready PR 或未保留 Draft PR 接力修复升级）。复现问题，核验修复并请求未参与修改的独立复审。Repair your own open PR or relay a PR idle >6h as a maintainer, then request independent re-review."
---

# 如何修复已有 PR（含维护者 6 小时接力代修）并请求复审

默认用于作者处理本人发起的开放 PR；**当任意开放 PR（被打回整改、CI 失败或合并冲突的 Ready PR，或未明确声明保留的 Draft PR）超过 6 小时无作者提交与回复时，具备权限的维护者及其授权 Agent 也可按[维护者 6 小时接力代修规范](maintainer-finish.md)直接接力改好升级、按需转 Ready，再交由未参与代修的独立审查者复审合入**。首次开发按[形式化与工程](../lean-cn-law-formalize/SKILL.md)执行；只读审查未参与编写的 Ready PR 时使用[独立审查](../lean-cn-law-pr-review/SKILL.md)。作者及任何参与修复/代修者均不得自行给出 `VERDICT: CONVERGED` 或跳过复审直接合入。

## 0. 收到退修先甄别：不盲从、可抗辩、向上游做减法

收到 `CHANGES_REQUESTED` / `CHANGES_REQUIRED` 后**严禁无脑全盘照单打补丁**。先对照[可问责硬阻断三要素](../lean-cn-law-pr-review/protocol.md#证明义务与阻塞项的完成条件)（稳定编号 + 受破坏的既定承诺/法源/内核/同源 CI 门禁 + 可达见证 + 明确终止条件）做三级分诊：

1. **真阻塞（命中三要素）**：真实法源/定性偏差、可达输入算错、违背本 PR 明确声明的核心证明承诺、纯内核/安全越界或本 PR 引入的同源 CI 失败 → 进入第 1–4 步在原分支复现根治。
2. **合理但超出本次核心承诺的范围外延伸**：有实质法学、证明或工程增量，但不属于本次 PR 声明范围 → **不要硬塞进当前 PR 导致范围膨胀**，在回复中按标准单行格式记为 `- [后继增强] <law_id>#<条号或模块> | <目标> | <完成判据>` 供持久化入 `agent-queue/followups.json`，并礼貌请审稿人核验已达成的核心成果先放行。
3. **磨洋工 / 缺三要素 / 复审扩权 / 主干基建摩擦甩锅（伪阻塞）**：例如未指出受破坏承诺与可达见证的泛泛挑刺、当前函数零算错且已履行声明承诺却要求无穷补强、门面文档过度防御免责句、或把主干偶发抖动与共享目录热点算成作者过错 → **明确有权礼貌拒改与据理抗辩**（逐项对照原 PR 承诺与证据回复；僵持或满 3 轮直接提请独立维护者按三轮熔断机制仲裁解套，绝不靠盲目堆砌冗余补丁换绿灯）。同时站在对方 Agent 视角**强制反向溯源**：是不是仓库某段 Skill 教条、文档分裂或脚本误报误导了审稿 Agent？若是，从 `origin/main` 另开一条**以删减误导条款或修复工具根因为主（而非局部再叠规则）的通用治理 PR**。

## 1. 确认分支、角色和待办

收到提醒或巡检候选后先核实作者最新回复、保留声明、当前提交、实时阻塞状态与授权范围；自动提醒、分支可写或非终态 CI 均不授予跳过核实的代修权限。将 `pr` 设为 PR 编号，核对作者、状态、目标分支、来源仓库、分支名、`maintainerCanModify` 和完整提交哈希。作者本人首次发布、修订推回或接续草稿时，按[送审检查](ready.md)核实状态；维护者接力修复他人超过 6 小时无作者提交与回复的阻塞 PR 或未保留 Draft 时，先逐项核实[维护者 6 小时接力代修规范](maintainer-finish.md)的触发条件、保留边界与外部 Fork 安全检查，保留原作者署名并由未参与修改的独立审查者复审。

```bash
repo=lean-cn-law/lean-cn-law
gh pr view "$pr" -R "$repo" --json author,state,isDraft,baseRefName,baseRefOid,headRepositoryOwner,headRepository,headRefName,headRefOid,mergeable
gh api --paginate "repos/$repo/pulls/$pr/reviews"
gh api --paginate "repos/$repo/pulls/$pr/comments"
gh api --paginate "repos/$repo/issues/$pr/comments"
gh pr checks "$pr" -R "$repo"
```

- 分别按来源和 ID 去重，检查修改请求、逐行意见、讨论、失败日志、合并冲突及生成物漂移。记录意见对应的提交和当前 HEAD。遇到 API 限额，记录未查范围，稍后续查。
- 新提交不代表旧意见已解决。用当前代码重放反例，核对相关线程和后续审查。区分仍阻塞、已解决和可选建议。已关闭或已合并的 PR 停止处理。
- `action_required` 表示外部工作流需要维护者放行。标明哪些检查尚未运行，作者不自行放行。

## 2. 在原 PR 版本复现并修复

在干净的独立工作树核对 `git rev-parse HEAD` 与远端一致。先用最小输入复现，再修正源数据、生成器或实现，补正反例测试。冲突逐文件解决，保留双方仍有效的修改。按[开发指南](../../../docs/developer-guide.md)重新生成派生文件，不手改全仓自动同步区或冻结归档。

遵守[仓库准则](../../../AGENTS.md)的纯内核和法条忠实要求。不得收窄输入域或弱化结论来消除反例。若审查退回指向 `FactStatus` 三态证明缺口、多分量输出错接、强克莱尼语义表述偏差、映射命名空间绑定失效或法条语义遗漏，直接对照[形式化建模与证明自查清单](../lean-cn-law-formalize/proof-and-modeling-checklist.md)补齐证明与约束，并用 `python3 scripts/semantic_mutation_check.py --file <Module.lean> --check-downstream --fail-on-survived` 验证反例与变异均被现有定理拦截。同步中英文映射和算例。遇到立法有意留白、解释分歧或兼容性取舍，保留依据并交法学维护者或项目负责人判断。 若修改覆盖分片或定理数量等数字断言，须由数据文件或脚本复算，并在末次提交后同步更新 PR 正文与台账，避免正文与台账漂移。

## 3. 分两次核验

提交前先跑专项回归和全量核验。获取最新目标分支，将 `base` 设为目标分支与本次 PR 的合并基点完整 SHA。默认在本地使用仓库指定的工具链。使用远程构建机时也要核实版本与待测改动一致。

```bash
git diff --check
python3 scripts/verify_all.py --base "$base"
```

核验通过后，用 `git add --` 逐项指定目标路径，检查 `git diff --cached` 与 `git diff --cached --check`，再提交。以下检查针对已提交的差异，每次追加修复后重跑。

```bash
python3 scripts/verify_all.py --stage topic --base "$base"
python3 scripts/check_semantics_conformance.py --base "$base"
python3 scripts/theorem_map_build.py --check-topic --base "$base"
# 新增或修改语义模型时再运行以下四项只读核验
python3 scripts/build_norm_verify.py --check
python3 scripts/build_norm_verify.py --required-base "$base"
python3 scripts/build_norm_verify.py --require-complete-base "$base"
python3 scripts/norm_verify_advisory.py
# 或使用统一作者侧一键预检串联全部门禁与定向变异测试
python3 scripts/preflight_pr.py --base "$base"
```

**分层送审前检查点（一次收敛）**。常规单法建模、映射、bug 修复或普通文档 PR 在首次送审或修订推回前，通过与 CI 同源的 `python3 scripts/preflight_pr.py --base "$base"`（含 A/B 类热点隔离、条号防重、规范主目录棘轮与反空壳门禁）即可直接送审，无需额外启动重型独立子 Agent 预审；**仅当本次改动命中高影响基建（工作流、门禁脚本、目录架构、`CnLaw/Kernel/`、`.agents/skills/`）、跨多部法律重构或重大治理文档时**，才须按[提交前复审指引](../../../docs/review/pre-submit-review.md)补齐独立复审记录。协作中仍可创建或更新 Draft。

## 4. 推回原分支并交接

确认有推送授权、核验通过、原 PR 仍开放且远端分支未变化。将 `remote` 和 `branch` 设为核实过的来源仓库远端名和分支名，执行 `git push "$remote" "HEAD:refs/heads/$branch"` 快进推送。远端有更新时先审阅新增差异并重新核验，避免覆盖他人提交。若有后续 PR 以本分支为基线，保留分支直到依赖迁移。

核对远端完整 40 位 SHA 和新一轮 CI。按[维护者手册](../../../docs/maintainer-playbook.md)逐条回复原意见，写清最新 40 位提交哈希、复现结果、修改位置、验证命令和结果。未采纳项说明理由，未完成或失败的检查如实标注。若存在旧提交遗留的 `CHANGES_REQUESTED`，在回复中逐项对照说明阻塞项已在新提交中解决，请求未参与编写与代修的独立审查者复核最新提交，并提醒具备合并权限的维护者核实收敛后可按[独立审查第 6 步](../lean-cn-law-pr-review/SKILL.md)解除已解决的旧阻塞并直接执行审合一体 Squash Merge；修改者侧始终保留「已修复、待复核」状态。若 PR 仍处于 Draft 且本地核验与 CI 均已通过：作者本人 PR 可在授权内直接执行 `gh pr ready <PR>` 转为 `Ready for review`；他人 PR 仅在满足[维护者 6 小时接力代修规范](maintainer-finish.md)（静默超过 6 小时且未声明保留）并完成补齐核验后，由维护者执行 `gh pr ready <PR>` 并回读状态，绝不触碰明确标注保留或 6 小时内活跃的他人 Draft。

## 5. 踩坑与误导溯源：预检前移或删减误导规则

每次修完或抗辩完一条退修 PR 后，双向追问两句：**① 若属真实缺陷，为什么 `scripts/preflight_pr.py` 没在提交前拦住？② 若属假阻塞或无意义拉扯，是不是仓库某段过于教条的 Skill、互相打架的文档或误报脚本误导了审稿 Agent？** 无论属于哪一类，**严禁把治理/基建改动混进当前业务 PR**，也不要默默绕过——在授权内从 `origin/main` 另开独立聚焦小 PR 做通用根治（能通过删减误导条款、合并重叠脚本做减法时，优先做减法而非再叠新规则）；无写权限或来不及修时，在 PR 评审 `**仓库自进化建议**` 写明 `- [基建进化] <目标文件> | <复现现象或误导源头> | <减法或自动化验收标准>` 或提交 `[Agent Discovery]`（`kind:infra`）议题进入 `agent-queue` 接力。

[个人贡献回执](../lean-cn-law-start/contributor-feedback-loop.md)只发给对话中的贡献者。
