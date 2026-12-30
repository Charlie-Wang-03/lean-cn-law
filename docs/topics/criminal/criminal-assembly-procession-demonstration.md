# 非法集会、游行、示威：刑法第296条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-assembly-procession-demonstration.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyProcessionDemonstrationCrime.lean) · [映射分片](../../mapping/criminal/criminal-assembly-procession-demonstration.md)

《刑法》第296条规定：举行集会、游行、示威，未依照法律规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对集会、游行、示威的负责人和直接责任人员，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“举行集会、游行、示威”“未依照法律规定申请或者申请未获许可”“未按照主管机关许可的起止时间、地点、路线进行”“拒不服从解散命令”“严重破坏社会秩序”“负责人和直接责任人员”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第296条（构成要件）**：举行集会、游行、示威 ∧（未依法申请 ∨ 申请未获许可 ∨ 未按许可时间地点路线进行）∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 负责人和直接责任人员 → 构成要件成立。
- **第296条有期徒刑幅度**：五年以下为 6–60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。

## 算例与边界

- 举行 + 未申请（或申请未获许可，另一支否定）+ 拒不服从解散命令 + 严重破坏社会秩序 + 负责人 → 成立；未按许可时间地点路线 → 成立；任一其他要件否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **“依照法律规定申请”“主管机关许可”**：集会游行示威法的申请与许可程序。
2. **“拒不服从解散命令”“严重破坏社会秩序”**：认定标准。
3. **“负责人和直接责任人员”**：范围与区分。

## 范围与验证

- 模型证明的是第296条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyProcessionDemonstrationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyProcessionDemonstrationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
