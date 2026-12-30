## 《国家公园法》第 55、56 条与第 58 条：分区罚则的跨条差异（`CnLaw/Semantics/Ecology/NationalPark/ZoneFines.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，《国家公园法》，全国骨架 `cn_07_026`，2026-01-01 施行）：

- 第 55 条（核心保护区）：开展第 27 条规定**以外**的活动，可以处**十万元以下**；违法修筑设施或工程建设，处**十万至一百万元**；造成生态破坏，处**一百万至五百万元**。
- 第 56 条（一般控制区）：开展第 28 条规定**以外**的活动，可以处**五万元以下**；违法修筑设施或工程建设，处**五万至五十万元**；造成生态破坏，处**五十万至二百万元**。
- 第 58 条：开展第 27、28 条规定**以内**的活动但未采取必要措施，可以处十万元以下；造成生态破坏的，核心保护区**十万至五十万元**，一般控制区**五万至二十万元**。

第 58 条已由 `NationalPark/ProtectiveMeasures.lean`（#2116）建模，本专题不重复，只补第 55、56 条并核对三条之间的关系。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 55、56 条：两个分区 × 三档违法形态的罚款区间 | `zoneBand`、`zoneBandModel` | — |
| 同一分区内相邻两档首尾相接（上一档上限 = 下一档下限） | `zoneBand` | `adjacent_tiers_meet` |
| 同一分区内三档下限与上限都单调不减，无条内倒挂 | `zoneBand` | `tiers_monotone` |
| 同一档位下核心保护区上限不低于一般控制区 | `zoneBand` | `core_not_lighter` |
| 第 58 条生态破坏档（范围内活动未采取必要措施）：核心区 10–50 万元，一般区 5–20 万元 | `art58DamageBand`、`art58Model` | — |
| 同为生态破坏，第 55、56 条的下限与上限都严格高于第 58 条同档 | `zoneBand`、`art58DamageBand` | `out_of_scope_strictly_heavier` |
| 两档下限与上限之比恒为十倍（经由 `zoneBandModel` 与 `art58Model` 核验） | `zoneBandModel`、`art58Model` | `tenfold_gap` |
| 第 58 条核心区（范围内活动未采取必要措施）生态破坏上限低于第 55 条修筑设施上限 | `zoneBand`、`art58DamageBand` | `in_scope_cap_below_construction_cap` |
| 20 万元同时落在第 58 条核心区生态破坏档与第 55 条修筑设施档内 | `zoneBand`、`art58DamageBand` | `bands_overlap_at_two_hundred_thousand` |

**第一处结论：条内没有倒挂。** 第 55、56 条各自的三档金额首尾相接（核心区 10 万 / 10 万–100 万 / 100 万–500 万；
一般区 5 万 / 5 万–50 万 / 50 万–200 万），下限与上限都单调不减，且核心保护区在任何一档的上限都不低于一般控制区。
这部分是防误报的核对结果，不作为缺陷。

**第二处结论：跨条差异。** 同是「造成生态破坏」，第 55、56 条（超范围活动）的下限与上限区间均为第 58 条（范围内活动**未采取必要措施**）的十倍，
两个分区都一样。更进一步：在「开展第 27 条规定以内活动且未采取必要措施」的前提下，第 58 条核心保护区生态破坏的上限（50 万元）低于第 55 条超范围违法修筑设施的上限（100 万元）。
本专题只核对这一金额关系，不评价该差异是否属于立法有意区分两类违法形态，也不据此登记缺陷。

**建模边界**：金额以元计，均含本数。不判断个案活动是否属于第 27、28 条列举范围，不判断是否造成生态破坏，
也不判断违法修筑设施与生态破坏是否可以同时成立。

## 查重与覆盖说明

- `NationalPark/ProtectiveMeasures.lean`（#2116）覆盖第 30、58 条；本专题不重复第 58 条的要件建模，只引用其生态破坏档的金额。
- 统一缺陷账本中《国家公园法》零条目；`gh pr list --state open` 无国家公园专题。
- `data/semantic_coverage` 此前仅登记该法第 30、58 条；本专题新增第 55、56 条。

## 复验

```sh
lake env lean CnLaw/Semantics/Ecology/NationalPark/ZoneFines.lean
python scripts/semantic_coverage.py --law-id cn_07_026
python scripts/verify_all.py --stage topic --base origin/main
python scripts/check_semantics_conformance.py --base origin/main
```
