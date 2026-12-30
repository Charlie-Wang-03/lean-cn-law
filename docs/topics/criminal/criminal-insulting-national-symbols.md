# 侮辱国旗、国徽、国歌：刑法第299条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-insulting-national-symbols.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/InsultingNationalSymbolsCrime.lean) · [映射分片](../../mapping/criminal/criminal-insulting-national-symbols.md)

《刑法》第299条规定：在公共场合，故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱中华人民共和国国旗、国徽的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。在公共场合，故意篡改中华人民共和国国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌，情节严重的，依照前款的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“在公共场合”“焚烧、毁损、涂划、玷污、践踏等方式”“侮辱”“篡改”“歪曲、贬损”“其他方式”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第299条第1款（构成要件）**：在公共场合 ∧ 故意以焚烧、毁损、涂划、玷污、践踏等方式侮辱国旗、国徽 → 构成要件成立；有期徒刑 6–36 个月。
- **第299条第2款（构成要件）**：在公共场合 ∧ 故意篡改国歌歌词、曲谱，以歪曲、贬损方式奏唱国歌，或者以其他方式侮辱国歌 ∧ 情节严重 → 构成要件成立；依照第1款的规定处罚（有期徒刑 6–36 个月）。

## 算例与边界

- 第1款：公共场合 + 侮辱国旗、国徽 → 成立；任一否定 → 否定；某一未定而另一成立 → 未定。
- 第2款：公共场合 + 侮辱国歌 + 情节严重 → 成立；任一否定 → 否定；某一未定而其余成立 → 未定。
- 月数边界（两档同）：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“在公共场合”“其他方式”**：公共场合的范围与“其他方式”的外延。
2. **“侮辱”“篡改”“歪曲、贬损”**：认定标准。
3. **“情节严重”**：第2款情节严重的认定标准。

## 范围与验证

- 模型证明的是第299条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsultingNationalSymbolsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsultingNationalSymbolsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
