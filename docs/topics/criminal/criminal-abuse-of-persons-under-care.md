# 虐待被监护、看护人：刑法第260条之一的构成要件、单位犯罪与从一重规则

[English](../../en/topics/criminal/criminal-abuse-of-persons-under-care.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfPersonsUnderCareCrime.lean) · [映射分片](../../mapping/criminal/criminal-abuse-of-persons-under-care.md)

《刑法》第260条之一规定：对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人虐待被监护、看护的人，情节恶劣的，处三年以下有期徒刑或者拘役。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。有第一款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。本专题分离构成要件、有期徒刑幅度、单位犯罪与从一重规则。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十条之一第1款、第2款、第3款；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“未成年人、老年人、患病的人、残疾人等”“负有监护、看护职责”“虐待”“情节恶劣”“单位”“直接负责的主管人员和其他直接责任人员”“同时构成其他犯罪”“处罚较重的规定”的认定，与第260条虐待罪及其他犯罪的竞合，罚金数额，拘役等主刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第260条之一第1款（构成要件）**：对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人 ∧ 虐待被监护、看护的人 ∧ 情节恶劣 → 构成要件成立。
- **第1款有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。
- **第260条之一第2款（单位犯罪）**：单位 ∧ 犯第1款之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照第1款处罚。
- **第260条之一第3款（从一重规则）**：有第1款行为 ∧ 同时构成其他犯罪 → 依照处罚较重的规定定罪处罚；何者为较重的规定由外部核定。

## 算例与边界

- 三项要件均成立 → 构成要件成立；负有监护、看护职责否定、虐待否定或情节不恶劣任一成立 → 否定；一项待核而其余成立 → 未定；一项已否定且另一项待核 → 否定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。
- 单位犯罪：单位且犯第1款之罪 → 成立；单位否定或未犯第1款之罪 → 否定；单位未定而犯第1款之罪 → 未定。
- 从一重规则：有第1款行为且同时构成其他犯罪 → 规则适用；二者之一否定 → 不适用；同时构成其他犯罪未定 → 未定。

## 待法学复核的问题

1. **“未成年人、老年人、患病的人、残疾人等”**：“等”所涵盖的其他被监护、看护对象；“负有监护、看护职责”的主体范围（养老、托育、医疗、特教等机构人员）。
2. **“虐待”“情节恶劣”**：行为方式与情节恶劣的认定标准及相关司法解释。
3. **单位犯罪与从一重**：单位犯罪中直接负责的主管人员和其他直接责任人员的范围；第3款与第260条虐待罪、第234条故意伤害罪等罪的竞合适用。

## 范围与验证

- 模型证明的是第260条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfPersonsUnderCareCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfPersonsUnderCareCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第260条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abuse-of-persons-under-care.json`](../../../data/semantic_coverage/criminal-abuse-of-persons-under-care.json)。
