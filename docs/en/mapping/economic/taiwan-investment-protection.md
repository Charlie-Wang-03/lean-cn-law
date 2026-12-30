## Scope of Taiwan Investment and the Expropriation Exception

This topic verifies Article 2 (paragraph 1 statutory application and fallback referral; paragraph 2 scope definition) and Article 4 of the [Taiwan Compatriots Investment Protection Law](http://www.npc.gov.cn/npc/c2/c30834/201912/t20191231_304364.html). The text was adopted on 5 March 1994, amended on 3 September 2016 and again on 28 December 2019 (authoritative edition `2019-12-28`), and has been in force since 1 January 2020. The Lean module is `CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation`; registration is in `data/semantic_coverage/taiwan-investment-protection.json` (`cn_05_018`), and whole-law NormVerify registration is in [`scripts/norm_verify_registrations/cn_05_018.json`](../../../../scripts/norm_verify_registrations/cn_05_018.json).

The law previously had semantic evidence registered only for Articles 5, 6 and 10 by the [Proceeds topic](taiwan-investment-proceeds.md); this topic follows the roadmap's Layer-3 focused-verification track to cover Articles 2(2) and 4 without overlapping those provisions or classifying a defect.

### Sources and duplicate check

- Article 2(2): “本法所称台湾同胞投资是指台湾地区的公司、企业、其他经济组织或者个人作为投资者在其他省、自治区和直辖市投资。”
- Article 4: “国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿。”
- Both quotations were checked word-for-word against the official page above on 14 December 2026.
- `cn_05_018` already had Articles 5, 6 and 10 registered by the [Proceeds topic](taiwan-investment-proceeds.md); this topic adds only Articles 2(2) and 4 without overlapping those provisions, and no open PR covers those two provisions. The existing `results/admin_regs/faults.jsonl` candidate `7eb4e97fb47d` only records a cross-level definition difference between Article 2(2) and Article 2(1) of the implementing regulation. This topic does not repeat that definition comparison; it verifies investment scope and the Article 4 structure.
- The module does not directly apply Article 20 of the Foreign Investment Law. The two laws have different addressees and referral relationships; the foreign-investor compensation standard cannot simply be transplanted to Taiwan compatriot investors. That comparison remains background for legal review, not a Lean theorem.

### Investment scope

| Theorem | What is checked |
| --- | --- |
| `art2p1_application_iff` | Article 2(1): Taiwan compatriot investment is governed by this Law; where this Law is silent and other national laws or administrative regulations provide for Taiwan compatriot investment, those provisions apply. |
| `inScope_established_iff` | Only a Taiwan-region investor investing in another province, autonomous region or municipality falls within Article 2(2). |
| `inScope_negated_iff` | A clearly different investor origin, or a destination in the Taiwan region, Hong Kong, Macao or abroad, is outside the statutory definition. |
| `foreign_investor_out`, `hong_kong_macao_out` | The two express exclusion routes. |
| `unresolved_origin_pending` | An unresolved origin with an established mainland provincial destination remains undetermined; an expressly excluded destination still yields negation. |

The model treats “other provinces, autonomous regions and municipalities” as one verified mainland provincial destination category. It does not enumerate all administrative divisions. A destination in the Taiwan region, Hong Kong, Macao or abroad is not an “other province, autonomous region or municipality”. Investor eligibility, investment form, market access and actual control remain external facts.

### Article 4: nationalization and expropriation

The first clause prohibits “nationalization” and “expropriation” together. The exception after the semicolon mentions only “expropriation”. The module keeps two readings side by side:

- **Literal reading**: nationalization is always prohibited; the exception opens only expropriation.
- **Functional reading**: nationalization may be treated as a form of expropriation and enter the same four-condition exception.

The four conditions are special circumstances, public interest, legal procedure and corresponding compensation. All four must hold. Any definite denial blocks the measure; the result is undetermined only if no condition is denied and at least one is unresolved. “Corresponding compensation” is an external legal judgment; no uniform amount is assumed.

Articles 5, 22 and 28 of the [Implementing Rules (2020 revision)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_ece8962d95464c53aacd4001daf3ecd9.html) qualify the scope. Article 5 directs analogous application of relevant foreign-related economic laws and administrative regulations where the Act and Rules are silent. Article 22 already requires the investment's value immediately before the expropriation decision plus reasonable-rate interest from expropriation to payment, with lawful foreign-exchange conversion and remittance. Omission of required interest therefore precludes treating corresponding compensation as established; valuation, rate and other applicable rules require separate assessment. Article 28 permits analogous application of the Rules to mainland investment through organizations established by Taiwan compatriots in other countries or regions. The direct-definition model does not adjudicate that separate route.

| Theorem | What is checked |
| --- | --- |
| `expropriation_iff`, `expropriationGate_negated_iff`, `expropriationGate_undetermined_iff` | Full three-valued characterization of the four expropriation conditions (established iff all four hold; negated iff any is denied; undetermined iff none is denied and at least one is unresolved). |
| `permittedReading_expropriation_three_valued`, `permittedReading_functional_nationalization_three_valued`, `permittedReading_procedure_three_state_witness` | Direct three-valued characterization on `permittedReading.expected` for expropriation under both readings and nationalization under the functional reading, with the legal-procedure undetermined/negated/established witnesses. |
| `all_conditions_necessary`, `compensation_required`, `procedure_required` | Reverse inference of the necessary conditions. |
| `missing_compensation_blocks`, `missing_procedure_blocks` | A definite denial of compensation or legal procedure blocks expropriation. |
| `pending_compensation` | With the other three conditions established and compensation unresolved, expropriation remains undetermined. |
| `nationalization_forbidden_literal` | Under the literal reading, nationalization is prohibited in every fact pattern. |
| `nationalization_functional_iff` | Under the functional reading, nationalization shares the same four conditions. |
| `readings_diverge_on_nationalization` | When all four conditions hold, the literal reading still prohibits nationalization while the functional reading permits it. |
| `requisition_unresolved` | Article 4 does not mention “requisition”; that branch remains undetermined and is not automatically opened by the four conditions. |
| `literal_gate_ignores_timeliness_and_fairness` | The literal model is insensitive to “timely” and “fair and reasonable”; even if both are negated, the four express conditions still permit expropriation in this model. |

The last result establishes only insensitivity of the model to two unused fields when corresponding compensation is held fixed. Article 22 of the Rules already specifies valuation and interest; the theorem does not establish that omitted interest or unfair compensation is legally permitted. The applicability of further timeliness and fairness requirements and the treatment of nationalization as expropriation remain for legal review.

### Worked cases

Assume all four conditions hold:

- Expropriation: permitted under the literal reading.
- Nationalization: still prohibited under the literal reading; permitted under the functional reading.
- Requisition: undetermined.

If the first three conditions hold and corresponding compensation is definitely denied, expropriation is blocked. If the first three conditions hold and compensation is unresolved, expropriation remains undetermined. If all four conditions hold but timely and fair-reasonable compensation are both denied, the literal model still permits expropriation, showing that the model does not cover those two dimensions.

### Verification

```text
lake build CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation
# 23 public theorems checked with #print axioms: standard Lean axioms only
python scripts/semantic_coverage.py
```

This topic does not classify any provision as a `legislativeDefect`. The functional reading of nationalization, whether corresponding compensation absorbs timeliness and fairness, and whether requisition is governed by other laws remain open for legal review.
