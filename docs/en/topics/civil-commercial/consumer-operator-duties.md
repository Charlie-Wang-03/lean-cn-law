# What are an operator's basic duties? Boundaries of Consumer Rights Protection Law Arts. 16–19

[中文](../../../topics/civil-commercial/consumer-operator-duties.md) · [Lean model](../../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/OperatorGeneralDuties.lean) · [Mapping](../../mapping/civil-commercial/consumer-operator-duties.md)

When supplying goods or services, an operator must perform duties according to law and agreement, act honestly, hear consumer opinions, protect safety and respond to defects. Articles 16–19 of the Consumer Rights Protection Law set out these general duties. This topic models each article and complements existing topics on quality guarantees, returns and defect burden of proof.

## Sources and scope

- [Consumer Rights Protection Law of the PRC](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html) (2013-10-25 second amendment, effective 2014-03-15, `cn_03_006`), Articles 16–19.
- Operator duties from Article 20 onward and Articles 23–25 quality/return rules are covered by existing topics and not duplicated here.
- Not covered: concrete findings on quality and safety, whether an agreement violates law, unfair/unreasonable terms and forced transactions, supervision methods, defects and danger, propriety and timeliness of measures, and recall cost amounts.

## Boundaries proved by the model

- **Article 16 (law, agreement and fair dealing)**: three components record whether statutory duty exists, whether an agreement is enforceable (agreement exists and does not violate law), and whether fair dealing is compliant (honest operation and consumer protection without unfair/unreasonable terms or forced transactions).
- **Article 17 (hearing opinions and accepting supervision)**: both hearing consumer opinions and accepting consumer supervision must hold; any clearly negated item makes compliance negated, and pending facts remain undetermined.
- **Article 18 (safety protection)**: goods or services must meet personal/property safety requirements; where they may endanger safety, true explanation, clear warning and stated methods for proper use and preventing harm are required; operators of business premises must fulfil security obligations. The model separates goods/services safety from premises safety.
- **Article 19 (defect response and recall costs)**. When an operator discovers a defect endangering personal or property safety, it must immediately report to the authorities, inform consumers and take appropriate measures. A recall independently requires the operator to bear the necessary costs consumers incur because of it.

## Examples and boundaries

- An agreement exists and does not violate law: performance according to agreement is enforceable; an agreement violates law: not enforceable; no statutory duty and no valid agreement: relevant components negated.
- Hearing opinions and accepting supervision both hold: compliant; either negated: non-compliant; only one pending: compliance undetermined.
- Goods meet safety requirements with no danger: goods-safety compliance; possible danger without true explanation or clear warning: non-compliant; whether danger exists is pending: remains undetermined.
- A product has been recalled and the operator refuses to cover necessary return shipping. Compliance is negated even if it is unclear whether the operator discovered the defect. If the response duty is ruled out and payment remains unknown, overall compliance remains undetermined.

## Questions for legal review

1. Findings of statutory/agreed duties and unfair/unreasonable terms under Article 16.
2. Methods and standards for hearing opinions and accepting supervision under Article 17.
3. Findings of “may endanger personal/property safety,” adequacy of warnings and explanations, and scope of premises security obligations under Article 18.
4. Time limit of “immediately,” findings of defect and danger, propriety of measures and scope of necessary recall costs under Article 19.

## Scope and verification

- Proofs establish logical consequences of Articles 16–19 on given facts; performance, danger, defects and costs are determined externally, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Run `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ConsumerProtection/OperatorGeneralDuties.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived`. Count invalid mutations separately.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice`, `Quot.sound`.
- All quotations were checked verbatim against `corpus/consumer_protection_law.md`; national coverage entries are in [`data/semantic_coverage/consumer-operator-duties.json`](../../../../data/semantic_coverage/consumer-operator-duties.json).
