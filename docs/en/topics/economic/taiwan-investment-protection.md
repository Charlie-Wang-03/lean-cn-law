## Taiwan Investment Protection Law Article 4: Nationalization Prohibition and the Expropriation Exception

This note addresses one structural question: the first clause of Article 4 prohibits “nationalization” and “expropriation” together, while the exception after the semicolon mentions only “expropriation”. Two defensible readings arise, and an unstated interpretive choice should not erase the difference.

### Text

> 国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿。

### Two readings

1. **Literal reading**: “nationalization” and “expropriation” are parallel prohibitions in the first clause; the second clause opens only “expropriation”. Nationalization is therefore always prohibited, while expropriation is subject to the four conditions.
2. **Functional reading**: nationalization may take the form of acquiring ownership or control of an investment and can be treated as a species of expropriation; the second clause may therefore cover it.

The two readings reach opposite results when all four conditions hold. The Lean theorem `readings_diverge_on_nationalization` proves that divergence without choosing a winner for legal review.

### Four conditions

Expropriation requires all of the following:

- special circumstances;
- the needs of social public interest;
- legal procedure;
- corresponding compensation.

`expropriation_iff` proves that all four must hold. `missing_compensation_blocks` and `missing_procedure_blocks` prove that a definite denial of compensation or procedure blocks the measure. `pending_compensation` proves that compensation left unresolved yields an undetermined result when the other three conditions hold. Any definite denial takes precedence; the result is undetermined only if none is denied and at least one remains unresolved.

Articles 5, 22 and 28 of the [Implementing Rules (2020 revision)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_ece8962d95464c53aacd4001daf3ecd9.html) qualify the scope. Article 5 directs analogous application of relevant foreign-related economic laws and administrative regulations where the Act and Rules are silent. Article 22 already requires the investment's value immediately before the expropriation decision plus reasonable-rate interest from expropriation to payment, with lawful foreign-exchange conversion and remittance. Omission of required interest therefore precludes treating corresponding compensation as established; valuation, rate and other applicable rules require separate assessment. Article 28 permits analogous application of the Rules to mainland investment through organizations established by Taiwan compatriots in other countries or regions. The direct-definition model does not adjudicate that separate route.

### Two open points

- **Requisition**: Article 4 does not mention “requisition”. The module leaves that branch undetermined and does not automatically open it when the four conditions hold. Whether another legal norm governs requisition requires separate review.
- **Compensation standard**: Article 4 uses “corresponding compensation”; Article 22 of the Rules further specifies valuation and interest. `literal_gate_ignores_timeliness_and_fairness` establishes only model insensitivity to two unused fields with corresponding compensation held fixed. Applicability of additional timeliness and fairness requirements remains for legal review.

### Conclusion boundary

This topic does not classify any provision as a `legislativeDefect`. The checkable results are: under the literal model nationalization is absolutely prohibited, expropriation requires all four conditions, and requisition is not covered by the text; the functional and literal readings genuinely diverge on nationalization. The interpretive choice and the compensation standard remain open for legal review.
