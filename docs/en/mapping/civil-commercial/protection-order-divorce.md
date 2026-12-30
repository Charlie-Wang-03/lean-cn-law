# Protection orders, evidence and renewed divorce proceedings

Module `CnLaw.Semantics.CivilCommercial.Family.ProtectionOrderDivorce`, namespace `CnLaw.Semantics.Family.ProtectionOrderDivorce`.

Articles 9 and 11 of the Supreme People's Court's provisions on personal safety protection orders, Interpretation No. 17 of 2022, effective 1 August 2022: [official text](https://www.court.gov.cn/fabu/xiangqing/366021.html). Article 9 refers to all three paragraphs of [Article 108 of the 2022 revised civil procedure interpretation](https://ipc.court.gov.cn/zh-cn/news/view-6228.html); Article 11 originally referred to [Article 127 item 7 of the Civil Procedure Law as revised in 2021](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94694), applicable when the interpretation was issued. [Article 127 item 7 of the 2023 revision](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) is a comparison with the identically numbered provision in a later version, [effective 1 January 2024](https://www.court.gov.cn/xinshidai/xiangqing/410562.html). The protection-order interpretation has a pending source key, not a national-law projection.

The four `evidenceRule` components are the duty of comprehensive assessment, finding the fact present under the ordinary standard, finding it absent under the ordinary standard, and referral to a special standard. High probability and uncertainty after rebuttal are judicial assessments of evidence and relevant facts, not automatic consequences of an order. Judicial uncertainty differs from a missing model input. The two directions are parallel without an invented priority; the special standard must be assessed separately.

`refilingRule` returns the specific Article 11 path and actual judicial recognition. The latter preserves the external input even when the path is negative; a negative path does not exclude other new circumstances. Admission and divorce are outside scope. The respondent's violation must follow the denial judgment or reconciliation and must itself constitute the domestic violence.

`evidence_spec`, `refiling_spec`, and `combined_spec` specify each public entry's complete output for every input. Strong Kleene three-valued logic makes a conjunction negative when a necessary condition is negative even if another remains undetermined. Synthetic examples are in the module. Formal text projection, current validity and independent legal review remain open.

The source position is Article 127 paragraph 1; the quotation is its item 7, not the full paragraph.

| Theorem | Meaning and scope |
| --- | --- |
| `evidence_spec` | Specifies all four evidence-assessment outputs for every input. |
| `refiling_spec` | Specifies the particular refiling path and externally supplied judicial recognition for every input. |
| `combined_spec` | Specifies the combined evidence and refiling outputs for every input. |
| `source_bindings` | Fixes source positions, quotations and supporting sources; it is not independent text verification. |
| `combined_source_binding` | Fixes the combined rule’s primary and supporting sources. |
