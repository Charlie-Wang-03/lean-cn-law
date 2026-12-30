## Public disclosure, reporting of overdue payments and retaliation

[Regulation on Ensuring Payments to Small and Medium-sized Enterprises](https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml) (State Council Order No. 802, edition 2025-03-17, effective 2025-06-01).

Module `CnLaw/Semantics/Economic/SmePayments/DisclosureAndRemedies.lean`, namespace `CnLaw.Semantics.SmePayments.DisclosureAndRemedies`.

Public disclosure by a public institution does not replace a report to the competent authority. A large enterprise that publishes information but conceals facts may still face market supervision. Articles 18–20, 22, 34 and 35 separate these consequences and protect SMEs and staff seeking payment or lodging a complaint.

| Provision | Rule and boundary | Lean checks |
| --- | --- | --- |
| 18(1) | Public bodies and public institutions must disclose the previous year’s overdue unpaid contract count, amount and other required information through accessible channels. The March 31 wording is assessed externally. | `public_disclosure_breach_iff` |
| 18(2) | Large enterprises must include overdue unpaid contract counts, amounts and other required information in the annual report and publish via the National Enterprise Credit Information Publicity System. Truthfulness is checked separately. | `annual_disclosure_breach_iff` |
| 34 | Missing annual disclosure, concealment or falsification by a large enterprise engages market supervision. The form of enforcement is not determined here. | `market_supervision_iff` |
| 19 | Separate inclusion in risk and compliance systems from urging a wholly owned or controlled subsidiary to pay promptly. Subsidiary payment itself is not the test. | `internal_controls_iff`, `subsidiary_oversight_iff` |
| 22(1) | Local government departments at or above county level report to their own government. Public institutions and large state-owned enterprises report to the competent or regulatory authority. Prior-year content, procedure and periodicity are externally assessed. | `government_reporting_iff`, `sector_reporting_iff` |
| 22(2) | For local governments at or above county level, check annual hearings of reports, supervision and guidance, and attention to outstanding problems. | `government_breach_iff` |
| 20 | Either seeking payment or filing a complaint can trigger protection for the SME and its staff. Intimidation or reprisals by a covered buyer or its staff suffice. | `retaliation_breach_iff` |
| 35 | Reprisals, intimidation or other specified official misconduct engage inquiry into responsible leaders and directly responsible persons. Criminal liability additionally requires an independently established crime. | `accountability_iff`, `criminal_referral_iff` |

`missing_disclosure_suffices` and `protected_action_suffices` connect Articles 18(2) and 20 to Articles 34 and 35 respectively. Each finding characterizes established and negated outcomes. Evidence insufficient to decide remains undetermined. Ordinary procurement and size at contracting are assumed verified. The model does not calculate deadlines or impose specific sanctions.

The `Clause` mappings at the end of the module (for example, `a18p1Map`) reuse the source of each rule. The segments in order reconstruct each quotation exactly. The theorems in the table check the conditions and consequences separately.
