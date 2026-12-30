## Procurement funding, settlement methods and security deposits

[Regulation on Ensuring Payments to Small and Medium-sized Enterprises](https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml) (State Council Order No. 802, edition 2025-03-17, effective 2025-06-01).

Module `CnLaw/Semantics/Economic/SmePayments/PaymentSafeguards.lean`, namespace `CnLaw.Semantics.SmePayments.PaymentSafeguards`.

Staying within budget does not authorize contractor financing. Accepting a guarantee does not cure an unlawful deposit. Articles 8 and 11–13 cover funding, non-cash payment, compulsory audits and deposits. Ordinary procurement and enterprise size at contracting are verified externally.

| Provision | Rule and boundary | Lean checks |
| --- | --- | --- |
| 8(1) | For publicly funded procurement by government bodies or public institutions, no budget or spending above the approved amount triggers the restriction. Amounts are in fen. An unverified budget remains unresolved. | `budget_breach_iff`, `budget_one_fen` |
| 8(2) | For government investment projects, insufficient funding and advance financing by the contractor are separate findings. | `project_funding_iff`, `contractor_advance_iff` |
| 11 | Check unclear or unreasonable terms on non-cash use and separately check coercion or disguised delay. Sound contract terms do not excuse either abuse. | `instrument_terms_iff`, `instrument_abuse_iff` |
| 12 | The restriction on compulsory use of the state audit result covers government bodies, public institutions and large state-owned enterprises, subject to statutory or administrative regulatory exceptions. | `audit_breach_iff` |
| 13(1) | For construction deposits, assess whether the deposit was lawfully established for bidding, performance, quality or migrant wages. Test collection rate and method separately. | `construction_kind_iff`, `construction_terms_iff` |
| 13(2) | A cash-only requirement is prohibited independently of whether an eligible guarantee has been offered. Refusal of a qualifying guarantee also suffices. | `security_breach_iff` |
| 13(3) | After the guarantee term expires, failure to account for a collected deposit and failure to refund it in time are separate. Timeliness follows the applicable law or contract. | `accounting_late_iff`, `refund_late_iff` |

`accounting_without_refund` separates accounting from refund. The budget check covers absence and overspending. Each result remains unresolved when known facts do not suffice. Application by analogy to organizations, military procurement, numerical rates, payment deadlines and liability are outside scope.

The `Clause` mappings at the end of the module (for example, `a8p1Map`) reuse the source of each rule. The segments in order reconstruct each quotation exactly. The theorems in the table check the conditions and consequences separately.
