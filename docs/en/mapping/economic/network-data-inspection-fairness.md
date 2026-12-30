# Network Data Security Regulation Article 51: Fair Supervision Inspection and No Fees

Module `CnLaw.Semantics.Economic.NetworkData.InspectionFairness`; namespace `CnLaw.Semantics.NetworkData.InspectionFairness`.

This topic verifies Article 51 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`): competent departments conducting network data security supervision inspections must be objective and fair and must not charge inspection fees to inspected entities.

| Check | Compliance rule | Main theorems |
| --- | --- | --- |
| Supervision inspection must be objective and fair and must not charge fees | Not triggered when no inspection occurs; when triggered, objective fairness and no fee both required; any explicit violation is non-compliance; undetermined facts remain undetermined | `art51_exact`, `art51_established_iff`, `art51_negated_iff` |

Inspection and duties are tracked with `FactStatus`. Procedure, fairness assessment and fee nature are external facts.
