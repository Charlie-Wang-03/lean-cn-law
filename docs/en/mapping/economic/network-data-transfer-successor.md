# Network Data Security Regulation Article 14: Recipient's Continuing Duty on Data Transfer in Reorganization or Exit

Module `CnLaw.Semantics.Economic.NetworkData.TransferSuccessor`; namespace `CnLaw.Semantics.NetworkData.TransferSuccessor`.

This topic verifies Article 14 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`): when network data must be transferred due to merger, split, dissolution, bankruptcy or similar reasons, the recipient must continue to perform network data security protection obligations.

| Check | Compliance rule | Main theorems |
| --- | --- | --- |
| Recipient continues security protection when data is transferred for merger, split, dissolution, bankruptcy or similar reasons | Not applicable if transfer is not triggered; when triggered, continuing performance is compliance and explicit non-performance is non-compliance; undetermined facts remain undetermined | `art14_exact`, `art14_established_iff`, `art14_negated_iff` |

The trigger and performance are tracked with `FactStatus`. Transfer reasons, recipient identity and specific security measures are external facts.
