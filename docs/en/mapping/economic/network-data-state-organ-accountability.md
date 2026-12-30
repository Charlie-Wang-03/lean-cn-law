# Network Data Security Regulation Article 60: Accountability of State Organs for Non-Performance

Module `CnLaw.Semantics.Economic.NetworkData.StateOrganAccountability`; namespace `CnLaw.Semantics.NetworkData.StateOrganAccountability`.

This topic verifies Article 60 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`): where a state organ fails to perform network data security protection obligations under the Regulation, its superior organ or competent department orders correction and imposes sanctions on responsible persons according to law.

| Check | Accountability rule | Main theorems |
| --- | --- | --- |
| Superior/competent department orders correction and sanctions responsible persons when a state organ fails its duties | Not triggered absent non-performance; when triggered, both correction order and sanctions must be established; any explicit failure is non-compliance; undetermined facts remain undetermined | `art60_exact`, `art60_established_iff`, `art60_negated_iff` |

Non-performance and both accountability measures are tracked with `FactStatus`. Sanction types, procedure and identification of responsible persons are handled under related rules.
