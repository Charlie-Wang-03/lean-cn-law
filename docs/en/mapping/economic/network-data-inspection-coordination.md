# Network Data Security Regulation Article 52: Supervision Inspection Coordination and Avoiding Duplication

Module `CnLaw.Semantics.Economic.NetworkData.InspectionCoordination`; namespace `CnLaw.Semantics.NetworkData.InspectionCoordination`.

This topic verifies Article 52 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`): competent departments conducting supervision inspections must strengthen coordination and information communication, set reasonable frequencies and methods, and avoid unnecessary inspections and overlapping duplicate inspections.

| Check | Compliance rule | Main theorems |
| --- | --- | --- |
| Coordination/communication, reasonable frequency/methods, and avoidance of unnecessary or duplicate inspections | Not triggered when no inspection occurs; when triggered, all three requirements must be established; any explicit violation is non-compliance; undetermined facts remain undetermined | `art52_exact`, `art52_established_iff`, `art52_negated_iff` |

Inspections and three duties are tracked with `FactStatus`. Coordination, reasonable frequency/methods and duplicate-inspection assessment are external facts.
