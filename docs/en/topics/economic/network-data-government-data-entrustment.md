# Entrusted E-Government Systems and Government Data Processing Boundaries under Article 15 of the Network Data Security Regulation

[Chinese](../../../topics/economic/network-data-government-data-entrustment.md) · [Lean model](../../../../CnLaw/Semantics/Economic/NetworkData/GovernmentDataEntrustment.lean) · [Mapping shard](../../mapping/economic/network-data-government-data-entrustment.md)

Article 15 of the Network Data Security Regulation (State Council Order No. 790, effective 1 January 2025) requires a state organ that entrusts others with building, operating or maintaining e-government systems, or storing or processing government data, to go through a strict approval procedure under relevant state provisions, specify, among other matters, the trustee's authority to process network data and its protection responsibilities, and supervise the trustee's performance of network data security protection obligations. This topic checks the duty with three-valued `FactStatus`.

## Model boundaries

Article 15 applies when the principal is a state organ and either type of entrustment is established. The model evaluates the duty as follows.

- **Established.** The principal is confirmed to be an entity other than a state organ, both types of entrustment are ruled out, or all three requirements are met. In the first two cases the duty does not apply. In the third, the result holds even if the principal’s status is unknown.
- **Non-compliant.** Article 15 is confirmed to apply and at least one requirement is confirmed unmet, even if another is still under review.
- **Undetermined.** Neither condition above holds. For example, one requirement is unmet but applicability is still uncertain.

The specific approval procedures and protection responsibilities under relevant state provisions are external.
