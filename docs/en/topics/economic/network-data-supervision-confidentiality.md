# Supervision Confidentiality Boundaries under Article 53 of the Network Data Security Regulation

[Chinese](../../../topics/economic/network-data-supervision-confidentiality.md) · [Lean model](../../../CnLaw/Semantics/Economic/NetworkData/SupervisionConfidentiality.lean) · [Mapping shard](../../mapping/economic/network-data-supervision-confidentiality.md)

Article 53 of the Network Data Security Regulation (State Council Order No. 790, effective 1 January 2025) requires competent departments and their staff to keep confidential personal privacy, personal information, trade secrets and confidential business information learned in performing duties, and not to disclose or illegally provide such data to others. This topic checks the duty with three-valued `FactStatus`.

## Model boundaries

- The literal duty is not triggered absent such knowledge in duties; after learning the data, confidentiality and non-disclosure/illegal provision must both be satisfied.
- Any explicit violation is non-compliance; undetermined facts remain undetermined.
- Data categories, adequacy of confidentiality measures and illegality are external facts.
