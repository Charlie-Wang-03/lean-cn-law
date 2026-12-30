# Liability Trigger Boundaries under Article 61 of the Network Data Security Regulation

[Chinese](../../../topics/economic/network-data-legal-liability-chain.md) · [Lean model](../../../CnLaw/Semantics/Economic/NetworkData/LegalLiabilityChain.lean) · [Mapping shard](../../mapping/economic/network-data-legal-liability-chain.md)

Article 61 of the Network Data Security Regulation (State Council Order No. 790, effective 1 January 2025) provides for civil liability for harm, public security penalties for public security violations, and criminal liability for crimes arising from violation of the Regulation. This topic checks the three liability triggers with three-valued `FactStatus`.

## Model boundaries

- Civil liability: triggered when violation and harm to others are both established; any explicit negation means no trigger; undetermined facts remain undetermined.
- Public security liability: triggered when violation and a public security violation are both established.
- Criminal liability: triggered when violation and a crime are both established.
- Liability elements, damages, public security penalties and criminal sentences are determined under related laws.
