# Data Transfer Recipient Duty Boundaries under Article 14 of the Network Data Security Regulation

[Chinese](../../../topics/economic/network-data-transfer-successor.md) · [Lean model](../../../CnLaw/Semantics/Economic/NetworkData/TransferSuccessor.lean) · [Mapping shard](../../mapping/economic/network-data-transfer-successor.md)

Article 14 of the Network Data Security Regulation (State Council Order No. 790, effective 1 January 2025) requires the recipient to continue performing network data security protection obligations when a network data handler transfers network data due to merger, split, dissolution, bankruptcy or similar reasons. This topic checks the duty with three-valued `FactStatus`.

## Model boundaries

- The duty is not triggered absent such a transfer; once triggered, the recipient's continuing performance is compliance and explicit non-performance is non-compliance.
- Transfer reasons, recipient identity, specific security measures and performance are external facts.
