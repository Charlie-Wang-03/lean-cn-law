# Platform Obligation Boundaries under Articles 41–42 of the Network Data Security Regulation

[Chinese](../../../topics/economic/network-data-platform-obligations.md) · [Lean model](../../../../CnLaw/Semantics/Economic/NetworkData/PlatformObligations.lean) · [Mapping shard](../../mapping/economic/network-data-platform-obligations.md)

Article 41 always requires app distribution platforms to establish verification rules and conduct network data security checks. A finding of non-compliance triggers the additional duty to act. If both basic duties are satisfied and no breach was found, lack of a response does not count against the platform.

Article 42 applies when a network platform service provider uses automated decision-making to push information to individuals. The content can be identical for all recipients. The platform must provide an understandable, accessible and easy-to-use option to turn off personalized recommendations, a way to refuse pushes and a way to delete user tags based on personal characteristics.

For each conditional duty, a confirmed trigger requires all listed safeguards. One missing safeguard then defeats compliance. If the trigger is ruled out, the conditional check passes without asserting that any safeguard exists. If the trigger remains unknown, the check passes only if all safeguards are confirmed and otherwise remains undetermined. With all three controls missing and non-personalized content, a confirmed, excluded or unknown Article 42 trigger therefore yields `.negated`, `.established` or `.undetermined`, respectively.

Findings, the adequacy of measures, the mode of delivery and usability are external facts. Penalties and civil liability are outside this model.
