# Network Data Security Regulation Articles 41–42: App Distribution Verification and Automated Push Opt-out

Module `CnLaw.Semantics.Economic.NetworkData.PlatformObligations`; namespace `CnLaw.Semantics.NetworkData.PlatformObligations`.

This topic verifies Articles 41–42 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`). The Lean model is `CnLaw.Semantics.NetworkData.PlatformObligations`.

| Article | Compliance rule | Main theorems |
| --- | --- | --- |
| 41 | An app-distribution network platform must establish app verification rules and conduct network-data-security verification; upon finding non-compliance with laws, administrative regulations or mandatory national standards, it must take measures such as warning, refusing distribution, suspending distribution or terminating distribution. | `art41_exact`, `art41_established_iff`, `art41_negated_iff` |
| 42 | A network platform making automated-decision information pushes to individuals must provide an easy-to-understand, accessible and operable opt-out option for personalized recommendations, refusal of pushes, and deletion of personal-feature user tags. | `art42_exact`, `art42_established_iff`, `art42_negated_iff`, `art42_nonpersonalized_trigger`, `art42_independent_of_personalization` |

Article 41 always requires app distribution platforms to establish verification rules and conduct network data security checks. A finding of non-compliance triggers the additional duty to act. If both basic duties are satisfied and no breach was found, lack of a response does not count against the platform.

Article 42 applies when a network platform service provider uses automated decision-making to push information to individuals. The content can be identical for all recipients. The platform must provide an understandable, accessible and easy-to-use option to turn off personalized recommendations, a way to refuse pushes and a way to delete user tags based on personal characteristics.

For each conditional duty, a confirmed trigger requires all listed safeguards. One missing safeguard then defeats compliance. If the trigger is ruled out, the conditional check passes without asserting that any safeguard exists. If the trigger remains unknown, the check passes only if all safeguards are confirmed and otherwise remains undetermined. With all three controls missing and non-personalized content, a confirmed, excluded or unknown Article 42 trigger therefore yields `.negated`, `.established` or `.undetermined`, respectively.

Findings, the adequacy of measures, the mode of delivery and usability are external facts. Penalties and civil liability are outside this model.
