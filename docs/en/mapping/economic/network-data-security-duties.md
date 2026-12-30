# Network Data Security Regulation Articles 18–20: Automated Access, Generative AI and Complaint Channels

Module `CnLaw.Semantics.Economic.NetworkData.SecurityDuties`; namespace `CnLaw.Semantics.NetworkData.SecurityDuties`.

This topic verifies Articles 18–20 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`). The Lean model is `CnLaw.Semantics.NetworkData.SecurityDuties`.

| Article | Compliance rule | Main theorems |
| --- | --- | --- |
| 18 | A network data handler using automated tools to access or collect network data must assess the impact on network services, must not illegally intrude into others' networks, and must not interfere with normal network service operation. | `art18_exact`, `art18_established_iff`, `art18_negated_iff` |
| 19 | A network data handler providing generative AI services must strengthen security management of training data and training-data processing, and take effective measures to prevent and handle network data security risks. | `art19_exact`, `art19_established_iff`, `art19_negated_iff` |
| 20 | A network data handler providing products or services to the public must accept social supervision, establish a convenient complaint and report channel, publish the complaint and report methods, and promptly accept and handle complaints and reports. | `art20_exact`, `art20_established_iff`, `art20_negated_iff` |

Each obligation is a `FactStatus`: compliance is established only when every requirement is established, negated when any requirement is negated, and remains undetermined when no requirement is negated but at least one is undetermined. Impact, intrusion, interference, effectiveness, convenience and timeliness are external facts. Administrative penalties and civil liability are outside this topic.
