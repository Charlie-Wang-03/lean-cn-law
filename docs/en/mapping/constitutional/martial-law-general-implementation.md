## General Provisions and Implementation of the Martial Law (Arts. 1, 2, 4–7, 9–11)

Module `CnLaw.Semantics.Constitutional.MartialLaw.GeneralAndImplementation`, namespace `CnLaw.Semantics.Constitutional.MartialLaw.GeneralAndImplementation`.

This mapping covers the remaining 9 articles of Chapters I and II of the Martial Law of the People's Republic of China (`cn_02_028`, adopted, promulgated, and effective on `1996-03-01`), verified verbatim against `corpus/national/cn_02_028/articles/`. Together with `Lifting` (Arts. 3, 12, 17), `Measures` (Arts. 8, 13–16, 21, 23, 26, 28), and `EnforcementAndSupplementary` (Arts. 18–20, 22, 24–25, 27, 29–32), it completes semantic coverage of all 32 articles.

| Article | Rule and boundary | Theorems |
| --- | --- | --- |
| Art. 1 | Enacted in accordance with the Constitution of the People's Republic of China. | `art1BasisGrounded_iff` |
| Art. 2 | The State may decide to impose martial law during a state of emergency caused by turmoil, riot, or serious disturbance gravely endangering national unity, security, or public safety, where extraordinary measures are necessary to maintain social order and protect life and property. | `martialLawDecisionAllowed_iff`, `martialLawDecisionAllowed_negated_iff` |
| Art. 4 | During martial law and within the martial law area, the State may make special provisions under this Law on the exercise of citizens' constitutional and statutory rights and freedoms to ensure implementation and maintain public order. | `specialRightsRuleAllowed_iff` |
| Art. 5 | People's governments within the martial law area shall take necessary measures under this Law to restore normal social order promptly and safeguard life, property, and basic daily necessities. | `govProtectionDutyDue_iff` |
| Art. 6 | All organizations and individuals within the martial law area must strictly abide by the martial law order and implementing rules and actively assist the people's government in restoring normal social order. | `subjectComplianceAssistDue_iff` |
| Art. 7 | The State takes effective measures to protect the lawful rights and interests of organizations and individuals who comply with the martial law order and implementing rules. | `lawfulRightsProtectionDue_iff` |
| Art. 9 | Nationwide or whole-province martial law is organized and implemented by the State Council; part-of-province martial law is organized by the provincial people's government or, when necessary, directly by the State Council; the organ organizing implementation is termed the martial law implementing organ. | `isMartialImplementingOrgan_cases` |
| Art. 10 | The implementing organ establishes a martial law command body to coordinate actions and deploy measures uniformly; PLA units performing martial law duties are commanded under unified deployment by military organs designated by the Central Military Commission. | `commandBodyAuthorityActive_iff`, `plaMilitaryCommandValid_iff` |
| Art. 11 | A martial law order shall specify territorial scope, starting time, implementing organ, and other matters. | `martialOrderContainsRequired_iff` |

**Article-by-article machine verification (NormVerify) note**: Arts. 1, 4–7, and 9–11 carry full typed projections aligned with clean upstream records. For Art. 2, the upstream national extraction `quote` retains only the final 10-character clause while omitting the preceding 67-character emergency-state premise; this module faithfully models all Art. 2 substantive elements, projects the verbatim final clause, and retains verbatim text mapping for the omitted premise without disguising the upstream partial ceiling.
