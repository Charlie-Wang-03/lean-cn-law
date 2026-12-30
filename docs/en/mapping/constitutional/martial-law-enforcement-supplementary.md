## Guarded Sites, Duty Powers, and Supplementary Provisions of the Martial Law (Arts. 18–20, 22, 24–25, 27, 29–32)

Module `CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary`, namespace `CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary`.

This mapping covers the remaining 11 articles of Chapters III, IV, and V of the Martial Law of the People's Republic of China (`cn_02_028`, adopted, promulgated, and effective on `1996-03-01`), verified verbatim against `corpus/national/cn_02_028/articles/`.

| Article | Rule and boundary | Theorems |
| --- | --- | --- |
| Art. 18 | During martial law, measures shall be taken to strengthen guard over seven listed categories of key units and sites within the martial law area, plus other units or sites determined to require strengthened guard. | `strengthenGuardDue_iff` |
| Art. 19 | To guarantee basic daily necessities in the martial law area, the implementing organ may take special management measures over production, transport, supply, and pricing. | `necessitySpecialControlAllowed_iff` |
| Art. 20 | Implementing measures and rules requiring public compliance shall be promulgated; those no longer needed during implementation shall be promptly announced as discontinued. | `measurePublishDue_iff`, `cessationPublishDue_iff` |
| Art. 22 | Under implementing organ rules, duty personnel may inspect papers, vehicles, and items of persons on public roads or in other public places within the martial law area. | `publicAreaCheckAllowed_iff` |
| Art. 24 | Under implementing organ rules, duty personnel may immediately detain persons falling under any of four statutory grounds. | `immediateDetentionAllowed_iff`, `immediateDetentionAllowed_negated_iff` |
| Art. 25 | Under implementing organ rules, duty personnel may search the person of detainees, the residence of criminal suspects, and premises suspected of concealing offenders, suspects, weapons, ammunition, or other dangerous items. | `martialSearchAllowed_iff` |
| Art. 27 | Detainees must be promptly registered and questioned and immediately released if continued detention is unnecessary; while martial law detention and arrest procedures and time limits are exempt from relevant Criminal Procedure Law restrictions, arrest strictly requires approval or decision by the People's Procuratorate. | `detaineeRegisterAndQuestionDue_iff`, `detaineeImmediateReleaseDue_iff`, `martialCustodyProcedurePermitted_iff`, `art27_arrest_requires_procuratorate` |
| Art. 29 | Duty personnel must comply with five conjunctive obligations: obey laws and rules, obey orders, perform duties, respect local ethnic customs, and refrain from infringing citizens' lawful rights and interests. | `dutyDisciplineSatisfied_iff` |
| Art. 30 | Lawful execution of martial law duties is protected by law; violating this Law and abusing power to infringe citizens' lawful rights triggers legal liability. | `lawfulDutyProtected_iff`, `dutyAbuseLiabilityTriggered_iff` |
| Art. 31 | Where no martial law decision has been made and a sudden severe riot erupts locally in an individual county or city, the provincial people's government, upon State Council approval, may organize police controls, checks, dispersal, removal, search, and detention; if police forces are insufficient, it may request the State Council to propose to the Central Military Commission to dispatch the PLA to assist. | `localRiotPoliceControlAllowed_iff`, `localRiotPlaAssistAllowed_iff` |
| Art. 32 | Effective from the date of promulgation (inclusive), modeled fail-closed over exact Gregorian calendar dates (`TimePeriod.Ymd`). | `art32_commencement_boundary`, `art32_enacted_1996_03_01_boundaries` |

**Article-by-article machine verification (NormVerify) note**: Arts. 18–20, 22, 24–25, 27, 29–30, and 32 carry full typed projections. For Art. 31, the upstream national extraction record hits the legacy 220-character truncation limit mid-phrase (omitting the final 45 characters and the insufficient-police-force condition); this module retains full K3 modeling and verbatim text mapping without forging a projection on the truncated record.
