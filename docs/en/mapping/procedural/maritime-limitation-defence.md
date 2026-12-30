# Maritime liability limitation: defence and execution outside the fund

Module `CnLaw.Semantics.Procedural.Maritime.LimitationDefence`; namespace `CnLaw.Semantics.Maritime.LimitationDefence`.

This model covers Articles 13–16 of the Supreme People's Court's Provisions on Several Issues concerning the Trial of Disputes relating to Limitation of Liability for Maritime Claims, using the 2020 revision effective 1 January 2021. Subsequent validity and temporal application require independent review. See the [2010 original](https://www.court.gov.cn/fabu/xiangqing/1546.html) and the [revised text hosted by the Shanghai Maritime Safety Administration](https://www.sh.msa.gov.cn/flfg/107813.jhtml). The identifier `spc-maritime-limitation-2020` is pending registration and is not a national-law coverage identifier.

| Article | Local result | Boundary |
| --- | --- | --- |
| 13 | No application for a fund does not prevent raising the defence in litigation against a covered claim | This does not decide success; no application differs from no established fund. |
| 14 | If the defence was not raised, the maritime court should not apply limitation on its own initiative | An unknown fact is not a negative fact. |
| 15 | A defence not raised before the first-instance judgment and raised on appeal or retrial is not supported | Absence of this rule's conditions does not establish success. |
| 16 | On the stated conditions, execution against property outside the fund should be supported, except where registration was sought using the same instrument and granted by the maritime court | The exception does not mandate rejection; application and grant are distinct facts. |

The combined model returns the local results in parallel, without inventing an order. Inputs refer to the same liable person, claim and relevant instrument; conflicting evidence is resolved externally or marked undetermined. A negated output only means the modeled local condition is absent. The reference to Article 207 of the former Maritime Code is not automatically replaced by the new provision; applicable law, timing, factual findings and judicial discretion require separate assessment.

`raisedBeforeFirstJudgment` records whether the same defence against the same claim had ever been raised before the first-instance judgment; it is not the time of the current raising. `raisedAtLaterStage` records a raising during the relevant appeal or retrial. `defenceRaised` records whether it had ever been raised by the evaluation time: the relevant adjudication for Article 14, and the relevant execution application for Article 16. When evaluating both, use the appropriate snapshot for each. For a shared snapshot after the later raising, an established earlier or later raising implies `defenceRaised` is established; inconsistent or unresolved evidence must be resolved externally or marked undetermined. These are input consistency requirements, not additional legal conditions. A previous raising followed by a renewed raising does not trigger Article 15.
