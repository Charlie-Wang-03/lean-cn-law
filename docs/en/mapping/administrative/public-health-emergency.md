---

## Public Health Emergency Response Law · Discovery, reporting and exclusion after investigation

[Official Chinese text](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e8dee9361eaa4d83a63f0c603dbf2df1.html), adopted on 2025-09-12 and effective from 2025-11-01 under Article 65. National ID `cn_04_081`. The wording and punctuation of Article 30(3)–(4) and Articles 31, 32 and 58 match `lexifina/china-law@8cfb75cf`.

New module `CnLaw.Semantics.Administrative.PublicHealthEmergency.Reporting`. Theorem prefix `CnLaw.Semantics.PublicHealthEmergency.Reporting`.

| Provision | What the model checks | Theorems |
| --- | --- | --- |
| Art. 30(3) | An inspection and testing institution discovers a circumstance covered by reporting standards or an actual or possible emergency. Either triggers the duty. A report must go to the local disease control institution within 7200 exact seconds of the corresponding discovery. 7199 and 7200 pass, 7201 fails. Missing time leaves the result open unless the recipient is known to be wrong. | `testingDuty_iff`, `testingReport_iff`, `missingTime` |
| Art. 30(4) | A unit discovering an actual or possible emergency within the unit must immediately act to contain harm and immediately report to both the local disease control institution and the relevant industry authority. | `unitResponse_iff` |
| 31 | Immediate reporting to any of the three recipients suffices. Only three negative answers rule out compliance. | `general_report_status` |
| Art. 31 with Art. 30(3)–(4) | Discovery of a possible emergency by a testing institution triggers both textual conditions. Immediate reporting through an appropriate channel to any one of three recipients satisfies the general rule. Reporting immediately only to local disease control still leaves the industry report under Art. 30(4) outstanding. | `concurrentTriggers`, `generalReport_iff`, `cdcOnly` |
| Art. 32 | Protection for the report requires a report by a unit or individual and an investigation ruling out an emergency. A pending investigation remains unresolved. Failure to establish protection does not establish liability. | `protection_iff` |
| Art. 58 | Backfilled from [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771). For a unit experiencing or at risk of an emergency, a reporting breach or interference causing serious consequences carries an additional fine of 1,000,000 to 10,000,000 fen inclusive. | `CnLaw.Semantics.FixedFine.EmergencyReport.admissible_iff`, `CnLaw.Semantics.FixedFine.EmergencyReport.edges1` |

The original Article 58 module is `CnLaw.Semantics.Administrative.FixedFines.Administrative`. A single late report establishes neither a breach nor causation or serious consequences by itself. Article 30(2) on online and alternative channels for health institutions and their personnel is outside scope. Immediacy has no numerical proxy. Review is needed on simultaneous performance through one report, evidence of immediacy and the scope of Article 32 protection. Independent Norm comparison and legal classification remain pending.
