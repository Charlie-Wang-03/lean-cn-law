---

## Basic Healthcare and Health Promotion Law · Institutional prohibitions and fines

[Official Chinese text](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_284ca04787a946ecbb4161718dfd04f2.html) (adopted 2019-12-28, effective 2020-06-01). The SAMR text matches the wording and punctuation of `lexifina/china-law@8cfb75cf` for Arts. 39(4), 40(3), 99(2) and 100. Module `CnLaw.Semantics.Administrative.BasicHealthcare.InstitutionFines`, theorem prefix `CnLaw.Semantics.BasicHealthcare`.

| Provision | Scenario | Theorems |
| --- | --- | --- |
| Art. 39(4) | Leasing or contracting out a clinical department suffices for any healthcare institution. The distribution rule requires a nonprofit institution, an investor or sponsor as recipient of the same payment, and a direct or disguised distribution of proceeds. | `department_iff`, `distribution_iff` |
| Art. 40(3) | When a government-founded institution jointly invests with another organization to establish a healthcare institution, test the new entity’s independent legal personality. Separately test cooperation with private capital to establish a for-profit healthcare institution. | `cooperation_iff`, `cooperation_ban_status` |
| Art. 100(i)–(iii) | One established ground suffices. All three must be negated to exclude this route. Changing only the second Art. 40(3) fact leaves the trigger unchanged. With an independent new entity and no department transaction or distribution, for-profit cooperation can breach the prohibition without meeting any of the three grounds. | `trigger_iff`, `excluded_iff`, `cooperation_invariant` |
| Art. 100 fine | No amount is returned unless applicability is established and unlawful gains are known. The inclusive range is two to ten times the greater of actual gains and CNY 10000. The lower bound is positive and both bounds are nondecreasing. | `withheld_iff`, `floor_band`, `proportional_band`, `ordered_bands` |

**Regression cases in fen.** Gains of 0, 1, 999999 or 1000000 give [2000000, 10000000]. Gains of 1000001 give [2000002, 10000010]. The floor applies only to the fine base. Each evaluation concerns one institution and one matter. Correction orders, confiscation, staff discipline, multiple violations and general relief are outside scope.

**Backfill.** [PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) supplied `CnLaw.Findings.NationalAudit.Administrative.healthLaw_art99_forger_without_license_cannot_revoke`, registered once under Art. 99(2). In that model serious forgery triggers revocation, but a forger without a licence has no licence to revoke. National audit item 81 (`1d59a067e0c5`) remains open for review.

**Questions for legal review.** [Art. 45 of the 2022 revision of the Regulations on Medical Institutions](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202308/t20230810_3219669.html) refers sales, transfers and lending of licences to this Law. It does not directly resolve forgery by a person without a licence. How is revocation handled there, and what other liability provisions apply when only the second Art. 40(3) prohibition is breached? The model establishes neither immunity nor a legislative defect.
