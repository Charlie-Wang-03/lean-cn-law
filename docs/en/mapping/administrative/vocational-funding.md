# How to check school funding and the use of donations

[Vocational Education Law of the People's Republic of China](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202304/t20230428_3083946.html), Articles 55 and 60, revised 2022-04-20 and effective 2022-05-01 under Article 69. `cn_04_029`

Module `CnLaw.Semantics.Administrative.VocationalEducation.Funding`, namespace `CnLaw.Semantics.Administrative.VocationalEducation.Funding`

Suppose a private vocational school is due 10,000 fen under the applicable standard. Its sponsor pays 9,999 fen on time and offsets one fen of tuition against the per-student appropriation. Part of a designated gift is withheld and its actual use remains unknown. The shortfall, offset and withholding can each be identified while the Article 60 use question remains open. The amounts are illustrative.

| Provision | Test | Theorems |
|---|---|---|
| [Art. 55(1)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L100) | `budget` checks whether governments at all levels allocate funds in line with powers and spending responsibilities, taking account of scale, training costs and quality, alongside budget performance management and efficiency. | `budget_met_iff`, `budget_fails_iff` |
| [Art. 55(2)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L112) | `standards` accepts either provincial standard, per student or operating expenses, including both. | `standards_met_iff`, `standards_fail_iff` |
| [Art. 55(2)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L120) | `allocation` checks actual payment against the applicable amount in fen, timeliness and continuing improvements. The amount remains open if the amount due is unknown or if a positive amount is due and payment is unknown. A zero threshold is met even if payment is unknown. A confirmed delay or failure to keep improving conditions defeats compliance. | `allocation_met_iff`, `allocation_fails_iff`, `missing_payment`, `missing_standard` |
| [Art. 55(2)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L148) | `offset` checks whether tuition fees or income from social services have been used to offset per-student appropriations. A book offset cannot cure a one-fen shortfall. | `offset_banned_iff`, `offset_excluded_iff`, `one_fen_short` |
| [Art. 55(3)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L169) | `privateFunding` checks actual use of a same-level per-student reference and multiple funding channels. With only an operating standard and several channels, the result turns on evidence of another qualifying reference actually used. If this is unresolved, so is the result. | `private_met_iff`, `private_fails_iff`, `operating_only` |
| [Art. 55(4)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L188) | `protection` flags diversion or withholding by any organization or person of earmarked fiscal funds or designated donations for vocational education. | `protection_breached_iff`, `protection_excluded_iff` |
| [Art. 60(1)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L202) | `encouragement` covers educational donations by enterprises, public institutions, social organizations and individual citizens, and aid or donations from overseas organizations and individuals. Giving remains voluntary. | `encouragement_in_iff`, `encouragement_out_iff` |
| [Art. 60(1)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L212) | `useGap` flags a problem only when aid or a donation under this provision has been provided and it is established that the funds were not used for vocational education. If the funds were provided but their use is unknown, the result remains unresolved. | `use_gap_iff`, `use_gap_excluded_iff` |
| [Art. 60(1)](../../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L228) | Read with Art. 55(4). Withholding a designated gift can be established while its use remains unresolved. Aid outside both protected categories still requires a use check. Either confirmed problem triggers an alert. Both must be ruled out to exclude it. | `withheld_gift`, `aid_outside_earmarks`, `either_gap_iff`, `both_excluded_iff` |

The first three checks and private fundraising report satisfaction. Offset, protection and use checks report specific problems. An excluded problem gives no general clearance. The provincial choice follows the example in `vocEd_art55_public_only_standard_leaves_private_reference_empty`. Verify any other reference independently. Applicable rates, dates, qualifying sources, channel classification and factual findings are external. No priority between standards, sanctions or remedies is inferred.

Reproduce from the repository root after building dependencies.

```sh
python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_029 --articles 55 60
lake env lean CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean
```
