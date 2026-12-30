# 职业学校收到捐赠，如何核查拨款和用款？

[《中华人民共和国职业教育法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202304/t20230428_3083946.html)第55、60条，2022-04-20 修订，依第69条自 2022-05-01 施行。 `cn_04_029`

模块 `CnLaw.Semantics.Administrative.VocationalEducation.Funding`，命名空间 `CnLaw.Semantics.Administrative.VocationalEducation.Funding`

假设一所民办职业学校按已核定标准应获拨款 10000 分，举办者按时实拨 9999 分，又用学费冲抵生均拨款 1 分。学校收到的指定捐赠另被克扣，实际用途待查。此时拨付不足、冲抵和克扣均可分别识别，第60条用途问题仍待核。该数额仅供复现。

| 条款 | 核验口径 | 定理 |
|---|---|---|
| [第55条第1款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L100) | `budget` 核查各级政府是否按事权和支出责任相适应的原则，结合规模、培养成本、办学质量等落实经费，并加强预算绩效管理、提高资金使用效益。 | `budget_met_iff`、`budget_fails_iff` |
| [第55条第2款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L112) | `standards` 省级政府制定生均、公用任一标准即可，两者可并存。 | `standards_met_iff`、`standards_fail_iff` |
| [第55条第2款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L120) | `allocation` 按适用标准比较实拨与应拨（分），还要按时并持续改善条件。应拨未知，或应拨为正而实拨未知，金额待核。应拨为零，即使实拨未知也满足金额下限。已确认逾期或未持续改善条件，任一项都足以判定未满足。 | `allocation_met_iff`、`allocation_fails_iff`、`missing_payment`、`missing_standard` |
| [第55条第2款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L148) | `offset` 另查是否以学费或社会服务收入冲抵生均拨款。实拨少一分即不足，账面冲抵不能补足。 | `offset_banned_iff`、`offset_excluded_iff`、`one_fen_short` |
| [第55条第3款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L169) | `privateFunding` 民办举办者须参照同层次生均标准并多渠道筹资。仅有公用标准且已多渠道筹资时，结论仍取决于是否另有适格参照并已采用。此项待核时，筹资结论也待核。 | `private_met_iff`、`private_fails_iff`、`operating_only` |
| [第55条第4款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L188) | `protection` 任何组织或个人对财政专项或社会捐赠指定的职业教育经费挪用、克扣，任一行为即可触发。 | `protection_breached_iff`、`protection_excluded_iff` |
| [第60条第1款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L202) | `encouragement` 分别核对企业、事业单位、社会组织及公民个人捐资助学，境外组织和个人资助捐赠。鼓励不产生捐资义务。 | `encouragement_in_iff`、`encouragement_out_iff` |
| [第60条第1款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L212) | `useGap` 本条资助或捐赠已提供且未用于职业教育才肯定用途问题。 | `use_gap_iff`、`use_gap_excluded_iff` |
| [第60条第1款](../../../CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean#L228) | 合看第55条第4款。指定捐赠被克扣，用途待查仍可提示。即使排除两类专项、指定经费，已提供的资助也须核用途。两项问题任一查实即可提示，均被排除才排除合并提示。 | `withheld_gift`、`aid_outside_earmarks`、`either_gap_iff`、`both_excluded_iff` |

预算、标准、拨付和民办筹资输出是否满足，冲抵、保护和用途输出是否查出具体问题。单项排除不能证明全面合规。省级选择承接 `vocEd_art55_public_only_standard_leaves_private_reference_empty` 的例子，其他参照来源另核。标准适用、数额、期限、来源资格、渠道划分和事实认定由外部提供。两条未据以推导标准优先次序、处罚或救济。

依赖就绪后在仓库根目录复现。

```sh
python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_029 --articles 55 60
lake env lean CnLaw/Semantics/Administrative/VocationalEducation/Funding.lean
```
