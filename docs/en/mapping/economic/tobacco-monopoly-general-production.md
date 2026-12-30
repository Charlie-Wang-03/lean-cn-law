---

## Tobacco Monopoly Law | General Provisions, Transfer, Packaging, Advertising and Auxiliary Monopoly Goods

[PRC Tobacco Monopoly Law](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_e3403edbcb0d4b469b4d430191d10030.html) (`cn_05_010`, third amendment promulgated and effective 2015-04-24). [Semantic module](../../../../CnLaw/Semantics/Economic/TobaccoMonopoly/GeneralAndProduction.lean) `CnLaw.Semantics.Economic.TobaccoMonopoly.GeneralAndProduction`, namespace `CnLaw.Semantics.Economic.TobaccoMonopoly.GeneralAndProduction`.

| Provision | Executable Model and Verified Conclusion | Public Theorems |
| --- | --- | --- |
| Art. 1 | Five conjunctive statutory purposes (monopoly management, planned production and operation, quality improvement, consumer protection, state fiscal revenue). | `art1_purpose_iff` |
| Art. 3 | Conjunctive monopoly management across production, sales, and import/export together with the tobacco monopoly licensing system. | `art3_monopoly_regime_iff` |
| Art. 4 | Provincial tobacco authority administers its jurisdiction under dual leadership with central tobacco authority guidance prevailing. | `art4_dual_leadership_central_primary` |
| Art. 5 | Para. 1 covers R&D, quality, and tar/harmful-substance reduction; para. 2 separates public-place bans/restrictions, youth dissuasion, and primary/secondary student smoking prohibition without conflating dissuasion with prohibition. | `art5_research_iff`, `art5_smoking_control_distinction` |
| Art. 6 | Autonomous-area monopoly management must comply with both statutes and care for local interests, leaf planting, and tobacco product production. | `art6_autonomous_area_iff` |
| Art. 8 | Locally adapted breeding/promotion of superior varieties and organized supply by local tobacco companies. | `art8_seed_supply_iff` |
| Art. 11 | Inter-provincial transfer plans are issued by the State Council planning department and intra-provincial plans by provincial planning departments; unauthorized alterations are barred and contracts are mandatory. | `art11_transfer_control_iff` |
| Art. 13 | Capital construction or technological renovation by tobacco product manufacturers requires central tobacco authority approval when aimed at expanding production capacity. | `art13_capacity_expansion_iff` |
| Art. 17 | Cigarette and cigar packaging must carry both the tar-content grade and the health warning `"吸烟有害健康"`. | `art17_packaging_label_iff` |
| Art. 18 | Broadcasting or publishing tobacco product advertisements on radio, television, or newspapers/periodicals is prohibited (broader bans under later Advertising Law require separate check). | `art18_ad_ban_iff` |
| Art. 19 | Para. 1 mandatory trademark registration covers cigarettes, cigars, and packaged cut tobacco; para. 2 bars counterfeiting registered trademarks across all tobacco products. | `art19_trademark_rule_iff` |
| Art. 20 | Tobacco product trademark labels must be printed by enterprises designated by provincial AIC; non-designated printing is barred. | `art20_label_printing_iff` |
| Art. 24 | Enterprises producing cigarette paper, filter rods, filter tow, or specialized tobacco machinery (defined strictly as complete machines) require central tobacco authority approval and a production licence. | `art24_auxiliary_license_iff` |
| Art. 25 | Auxiliary-good producers must organize production under both central tobacco plans and order contracts with tobacco product manufacturers. | `art25_production_order_iff` |
| Art. 26 | Auxiliary-good producers may sell solely to tobacco companies or licensed tobacco product manufacturers. | `art26_sales_restriction_iff` |
| Art. 27 | Central tobacco authority manages tobacco import/export trade and foreign economic/technical cooperation per State Council rules. | `art27_foreign_trade_iff` |

### Provision-to-Rule Verification (NormVerify) Status

All 16 articles in this module are registered in `scripts/norm_verify_registrations/cn_05_010.json` (projecting 29 faithful records out of 30 corresponding records in `CnLawNational.N.Economic.S010`, while preserving 100% verbatim text mappings across all 16 articles):

- **Complete verification** (13 articles): Arts. 1, 3, 4, 6, 8, 11, 13, 17–20, 24, and 27 pass full verbatim text mapping and typed projection verification.
- **Honestly reported as partial** (3 articles due to upstream extraction ceilings):
  - Art. 5(2): upstream extraction misclassifies `"劝阻青少年吸烟"` (dissuading youths from smoking) as a `.prohibition` directed at `"青少年"`, conflicting with the statutory distinction between dissuading youths and prohibiting primary/secondary students; the clause is kept as an unprojected verbatim text mapping without forging a misleading projection.
  - Arts. 25 and 26: upstream record quotes truncate the leading subject phrase `"生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业"`; both preserve unprojected subject text mappings and bind typed projections strictly to the extracted excerpts.
