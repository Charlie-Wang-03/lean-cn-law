---

## Customs rank adjustments after a change of post

The [PRC Customs Ranks Regulations and Presidential Order No. 85](https://www.shanghai.gov.cn/nw9771/20200906/0001-9771_681.html) record adoption, promulgation and entry into force on 2003-02-28. National ID `cn_04_041`, module `CnLaw.Semantics.Administrative.CustomsRank.Adjustment`, namespace `CnLaw.Semantics.CustomsRank`.

| Provision | Executable rule and result | Public theorems |
| --- | --- | --- |
| Art. 7(1)–(5) | `level` assigns consecutive values 1 through 13 from 二级关务员 to 海关总监 without duplicates or gaps; the enumerated statutory rank list matches `level` in descending order. | `level_unique`, `levels_exact`, `art7_list_levels`, `art7_list_complete` |
| Art. 8(1)–(10) | `band` returns inclusive lower and upper ranks for the new post; only 署级正职 and 署级副职 have single-rank bands; the enumerated 10-item post table matches the graph of `band`. | `band_ordered`, `single_rank_iff`, `art8_list_iff_band`, `intro_models_agree` |
| Art. 15 | `raiseToFloor` requires promotion to the floor when the post is upgraded and the old rank falls strictly below it. | `raise_iff`, `raise_pending_iff` |
| Art. 19 | `lowerToCeiling` requires reduction to the ceiling upon reassignment to a lower post for inability to perform the current duties if the old rank strictly exceeds that ceiling. Approval authority follows the original rank. | `lower_iff`, `lower_pending_iff` |
| Arts. 15 and 19 | Neither rule triggers inside the band. The same original rank and new post cannot require both adjustments. | `within_band`, `exclusive` |

For a new 科级正职 post, a post upgrade requires moving from 三级关务督办 to 二级关务督办. Neither 二级关务督办 nor 一级关务督办 triggers that duty. For the specified downward reassignment, 一级关务督察 must fall to 二级关务督察, with approval authority determined by 一级关务督察. Neither 二级关务督察 nor 三级关务督察 triggers the reduction. Above the ceiling, an unverified cause leaves the duty pending and a disproved cause rules it out.

The caller verifies customs rank status, original rank and new post. The model neither maps modern civil service grades to statutory posts nor covers police ranks. It decides only the specified duties and leaves other promotion grounds, training, approval and actual implementation open. The remaining 19 articles (general provisions, initial conferral, promotion intervals and cross-tier training, retention, disciplinary demotion, cancellation, and entry into force) are formalized in `CnLaw.Semantics.Administrative.CustomsRank.CustomsRankLifecycle` (documented in `docs/en/mapping/administrative/military-fire-customs-ranks.md`); together the two modules cover all 23/23 articles under the `2003-02-28` authoritative edition.

### Whole-Statute Provision Verification (NormVerify) and Upstream Extraction Ceilings

All 23 articles of `cn_04_041` are registered for automated provision-to-rule verification (`scripts/norm_verify_registrations/cn_04_041.json`), covering all 29 paragraphs and 36 extracted records in `CnLawNational.N.Administrative.S041`, alongside alignment theorems `nv_art12_years_match_track` and `nv_art20_exemption_only_lowest`:

- **Complete verification (19 articles)**: Arts. 2–6, 9, 10, and 12–23 achieve full verbatim text mapping and typed projection verification.
- **Honestly reported as partial due to upstream extraction boundaries (4 articles)**:
  - **Art. 1**: The upstream structured record omits `"根据宪法"` (the constitutional enactment basis) from its action field. The projected mapping is narrowed to the extracted purpose and enactment clauses while `"根据宪法"` is retained as a separate unprojected verbatim text mapping so the omission candidate remains visible rather than falsely reporting full coverage (all four prerequisites remain modeled in `art1PurposeModel`).
  - **Arts. 7, 8, and 11**: The upstream extracted record quotations retain only the introductory stem and truncate the numbered items `(一)–(五)`, `(一)–(十)`, and `(一)–(四)`. Both modules preserve complete verbatim text mappings across all items and provide input-dependent typed projections for all three introductory records; these three articles remain honestly partial until upstream sub-item quotations are re-extracted.
