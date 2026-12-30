---

## Treaty procedure · Signing and handling instruments of ratification and approval

[PRC Law on the Procedure for the Conclusion of Treaties](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276665.shtml) (adopted, promulgated and effective 28 December 1990, `cn_02_020`).
Module `CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`, namespace `CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`.

Given the applicable paragraph, check a proposed signature and an external procedure separately. The caller verifies the signer's identity, bilateral or multilateral character, instrument and recipient.
`handling` requires completed ratification or approval, action by the Ministry of Foreign Affairs and a listed method.
`signature` checks signing and countersigning. Neither result alone establishes entry into force.

| Provision | Instrument and procedure | Public theorems |
|---|---|---|
| Art. 7(4) | After ratification of treaties and important agreements, exchange instruments with the other party for bilateral instruments or deposit with the depositary State or international organization for multilateral ones. The President signs and the Foreign Minister countersigns. | `ratification_handling_iff`, `ratification_signature_iff`, `countersignature_boundary` |
| Art. 8(2) | After approval of agreements and other instruments of a treaty nature, exchange instruments or mutually notify approval by diplomatic notes in bilateral cases. Deposit with the relevant depositary State or international organization in multilateral cases. Either the Premier or the Foreign Minister may sign. | `approval_handling_iff`, `approval_signature_iff` |
| Both | Unknown completion or ministry involvement remains pending if other conditions hold. The Foreign Minister can sign an instrument of approval alone but cannot replace the President for ratification. One outgoing note does not establish mutual notification. | `pending_iff` |

Two anonymous `example` blocks check diplomatic notes and signer roles only against these lists. Separate checks are needed for Article 10 notification and entry into force, and for domestic notices, declarations and deadlines under Articles 28–29 of the [Measures for the Administration of the Conclusion of Treaties](https://xzfg.moj.gov.cn/law/download?LawID=1477&type=pdf) (State Council Order 756, effective 1 January 2023).
The Lean quotation for Article 8(2) matches the pinned national corpus (`corpus/national/cn_02_020/articles/第008条.md`) and extracted Norm record `i_16` in `CnLawNational.N.Constitutional.S020`, reading “交存核准书”. The Ministry of Foreign Affairs webpage reads “交存该核准书”, adding the character “该” without changing the deposit rule.

---

## Treaty procedure · Conclusion decisions, ratification, approval, filing/registration and acceptance

Module `CnLaw.Semantics.Constitutional.TreatyProcedure.ConclusionApprovalAndFiling`, namespace `CnLaw.Semantics.Constitutional.TreatyProcedure.ConclusionApprovalAndFiling`.

Building on `Instruments` (Arts. 7(4) and 8(2)) and `TreatyProcedureFull` (Arts. 1–4, 6, 10–11, 13–21), this module completes three-valued (`FactStatus`) executable modeling, universal boundary theorems, and clause-level NormVerify projections for Articles 5, 7(1)–(3), 8(1), 9, and 12, achieving full 21/21 article coverage across the statute.

| Provision | Rule scope and key boundaries | Public theorems |
|---|---|---|
| Art. 5(1) | Allocates negotiation/signing decision authority and Chinese draft review across PRC, PRC Government, and PRC Government Department concluding names, preserving the specific-business-agreement draft delegation under item (2) and the major-issue/cross-department State Council escalation under item (3); explicitly records the literal scope gap omitting "other instruments of a treaty or agreement nature". | `art5_omits_other_treaty_nature_literal`, `art5_para1_full_characterization`, `art5_para1_item2_specific_business_draft_iff` |
| Art. 5(2) | Triggers a resubmission duty to the State Council when a State Council-reviewed Chinese draft requires important modification during negotiation; separates duty trigger from compliance so undetermined compliance never collapses the trigger. | `art5_para2_full_characterization` |
| Art. 7(1)–(3) | Reserves ratification decisions for treaties and important agreements to the NPC Standing Committee; models all six Art. 7(2) categories while preserving item (6) ("other treaties and agreements requiring ratification") as an open catch-all; separates the post-signature review/NPCSC decision stage from presidential ratification in Art. 7(3). | `art7_within_scope_iff`, `art7_para1_authority_iff`, `art7_para3_full_characterization` |
| Art. 8(1) | Applies strictly to agreements and other treaty-nature instruments outside Art. 7(2) scope where the State Council prescribes approval or the contracting parties agree approval is required, requiring post-signature submission through or jointly with the MFA to the State Council; excludes Art. 7(2) instruments and keeps unknown Art. 7(2) scope undetermined. | `art8_para1_full_characterization`, `art8_para1_art7_scope_exclusion_and_pending` |
| Art. 9 | After signature of agreements requiring neither NPCSC ratification nor State Council approval, routes department-name agreements to the MFA for registration (exception) and other agreements to the State Council for filing; explicitly records the literal text scope limited to "agreements" (for practice covering other treaty-nature instruments, see Articles 2 and 30 of the 2023 Measures). | `art9_full_characterization`, `art9_omits_other_treaty_nature_literal` |
| Art. 12 | Art. 12(1) assigns acceptance decisions for multilateral treaties and agreements solely to the State Council; Art. 12(2) requires a multilateral instrument with an acceptance clause that is either signed by a Chinese representative or requires no signature, MFA or joint review/proposal, State Council decision, Foreign Minister signature on the instrument of acceptance, and MFA handling; proves the literal asymmetry against Art. 11's NPCSC track for important multilateral treaties. | `art12_para1_authority_iff`, `art12_para2_full_characterization`, `art12_acceptance_asymmetry_vs_art11` |

### Whole-law article-level NormVerify verification summary

All 21 articles (35 paragraphs, 39 extracted norm records) are wired for the 1990-12-28 edition via `scripts/norm_verify_registrations/cn_02_020.json` and generated verification leaf `CnLaw/Generated/Constitutional/S020/NormVerify.lean`:

- **Full verbatim text mapping and record projection**: 100% of material characters across all 21 articles are mapped, and all 39/39 structured norm records in `CnLawNational.N.Constitutional.S020` pass independent typed `@[norm_projection]` checks.
- **Complete status vs. upstream extraction ceiling**: 16 articles (Arts. 1–3, 8–10, 12–21) reach `complete` status; 5 articles (Arts. 4, 5, 6, 7, 11) remain conservatively `partial` solely because upstream `CnLawNational.N.Constitutional.S020` truncated printed numbered sub-items `(一)(二)...` from its record quotes, while every sub-item is already mapped verbatim at its exact item path in the Semantics modules.

### Earlier findings registered here

All entries below come from `CnLaw.Findings.NationalAudit.Constitutional` in the initial national audit batch (PR #1716).
Each theorem has one primary article in the registry. The table gives the wider references. Both `patched` results concern hypothetical amendments. The three leads remain under expert legal review.

| Lead and related articles | Original theorems |
|---|---|
| `bd55854f9038` Arts. 2, 5, 6, 8, negotiation, signature and representation for other instruments | `treaty_art5_art6_omits_other_treaty_nature_requiring_art8` |
| `26817f14d20f` Arts. 2, 8, 9, filing or registration of other instruments | `treaty_art9_omits_other_treaty_nature_instrument`, `treaty_art9_patched_covers_other_treaty_nature` |
| `46e71bf5dfa6` Arts. 3, 7, 11, 12, 19, decision makers for accession and acceptance | `treaty_art12_bypasses_npcsc_for_important_multilateral`, `treaty_art12_patched_matches_art11` |
