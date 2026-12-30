---

## National Anthem Law · Mandatory occasions, manner of performance, official version supply and whole-law verification

[National Anthem Law of the PRC and Presidential Order No. 75](https://www.hmo.gov.cn/2026/08/21/ARTID1HoXzfgwQOKqL1VtN7c260821.shtml). Adopted and promulgated on 2017-09-01 at the 29th Session of the Standing Committee of the 12th National People's Congress (authoritative text edition `2017-09-01`), effective 2017-10-01. National ID `cn_02_042`.

### 1. Mandatory occasions, performance per Annex, version choice, external supply and dual-portal publication (Articles 4, 6, 10)

Module `CnLaw.Semantics.Constitutional.NationalAnthem.Performance`, namespace `CnLaw.Semantics.NationalAnthem`.

| Provision | Test and limits | Public theorems |
| --- | --- | --- |
| Art. 4, items 1–9 | Both people's congress and CPPCC sessions require an opening or closing under item 1; item 5 requires a qualifying ceremony held or organized by a state organ. Grounds may overlap: any established ground triggers the mandatory duty, whereas excluding the duty requires ruling out all nine grounds including residual item 9. Omission holds when the duty is established and performance is negated, and is ruled out when either the duty is negated or actual performance is established. | `required_iff`, `art4_required_negated_iff`, `omission_iff`, `art4_omission_negated_iff` |
| Art. 6 and Annex | For any actual performance, a deviation from the lyrics or score in the statutory Annex (*National Anthem of the PRC (Staff Notation and Numbered Musical Notation)*) or a manner detrimental to the anthem's dignity constitutes a breach; confirmed non-performance, or confirmed compliance with both annexed lyrics and score together with absence of dignity-harming manner, rules out breach. | `mannerBreach_iff`, `art6_mannerBreach_negated_iff` |
| Art. 10(1) with Art. 4 | When actually performing at an Article 4 mandatory occasion, using either the standard performance score or the official recording suffices; a version breach holds only when duty and performance are established and both official versions are negated. Confirmed omission excludes a version breach; if the standard score is negated while use of the official recording remains unknown at an actual mandatory performance, version breach remains undetermined. | `versionBreach_iff`, `art10_versionBreach_negated_iff`, `omission_excludes_versionBreach`, `recording_unknown` |
| Art. 10(2) | The Ministry of Foreign Affairs or an overseas diplomatic mission dealing with a relevant foreign diplomatic department or international organization for diplomatic activities triggers the supply duty; full fulfillment requires supplying both the standard performance score and the official recording version, and omitting either version negates full compliance. | `art10_p2_diplomatic_supply_iff` |
| Art. 10(3) | The State Council sports administrative department dealing with a relevant international sports organization or event organizer for international sports games triggers the supply duty; full fulfillment likewise requires supplying both the standard performance score and the official recording version. | `art10_p3_sports_supply_iff` |
| Art. 10(4) and cross-paragraph contrast | Both official versions must undergo organized review/approval and recording by State Council-designated departments and be published on both China NPC Web and China Government Web. The cross-paragraph theorem contrasts Article 10(1)'s disjunctive on-site use rule (using only the standard score rules out breach) against Articles 10(2)–(3)'s conjunctive dual-version supply duties and Article 10(4)'s conjunctive dual-portal publication requirement (omitting the official recording or either portal negates full compliance). | `art10_p4_publication_iff`, `art10_use_disjunctive_vs_supply_and_portal_conjunctive` |

### 2. Constitutional symbol status and primary/secondary curriculum inclusion supplements (Articles 3(1) and 11(1))

Module and namespace are both `CnLaw.Semantics.Constitutional.NationalAnthem.EtiquetteBroadcastAndLiability` (remaining theorems for Articles 1–3, 5, 7–9, and 11–16 are documented in Section 3 of [`national-symbols-honors.md`](national-symbols-honors.md)).

| Provision | Test and limits | Public theorems |
| --- | --- | --- |
| Art. 3(1) | The National Anthem of the PRC carries the dual constitutional status of both symbol and sign of the PRC; compliance holds when all three elements are established and is negated when any element is negated. | `art3_symbol_and_emblem_iff` |
| Art. 11(1) | Primary and secondary education must incorporate the national anthem; inclusion holds when both educational scope and anthem inclusion are established, and is negated when either is negated (the four school-level teaching duties under Paragraph 2 are characterized separately by `art11_school_education_iff`). | `art11_curriculum_inclusion_iff` |

### 3. Evaluation semantics and whole-law article-by-article verification notes

`FactStatus` follows strong Kleene three-valued semantics distinguishing established, negated, and undetermined facts: in conjunctions, any explicit negation yields negation while only all-established inputs yield establishment; in disjunctions, any explicit establishment yields establishment while only all-negated inputs yield negation. Comparable occasions under items 2 and 5, residual grounds under item 9, event significance, harm to dignity, and version identity remain external factual inputs and do not automatically imply administrative detention or criminal liability under Article 15.

All 16 numbered articles (23 paragraphs) are aligned to the authoritative edition `2017-09-01` and registered in `scripts/norm_verify_registrations/cn_02_042.json`: 14 articles (Articles 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, and 16) achieve complete full-text and structured-record verification; Article 1 (where upstream extraction omitted "pursuant to the Constitution" from structured fields) and Article 4 (where upstream extraction truncated items 6–9 and placed "opening, closing" into the temporal field) retain complete verbatim lexical mappings without forging projections for defective records, remaining honestly marked as partial pending upstream re-extraction.
