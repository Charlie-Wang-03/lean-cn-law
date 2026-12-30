## Resident identity cards: general provisions, issuance, settlement filing, and use (Arts. 1, 3–6, 8–10, 13–14)

Resident Identity Card Law of the People's Republic of China (national ID `cn_04_042`, authoritative edition `2011-10-29`, effective `2012-01-01`), anchored to `corpus/national/cn_04_042/articles/*.md`.

Module `CnLaw.Semantics.Administrative.IdentityCard.General`, namespace `CnLaw.Semantics.Administrative.IdentityCard.General`.

| Provision | Decision and limits | Proof |
| --- | --- | --- |
| 3(1)–(2) | Registration completeness requires all ten statutory items; missing any item negates completeness. A citizen ID number must be unique, lifelong invariant, compiled by a public security organ, and conform to the national standard. | `card_registration_complete_iff`, `citizen_id_standard_iff` |
| 4(1)–(2) | Card entries require both standard Chinese characters and national-standard numerals. Autonomous organs of ethnic autonomous areas may, based on local conditions, decide to use the autonomous ethnic script concurrently or select one locally common script for Chinese-character entries. | `standard_filling_iff`, `autonomous_script_decision_iff` |
| 5(1)–(2) | Reuses `ResidentCard.validity` from Public Services: under 16 requires confirmed voluntary application for a 5-year term; ages 16–25 receive 10 years, 26–45 receive 20 years, and 46+ receive long-term validity; unknown age remains unresolved. | `validity_issuance_spec` |
| 6(1)–(3) | Format is set by the public security department under the State Council; production and issuance belong uniformly to public security organs. Cards must support both visual and machine reading restricted to Article 3(1) items. Public security organs and police must protect personal information obtained through making, issuing, inspecting, or seizing cards. | `card_production_competence_iff`, `card_content_compliance_iff`, `police_confidentiality_iff` |
| 8 | Issuing authority requires both county-level people's government public security organ status and jurisdiction over the resident's permanent household registration place. | `issuing_authority_iff` |
| 9 | Hong Kong, Macao, and Taiwan compatriots settling in the mainland, overseas Chinese returning to settle, and foreign or stateless persons settling in the PRC with approved naturalization or restoration of nationality must apply when registering permanent residence. | `settler_filing_duty_iff` |
| 10 | Applying for a card requires both filling out the application registration form and presenting the household registration booklet; non-applicants remain unresolved. | `application_materials_iff` |
| 13(1)–(3) | Citizens needing proof of identity in relevant activities have the right to use their ID card, and relevant units and staff may not refuse such use; card personal data obtained during duties or services must be kept confidential. | `identity_use_and_no_refusal_iff`, `unit_staff_confidentiality_iff` |
| 14(1)–(2) | Across the five mandatory presentation scenarios (household registration changes, military service registration, marriage or adoption registration, exit formalities, and other statutory or administrative-regulation cases), eligible cardholders must present an ID card, whereas citizens who have not obtained a card under this Law may use other state-compliant proof; the two routes are mutually exclusive. | `mandatory_presentation_iff`, `mandatory_presentation_exclusive` |

### Notes and upstream corpus observations

- Article 1 states legislative purpose and carries a verbatim NormVerify projection without a tautological boolean wrapper theorem.
- In the pinned corpus, Article 13 has a line break after `有权使用`, splitting paragraph 1 across paths `1` and `2` and placing the confidentiality paragraph at path `3`; models and projections follow those exact paths.
- Upstream national norm extraction omitted the opening clause of Article 3(2), the summary sentence of Article 5(1), the subject clause of Article 9, and items 1–5 of Article 14(1) from its quotes; this module retains full semantic rules and verbatim text mappings so no material characters remain unmapped.
