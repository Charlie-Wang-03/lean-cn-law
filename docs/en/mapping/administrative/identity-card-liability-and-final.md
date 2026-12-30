## Resident identity cards: legal liability and supplementary provisions (Arts. 16–18, 20–23)

Resident Identity Card Law of the People's Republic of China (national ID `cn_04_042`, authoritative edition `2011-10-29`, effective `2012-01-01`), anchored to `corpus/national/cn_04_042/articles/*.md`.

Module `CnLaw.Semantics.Administrative.IdentityCard.LiabilityAndFinal`, namespace `CnLaw.Semantics.Administrative.IdentityCard.LiabilityAndFinal`.

| Provision | Decision and limits | Proof |
| --- | --- | --- |
| 16 | Using false materials to obtain a card fraudulently, renting/lending/transferring a card, or unlawfully seizing another's card triggers a warning plus a fine up to 200 yuan (1 to 20,000 fen) and confiscation of illegal gains. | `art16_sanction_iff` |
| 17(1)–(2) | Impersonating another or using a fraudulently obtained card, or trading/using forged or altered cards, triggers a fine of 200 to 1,000 yuan (20,000 to 100,000 fen) or detention up to 10 days, plus confiscation of illegal gains. Articles 16 and 17 overlap at exactly 200 yuan (20,000 fen) and separate strictly by 1 fen on either side. Forged, altered, and fraudulently obtained cards are seized by public security organs. | `art17_sanction_iff`, `art16_art17_fine_boundary`, `art17_card_seizure_iff` |
| 18(1)–(2) | Forging or altering a card directly triggers criminal liability; committing an Article 16 or 17 act while engaging in criminal activity triggers criminal liability. | `art18_forge_alter_iff`, `art18_criminal_activity_iff` |
| 20 | For confirmed police officers, any of the five listed misconduct acts triggers administrative discipline and, if constituting a crime, criminal liability. Item 3 requires lack of justifiable reason (excluded when justified), and items 4 and 5 require infringement of citizens' lawful rights and interests. | `police_misconduct_liability_iff`, `police_justified_delay_excluded` |
| 21(1)–(3) | Initial applications, renewals, and replacements require paying card cost fees. Fee exemption for urban subsistence-allowance recipients and rural special-hardship residents, and discretionary reduction for other residents in genuine hardship, apply strictly to initial applications and renewals—replacements are excluded. All fees collected by public security organs must be remitted in full to the state treasury. | `card_fee_rule_iff`, `replacement_excluded_from_fee_relief`, `treasury_remittance_iff` |
| 22 | Active-duty People's Liberation Army personnel and People's Armed Police follow separate rules formulated by the State Council and Central Military Commission, mutually exclusive with ordinary civilian procedures. | `military_special_rule_iff` |
| 23(1)–(3) | The Law took effect on 2004-01-01 and repealed the former Regulations. Cards issued under the former Regulations ceased to be usable on 2013-01-01, while cards issued under this Law before 2012-01-01 remain valid within their validity periods (invalid calendar dates stay undetermined). After a state decision to issue new-generation cards, the State Council determines the stop-use date of older cards. | `transitional_card_validity_spec`, `new_gen_cutoff_iff` |

### Upstream norm-extraction verification notes

- Upstream `CnLawNational.N.Administrative.S042` omitted the itemized subparagraph quotes in Articles 16(1), 17(1), and 20(1); this module supplies full K3 semantic rules and verbatim text mappings for every item.
- In Article 21(2), upstream extraction records `i_40[0]` and `i_40[1]` invert passive recipient residents (`对……免收工本费` / `对……可以减收工本费`) into the `who` actor field (in particular, `i_40[1]` labels hardship residents as holding `.permission` to reduce the fee). To maintain verification accuracy, these two sentences keep verbatim text mappings without misleading `@[norm_projection]` declarations until upstream extraction is repaired.
