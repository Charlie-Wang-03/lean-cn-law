## When does liability of a vaccine producer or seller extend to its personnel?

[Articles 79 and 80 of the Vaccine Administration Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dde03480953841a5912c864dc29003d0.html) were adopted on 29 June 2019 and took effect on 1 December 2019 under Article 100. The [list of laws in force as of 28 August 2026, entry 64](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) lists the 2019 enactment. Checked on 26 December 2026 against the pinned text of `cn_04_069`, edition `2019-06-29`, mirror `lexifina/china-law@8cfb75cf`.

Module `CnLaw.Semantics.Administrative.VaccineAdministration.DrugLiability`, namespace `CnLaw.Semantics.VaccineAdministration.DrugLiability`.

A penalty against the unit alone does not establish personal liability under Article 80(3).

Suppose a seller’s vaccines are classified as inferior and the counterfeit classification has been ruled out. For goods worth RMB 400,000, the statutory base is RMB 500,000. The unit faces a fine of RMB 5 million to 15 million inclusive. While seriousness remains unresolved, both the certificate sanction and the liability of a known key-post employee remain open. A finding of seriousness brings the employee within paragraph 3. The employee’s fine uses income received from that unit during the violation. Criminality requires a separate finding.

`valuationModel` binds the actual `Record.valuation` calculation to the full text of Article 80(1), with the full text of paragraph 2 as a related provision. `unitBand` calls its `expected` value for both fine brackets. Values and bases are in fen; the base alone does not establish liability, and missing value is not treated as zero.

| Provision and binding | Test | Public theorems |
| --- | --- | --- |
| 79(1) `art79p1` | A violation of this law and a criminal offence by the same party trigger heavier criminal liability. If either fact is ruled out, Article 79 does not apply. Unresolved criminality leaves that consequence open for a confirmed violation. | `heavier_iff`, `heavier_negated_iff`, `independent_crime` |
| 80(1) and (2) | For production or sale, each classification triggers its own basic sanctions. Only the inferior branch requires seriousness for certificate sanctions. Both branches check the proposed fine separately. | `unit_results`, `unit_fine_absolute_minimum`, `unit_unknown_at_minimum` |
| 80(1) `art80p1` | Producing or selling counterfeit vaccines triggers certificate sanctions and a fine of 15 to 50 times the base. Both unit fines raise the base only when value falls below RMB 500,000. | `fake_fine_iff`, `valuation_split` |
| 80(2) `art80p2` | Inferior vaccines carry a fine of 10 to 30 times the base. Only serious cases trigger certificate sanctions. Missing value leaves the other conditions assessable. | `poor_fine_iff`, `unknown_value`, `severity_scope` |
| 80(3) `art80p3` | A legal representative, principal, directly responsible supervisor, key-post employee or other responsible person falls within this paragraph for counterfeit vaccines or serious cases involving inferior vaccines. The role test combines with either certificate trigger even under uncertainty. | `personal_iff`, `personal_certificate_link` |
| 80(3) | The drug regulator at provincial level or above confiscates the specified income, fines the person 1 to 10 times that income and imposes a lifetime ban on drug production and business activities. Public security authorities impose 5 to 15 days of detention. Missing income leaves the duration test available. | `personal_result`, `personal_fine_iff`, `missing_income`, `detention_iff` |

In paragraphs 1 and 2, `basic` covers confiscation of unlawful gains, offending vaccines and the specified dedicated items, suspension for rectification and a fine by the drug regulator at provincial level or above. The `certificates` field covers revocation of the drug registration certificate up to and including possible revocation of the production licence. It leaves the precise measure open. Paragraph 3 shares the triggering conditions without requiring an earlier revocation order.

For a sale of counterfeit vaccines worth RMB 400,000, a finding that the case is not serious leaves both unit triggers intact. A fine of RMB 7.5 million meets the lower limit. If the only possible role is that of directly responsible supervisor, ruling it out excludes personal liability under paragraph 3. Leaving it unresolved keeps liability open.

With unknown goods value, a proposed unit fine below RMB 7.5 million for counterfeit vaccines or RMB 5 million for inferior vaccines fails. At the respective minimum, an established trigger still leaves the check open because the actual value may be higher. An established personal-liability trigger with missing income leaves the personal fine check open. A failed trigger rules it out even if the amount is missing. A proposed fine or detention outside a known range fails even when the trigger is unresolved.

Run `fake.expected`, `poor.expected` and `personal.expected` for the same conduct. Bounds are inclusive. Money is in fen and missing amounts use `none`. Each proposal check includes the corresponding liability trigger. Classification, roles, seriousness and criminality require external findings. Conflicting classifications require review. The model leaves concurrence, offsets, discretionary choices and actual enforcement open.

From the repository root, run `lake env lean CnLaw/Semantics/Administrative/VaccineAdministration/DrugLiability.lean` for proofs and examples. Run `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_069 --articles 79 80` for the four quotations. Append `Projection` to each binding name for its projection.
