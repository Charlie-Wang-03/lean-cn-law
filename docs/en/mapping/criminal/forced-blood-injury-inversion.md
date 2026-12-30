# Criminal Law Articles 333 and 234 — Fixed-term imprisonment for forced blood sale resulting in minor injury

The module and namespace are `CnLaw.Semantics.Criminal.ForcedBloodInjury`.

Article 333(1) distinguishes illegally organizing blood sales from forcing another person to sell blood. Both carry a fine. The [regression test](../../../../scripts/tests/test_forced_blood_injury_projection.py) checks the full paragraph, actor, both conditions, conduct and penalties, and the quotation from Article 333(2) and all sentencing options in Article 234(1).

| Check | Main theorems |
| --- | --- |
| The minimum prison term without injury is 60 months. Assuming referral to Article 234(1) for minor injury, the maximum prison term is 36 months. | `art333_exact` |
| The latter ceiling falls 24 months below the former floor. | `art333_minor_injury_ceiling_below_no_injury_floor` |
| Referral positions, separate blood-sale offences and the basic injury penalty | `forcedSale_referral_positions`, `forcedSale_decoding` |

Only the forced-sale limb enters the comparison. Criminal detention and public surveillance are separate options under Article 234(1). The model does not convert these sanctions, address serious injury or death, or decide whether to restrict the referral or apply the heavier offence.
