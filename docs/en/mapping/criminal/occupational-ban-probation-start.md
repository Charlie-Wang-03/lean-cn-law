# Criminal Law Article 37-1 × Article 76: Occupational Ban Start After Probation Expiry

Module `CnLaw.Semantics.Criminal.Sentencing.OccupationalBan`; namespace `CnLaw.Semantics.Criminal.Sentencing.OccupationalBan`.

| Check | Main theorems |
| --- | --- |
| Article 37-1 literally lists only sentence completion and parole as start anchors; probation expiry yields no start anchor | `occupationalBanStart_exact`, `art37_1_probation_start_missing` |
| Occupational-ban term is three to five years inclusive | `occupationalBanTerm_exact`, `art37_1_term_range_iff` |
| Source positions and the court’s power | `occupationalBan_source_and_power` |

This topic proves only the literal start-anchor gap and the term range; it does not decide whether a court should impose an occupational ban in a particular case, nor classify the gap as a legislative defect.

Article 37-1(1) gives the court discretion. Assuming a ban has been ordered, the model asks whether the event supplies an expressly listed start date. Successful expiry presupposes that none of the circumstances in Article 77 occurred. The absence of an express start date says nothing conclusive about the power to impose a ban.

The [regression test](../../../../scripts/tests/test_occupational_ban_projection.py) checks the court’s power, actor, prohibited occupation, sentencing condition, both start events and the three-to-five-year term against the national records. It also checks the quotation from Article 76. These checks cover only the stated points.
