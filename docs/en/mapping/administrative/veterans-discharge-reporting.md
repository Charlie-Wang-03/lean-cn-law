## Military Service Law Articles 17 and 29 with the Veterans Placement Regulation Article 51: mismatched start points for post-discharge reporting (`CnLaw/Semantics/Administrative/MilitaryService/DischargeReporting.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`):

- Military Service Law (national skeleton `cn_04_006`, in force 1 October 2021) Article 17: a discharged **soldier** must update the military service registration within forty days of discharge; a discharged **officer**, within thirty days of the placement location being fixed.
- Article 29(2) of the same law: a soldier's discharge **takes effect on the day the unit issues the discharge order**.
- Veterans Placement Regulation (in force 1 September 2024) Article 51(2): self-employed discharged non-commissioned officers and conscripts must report within 30 days of **being approved for discharge**; failing to report for more than 30 days without good cause is **deemed a waiver of placement benefits**.

The module checks text and arithmetic only. It does not decide the actual gap between approval and order in any case, whether good cause exists, or whether the mismatch is deliberate.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Articles 17 and 29: forty days from the discharge order for a soldier's registration | `registrationDeadline`, `registrationModel` | `registration_deadline_eq` |
| Regulation Article 51: thirty days from approval for a self-employed soldier to report | `reportDeadline`, `reportModel` | `report_deadline_eq`, `report_model_eq` |
| Regulation Article 51: waiver without good cause after more than thirty extra days (strictly more: day 60 is still within, day 61 is the first waiver day) | `waiverDay` | `waiver_day_eq`, `report_model_eq` |
| Approval and order on the same day: the waiver falls after the registration deadline | `registrationDeadline`, `waiverDay` | `same_day_waiver_after_registration` |
| Order 22 or more days after approval: the placement waiver precedes the registration deadline | `waiverDay`, `registrationDeadline` | `waiver_before_registration` |
| Boundary: a 21-day gap aligns the first waiver day with the registration deadline, a 22-day gap puts the waiver first | `waiverDay`, `registrationDeadline` | `gap_boundary_witness` |
| The reporting and registration deadlines coincide exactly when approval is ten days after the order | `reportDeadline`, `registrationDeadline` | `report_and_registration_cross_iff` |
| When approval precedes the order, the reporting deadline always precedes the registration deadline | `reportDeadline`, `registrationDeadline` | `report_first_when_approved_first` |
| Worked case: same-day approval and order put the reporting deadline ten days earlier | `reportDeadline`, `registrationDeadline` | `same_day_report_first` |
| The thirty-day grace period is never swallowed: the waiver always follows the reporting deadline | `waiverDay`, `reportDeadline` | `waiver_after_report` |
| The officer period runs thirty days from the placement location being fixed, a point the text leaves undefined | `officerDeadline`, `officerModel` | `officer_deadline_eq` |
| The soldier deadline precedes the officer deadline exactly when the order is strictly more than ten days earlier than the fixed placement date | `registrationDeadline`, `officerDeadline` | `officer_later_iff` |

**Where the mismatch comes from**: Article 17 uses the discharge date for soldiers; Article 29 defines it as the day the discharge order is issued; Regulation Article 51 uses the day discharge is approved. Where approval precedes the discharge order, under the strict "more than thirty days" reading day 60 is the last day within the grace period and day 61 from approval is the first waiver day. Up to a 20-day gap the waiver still falls after the registration deadline; at 21 days the first waiver day coincides with the registration deadline (distinct from the reporting deadline); and beyond 21 days a soldier can lose placement benefits before the registration deadline has even expired.

**Good cause**: the regulation makes the waiver conditional on there being no good cause. The model does not presume that condition; `waiverDay` only gives the waiver point when it holds, and the caller checks good cause as an external fact.

**Model boundary**: dates are integer day numbers on one time base, with no calendar conversion, working-day rules, service time or travel time. The officer's "placement location fixed" date is established externally.

## Overlap and coverage

- `Reservists/Service.lean` covers the Reservists Law (`cn_04_078`) on rank reduction, call-up and exit; it does not touch Articles 17 or 29 or the placement reporting period.
- `MilitaryService/ConscriptionAndNcoResettlement.lean` (already merged on `main`, covering Military Service Law Articles 5, 15, 20, 23, 24, 27, and 54) does not overlap with Articles 17 and 29; this module sits alongside it in the canonical `CnLaw/Semantics/Administrative/MilitaryService/` directory.
- The unified defect ledger has no existing entry on the Military Service Law discharge registration and reporting periods.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Administrative/MilitaryService/DischargeReporting.lean
python scripts/semantic_coverage.py --law-id cn_04_006
python scripts/verify_all.py --stage topic --base origin/main
python scripts/check_semantics_conformance.py --base origin/main
```
