## Does counting back from bankruptcy acceptance match counting forward from the act?

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.AvoidanceExactPeriod` in namespace `CnLaw.Semantics.Bankruptcy`. The comparison reuses the sources of `art31Model` and `art32Model` for Articles 31 and 32 of the Enterprise Bankruptcy Law (adopted in 2006, effective 1 June 2007). It adds no article coverage.

For direct acceptance only, pass the act date and court acceptance date to `art31Lookback.expected` or `art32Lookback.expected`. Subtract one year or six months from acceptance, clamp to month end and apply no holiday adjustment. Both endpoints follow the inclusive convention of `withinAvoidanceWindow`. A same-day match cannot establish which event occurred first. Converted proceedings, substantive conditions and intraday ordering remain outside this comparison. Existing models and conversion rules are unchanged.

| Check | Theorem |
|---|---|
| Invalid act date, invalid acceptance date or calendar underflow yields unknown | `calendarWindow_none` |
| For valid inputs with ordered endpoints, the day difference test is equivalent to closed interval membership | `calendarWindow_bounds` |
| Article 31, 2024-02-29 back to 2023-02-28 | `art31_leap_lookback_divergence` |
| Article 32, 2023-08-31 back to 2023-02-28 | `art32_month_end_lookback_divergence` |

Both windows exclude February 27 and include February 28. Counting forward from February 28 reaches only 2024-02-28 and 2023-08-28 respectively. Both existing models exclude the act with an all-workday schedule. The direction of calculation changes the result. The choice of legal interpretation remains open for review.
