## When can a shareholder who received no meeting notice seek annulment?

Module `CnLaw.Semantics.CivilCommercial.Company.ResolutionRemediesExactPeriod`, namespace `CnLaw.Semantics.CompanyLaw.ResolutionRemedies`.

Company Law (2023 revision, effective 1 July 2024), Article 26(2). The adapter `omittedCalendarTiming` uses the sources of `art26ResolutionRevocable` and calls `timing`. It assumes a shareholder missed notice of the shareholders’ meeting. Standing, defects and time of day remain outside scope. Knowledge means the established date of actual or constructive knowledge.

| Facts | Result | Theorem |
|---|---|---|
| Invalid date or impossible sequence | Invalid dates yield unknown. Knowledge before the resolution or after filing is inconsistent. | `omittedCalendar_invalid`, `omittedCalendar_order` |
| Known date | Filing must meet both inclusive limits, one year from the resolution and sixty days from knowledge. | `omittedCalendar_known` |
| Missing date of knowledge | Expired after the annual limit, otherwise evidence is needed. | `omittedCalendar_missing` |

Counting starts the following day. The anniversary clamps to month end if needed. The existing interface accepts same-day filing. Supply `StatutoryHolidayCalendar.classify` and separate rollover policies for the year and the sixty days, in that order. Filing by the raw deadline needs no schedule. Later filings use the selected policy. Missing or conflicting data leave the result unknown unless the other deadline independently rules out filing. No additional coverage is claimed.

For a resolution on 1 March 2027 and filing on 1 March 2028 without rollover, knowledge on 31 December 2027 is too early for timely filing. Knowledge on 1 January 2028 puts filing exactly on both deadlines (`omittedCalendar_leap_crossing`). If both fall on a simulated holiday, filing the next day requires both extensions (`omittedCalendar_rollover`). See `omittedCalendar_february`, `omittedCalendar_missing_schedule` and `omittedCalendar_partial` for leap days and incomplete or conflicting schedules.

The source check also covers the ordinary sixty-day rule in paragraph 1. The three records are checked by `ordinaryProjection`, `discoveryProjection` and `extinctionProjection`. The theorem `resolutionLimit_sources` joins the two excerpts of paragraph 2 back to the original model’s source. All 181 material characters are mapped. The extracted quotations cover 95, omitting the full grounds and minor-defect exception in paragraph 1. Article verification remains partial.
