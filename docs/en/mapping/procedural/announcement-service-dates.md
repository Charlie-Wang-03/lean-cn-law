Module CnLaw.Semantics.Procedural.CivilProcedure.AnnouncementServiceDates; Namespace CnLaw.Semantics.CivilProcedure.AnnouncementServiceDates

# Issue date of a notice published through multiple channels

Article 138 of the [Supreme People's Court interpretation of the Civil Procedure Law](https://www.court.gov.cn/fabu/xiangqing/353651.html) (Interpretation No. 5 of 2015, amended for the second time effective 10 April 2022) selects the last posting or publication date. Special requirements for the method must be followed, and posting at the recipient's residence must be recorded. `cpl-spc-2022` is pending registration, not a national statute identifier or evidence of a completed source-text projection.

`issue_iff` requires a complete set of verified dates and identifies its maximum. `combined_iff` characterizes the four fields only when the issue date is `some d`; `combined_all` gives the result for every input, including `none`. `recording_iff` characterizes established and negated conditional compliance, and `recording_undetermined_iff` characterizes its undetermined cases; unverified residence posting and an unverified or absent recording do not automatically mean that no duty exists. Missing records do not directly decide the validity of service.

`calendarEnd` calls the general time-period kernel only when the calendar date ordinal equals the established issue day. A missing issue day or a mismatching ordinal returns outer `none`; only a match invokes calculation, which can still return an inner unknown for an invalid date. Start-day inclusion and rollover are external inputs. With 30 calendar days and no rollover, the schedule is not read: even an entirely missing or conflicting schedule can yield a determined date, while an invalid date remains unknown. With rollover, the kernel checks from the raw last day: a workday determines that day; holidays advance the search; missing or conflicting data actually encountered give distinct unknown reasons. Exhausting the 60-step advance limit on holidays, or encountering an invalid date, also remains unknown. Outer `none` differs from an inner unknown. How Article 85 of the [Civil Procedure Law (2023 amendment)](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) interacts with the domestic 30-day notice in Article 95 and apply to a case remains a matter for interpretation and factual assessment; the computed date does not establish valid service. Article 139's notice content and Article 140's restriction on simplified procedure require separate assessment and do not follow from an issue date. This topic does not claim full coverage of those adjacent articles or completed registration of the interpretation.

| Theorem | Verified property |
| --- | --- |
| `issue_iff` | Maximum date of a complete, verified, nonempty set. |
| `combined_iff`, `combined_all` | The former covers `some d`; the latter covers all results including `none`. |
| `recording_iff`, `recording_undetermined_iff` | Established, negated, and undetermined conditional recording compliance. |
| `calendarEnd_iff`, `calendarEnd_none_iff` | Calendar connection and exact outer `none` condition. |
| `calendarEnd_noRollover_schedule_independent` | No-rollover output is independent of the schedule. |
| `calendarEnd_rollover_raw`, `calendarEnd_rollover_first_day` | Kernel delegation and workday, missing, and conflict branches at the first checked day. |
| `candidateEnd_sources_exact`, `calendarEnd_sources_exact` | Exact identities, editions, articles, and paragraphs for the interpretation and statute. |
| `candidateEndModel_expected`, `calendarEndModel_expected` | For every input, model outputs equal the respective candidate-period and calendar functions. |
