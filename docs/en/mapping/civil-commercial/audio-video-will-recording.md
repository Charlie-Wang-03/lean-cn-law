# Witnesses present and recorded identities in an audio-video will (Article 1137)

Module `CnLaw.Semantics.CivilCommercial.Succession.AudioVideoWillRecording`, namespace `CnLaw.Semantics.AudioVideoWillRecording`.

[Civil Code Article 1137](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html) took effect on 1 January 2021. The module unfolds the witnesses present, their qualification and the persons actually recorded in the audio-video into a per-person check, reusing `Witness` from [PrintedWillWitnesses.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/PrintedWillWitnesses.lean) and `isQualifiedWitness` and `WillDate` from [WillFormalityRequirements.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/WillFormalityRequirements.lean), and compares it with the old boolean `WillForm.audioVideo` model. The existing rules still account for interests listed in [Article 24 of Succession Interpretation (I)](https://www.court.gov.cn/zixun/xiangqing/282091.html).

## Does a missing entry mean the person was not recorded?

Suppose the testator and two qualified witnesses were present, the roster is consistent and the date is complete. The testator’s name and the first witness’s likeness are confirmed. Consider four possibilities for the second witness.

| Evidence for the second witness | Search complete for that person? | Individual finding | Formal check |
| --- | --- | --- | --- |
| No entry yet, or neither feature found in the portions examined | No | Pending | Pending |
| Neither name nor likeness appears anywhere in the material | Yes | Confirmed absent | Fails |
| No likeness, and the name is still inaudible | Yes | Pending | Pending |
| Likeness confirmed, name still inaudible | No | Recorded | Passes |

The second argument to `checkWithReview` lists the people for whom the search for both name and likeness is complete across the material under review. This is a way to describe the evidence examined. Article 1137 does not require a separate list. A complete search may leave identity uncertain. A confirmed name or likeness suffices without an exhaustive search for the other. The original `check` continues to treat a missing entry as absence.

`pendingPeople` lists unresolved identities in order, starting with the testator and then the qualified witnesses present. Recording entries cannot add witnesses. Resolve any roster conflict first. As in the original check, an unresolved required identity defers the overall verdict even when too few witnesses qualify or part of the date is known to be missing. The qualification rules and count remain unchanged. Date completeness still uses the established presence or absence of year, month and day.

| What the proof checks | Model | Theorems |
| --- | --- | --- |
| Per-person evidence, including uncertainty after a complete search | `reviewedStatus` | `reviewed_status_iff` |
| Membership and order of the list of people needing further review | `pendingPeople` | `pending_people_exact`, `pending_person_iff` |
| All three outcomes, unchanged passing conditions, and agreement with the original check after complete searches | `checkWithReview` | `check_with_review_result`, `review_pass_iff`, `review_complete_eq_check` |
| Changing the search list for unrelated people or appending an unrelated entry affects neither pending identities nor the verdict | `pendingPeople`, `checkWithReview` | `review_depends_only_on_required_people`, `other_record_does_not_change_review` |
| Unexamined and confirmed missing evidence for one witness, a missing testator entry, an heir and a duplicate identity | `checkWithReview` | `missing_witness_review_cases`, `review_preserves_roster_and_qualification` |

## Original checks and source mapping

| Check | Model | Theorems |
|---|---|---|
| Original conditions and witness count, empty and single-entry recordings | `check`, `recordedStatusOf` | `check_eq`, `length_qualifiedIds`, `recordedStatusOf_nil`, `recordedStatusOf_single` |
| Recording entries merge by identity: name or likeness established records the person; both negated or no entry means not recorded; duplicate entries merge into one identity | `RecordingEntry`, `recordedStatusOf`, `recordedStatus` | `recordedStatusOf_single_established_iff`, `recordedStatusOf_single_negated_iff` |
| Duplicate identities on the roster, the testator on the witness roster, or undetermined recording facts for the testator or a qualified witness present return `none` for clarification | `rosterConsistent`, `check` | `check_none_iff`, `duplicate_witness_identity_conflict`, `testator_in_roster_gives_none`, `undetermined_record_evidence_gives_none` |
| The check passes if and only if the roster is consistent, at least 2 witnesses are present and qualified, and the recording contains both the full date (year, month and day) and the name or likeness of the testator and each qualified witness present. | `check` | `check_eq_some_true_iff`, `pass_requires_two_qualified_and_clean_roster`, `pass_requires_testator_recorded`, `pass_requires_qualified_witness_recorded`, `pass_requires_complete_ymd` |
| A recorded absent person counts toward neither the witness number nor replaces a witness present; repeated recordings of one witness do not add a witness; unqualified witnesses are not counted | `qualifiedIds`, `check` | `absent_recorded_person_not_counted`, `missing_present_witness_cannot_be_replaced`, `repeated_recording_entries_do_not_add_witness`, `repeated_recording_entries_same_verdict`, `unqualified_present_witness_not_counted` |
| Testator and witnesses are recorded separately: recording only one side fails; name and likeness substitute for each other; missing both or missing date fails | `check` | `testator_and_witness_recorded_separately`, `name_likeness_substitution`, `missing_name_likeness_or_date_rejected`, `baseline_passes` |
| Projection to the old `WillForm.audioVideo` interface: passing the new check implies passing the old one; on the common domain of a clean roster and settled facts the two are equivalent; duplicate identity records return `none` in the new check while the old interface passes; the old single boolean cannot express pending evidence | `toLegacy` | `check_pass_implies_legacy_valid`, `legacy_valid_iff_check`, `duplicate_identity_same_old_verdict`, `duplicate_witness_identity_conflict`, `legacy_boolean_cannot_express_pending` |
| Both checks refer to the same edition, provision and quotation of Article 1137 and retain their respective functions | `audioVideoWillBinding`, `recordingReviewBinding` | `art1137_source_exact`, `recording_bindings_exact` |
| Check the duty, actors, witness threshold and four terms. Decoding succeeds exactly when restoring the final full stop reproduces the quoted article | `art1137Clauses`, `art1137Mapping`, `art1137Projection` | `art1137_projection_exact`, `art1137_decode_exact` |

The module does not assess the authenticity or integrity of the recording, editing traces or the truth of the recorded date, nor the ultimate validity of the will. Witness qualification and interest follow Article 1140 and Article 24 of Succession Interpretation (I) and are externally established.
