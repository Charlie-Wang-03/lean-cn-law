## Stale article-number citations after the Public Security Administration Punishments Law renumbering

The Public Security Administration Punishments Law was revised in 2025 and took effect on 2026-01-01.
Its articles grew from 119 to 144 and were renumbered throughout. Three instruments still in force
cite article numbers from the 2012-amended edition (effective 2013-01-01): the Military Facilities
Protection Law (2021-08-01), the Detention Center Regulation (2012-04-01), and the Hotel Industry
Public Security Measures (2022-05-01).

New module `CnLaw.Semantics.Administrative.CrossReferenceRenumber.RenumberedCitations`,
namespace `CnLaw.Semantics.CrossReferenceRenumber`. Pinned corpus `lexifina/china-law@8cfb75cf`.

| Citing provision | Cited article | Old content at that number (2012-amended, eff. 2013-01-01) | New content at that number (2025-revised, eff. 2026-01-01) | Where the same topic now sits |
| --- | --- | --- | --- | --- |
| Military Facilities Protection Law art. 60 | PSPL art. 23 | five categories of disturbing order | four grounds not to execute detention | art. 26 |
| Military Facilities Protection Law art. 61 | PSPL art. 28 | radio interference, refusal to cure | disturbing large public events | art. 32 |
| Military Facilities Protection Law art. 62 | PSPL art. 33 | damaging public facilities, border markers | intruding into computer systems | art. 39 |
| Detention Center Regulation art. 12 | PSPL art. 21 | four grounds not to execute detention | leniency for voluntary truthful statements | art. 23 |
| Hotel Industry Measures art. 18 | PSPL art. 102 | review and litigation against a decision | body inspection and biometric sampling | art. 121 |

Proofs: `militaryArt60_stale`, `militaryArt61_stale`, `militaryArt62_stale`,
`detentionCenterArt12_stale`, `hotelArt18_stale`, and the combined `all_five_stale`.
The renumbering itself is proved by `art21_renumbered`, `art23_renumbered`, `art28_renumbered`,
`art33_renumbered` and `art102_renumbered`. `same_number_alone_is_unsound` shows that all five
"same number, same content" assumptions are false.

The model decides one factual question only: whether the cited number still carries the topic the
citing provision relies on. It does not decide which edition governs a case, and it does not classify
the defect. The last column checks only the topic tag in `art*_renumbered` and **does not prove
normative equivalence** between old and new provisions:
- Old art. 21 moved to new art. 23, where **new paragraph 2** introduces a substantive carve-out
  removing non-execution immunity for items (1)–(3) when the violation is serious with egregious
  impact, or for items (1) and (3) upon two or more violations within one year — a key substantive
  difference when assessing whether Detention Center Regulation art. 12 can simply redirect to art. 23;
- art. 26 adds urban rail vehicles and raises the fine ceiling;
- art. 32 merges the first two items and adds unauthorized radio stations and frequency occupation;
- art. 39 adds public water supply and highway facilities;
- art. 121 extends reviewable decisions to confiscation, recovery, and restrictive or prohibitive measures.

Whether each cross-reference should be redirected there is for legal review. The two administrative
regulations do not yet have registered source identifiers in this repository and are recorded as
unregistered external sources without inventing identifiers. This topic verifies cross-reference
renumbering only and is excluded from national-law deep semantic coverage counting.

One similar citation is out of scope: art. 7 of the Measures on Custody Education for Prostitution
cites old art. 66 (now art. 78), but that regulation is marked repealed in the pinned mirror and is
not in force.
