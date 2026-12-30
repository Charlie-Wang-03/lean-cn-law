## National Park Law Articles 55, 56 and 58: zone-based fines differ across articles (`CnLaw/Semantics/Ecology/NationalPark/ZoneFines.lean`)

Corpus basis (`lexifina/china-law@8cfb75cf`, National Park Law, national skeleton `cn_07_026`, in force 1 January 2026):

- Article 55 (core protection zone): activities **outside** Article 27 may be fined up to **100,000 yuan**; illegal construction or engineering, **100,000–1,000,000**; ecological damage, **1,000,000–5,000,000**.
- Article 56 (general control zone): activities **outside** Article 28 may be fined up to **50,000 yuan**; illegal construction or engineering, **50,000–500,000**; ecological damage, **500,000–2,000,000**.
- Article 58: activities **within** Articles 27 and 28 without necessary measures may be fined up to 100,000 yuan; for ecological damage, **100,000–500,000** in the core zone and **50,000–200,000** in the general zone.

Article 58 is already modelled in `NationalPark/ProtectiveMeasures.lean` (#2116). This topic does not repeat it; it adds Articles 55 and 56 and checks the relations between the three articles.

| Statutory element / purpose | Lean 4 symbols | Theorems |
|---|---|---|
| Articles 55 and 56: fine bands for two zones × three violation forms | `zoneBand`, `zoneBandModel` | — |
| Within one zone adjacent bands meet exactly (upper limit of one equals lower limit of the next) | `zoneBand` | `adjacent_tiers_meet` |
| Within one zone both limits are monotone across the three bands, with no inversion | `zoneBand` | `tiers_monotone` |
| For any band the core zone's upper limit is not lower than the general zone's | `zoneBand` | `core_not_lighter` |
| Article 58 ecological-damage bands (within-scope activity without necessary measures): 100,000–500,000 in the core zone, 50,000–200,000 in the general zone | `art58DamageBand`, `art58Model` | — |
| For the same ecological damage, Articles 55 and 56 have strictly higher lower and upper limits than Article 58 | `zoneBand`, `art58DamageBand` | `out_of_scope_strictly_heavier` |
| Both lower and upper limits are always ten times higher (verified via `zoneBandModel` and `art58Model`) | `zoneBandModel`, `art58Model` | `tenfold_gap` |
| Article 58's core-zone damage cap (within-scope activity without necessary measures) is below Article 55's construction cap | `zoneBand`, `art58DamageBand` | `in_scope_cap_below_construction_cap` |
| 200,000 yuan falls in both Article 58's core-zone damage band and Article 55's construction band | `zoneBand`, `art58DamageBand` | `bands_overlap_at_two_hundred_thousand` |

**First finding: no inversion inside an article.** The three bands of Articles 55 and 56 meet end to end (core zone 100,000 / 100,000–1,000,000 / 1,000,000–5,000,000; general zone 50,000 / 50,000–500,000 / 500,000–2,000,000), both limits are monotone, and the core zone's upper limit is never lower than the general zone's in any band. This part is a false-positive check and is not registered as a defect.

**Second finding: the cross-article gap.** For ecological damage, both the lower and upper limits in Articles 55 and 56 (activities outside scope) are ten times those in Article 58 (activities within scope **without necessary measures**), in both zones. Further, under that Article 58 prerequisite of a within-scope activity failing to take necessary measures, the core-zone damage cap (500,000) is below Article 55's out-of-scope illegal construction cap (1,000,000). The topic checks the amounts only; it does not decide whether the difference is a deliberate distinction between two violation forms and does not register a defect.

**Model boundary**: amounts are in yuan and inclusive. The model does not decide whether an activity falls inside the Article 27 or 28 lists, whether ecological damage occurred, or whether illegal construction and ecological damage can hold at once.

## Overlap and coverage

- `NationalPark/ProtectiveMeasures.lean` (#2116) covers Articles 30 and 58; this topic does not repeat Article 58's element model and only cites its damage band amounts.
- The unified defect ledger has no entry on the National Park Law, and no open pull request covers it.
- `data/semantic_coverage` previously registered Articles 30 and 58 of this law; this topic adds Articles 55 and 56.

## Re-verification

```sh
lake env lean CnLaw/Semantics/Ecology/NationalPark/ZoneFines.lean
python scripts/semantic_coverage.py --law-id cn_07_026
python scripts/verify_all.py --stage topic --base origin/main
python scripts/check_semantics_conformance.py --base origin/main
```
