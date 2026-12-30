Module CnLaw.Semantics.Procedural.AdministrativeLitigation.EvidenceBurdenRules, namespace CnLaw.Semantics.AdministrativeLitigation.EvidenceBurdenRules

## Administrative Litigation Law · Self-initiated collection bar, deferral and supplement permission, and the burden of proof

If a defendant collects evidence on its own from a witness during litigation, does a later court permission to supplement evidence make that collection lawful? When the plaintiff's evidence fails, is the defendant's existing burden of proof lifted?

The [Administrative Litigation Law of the People's Republic of China](https://wb.flk.npc.gov.cn/flfg/PDF/23d1a3847d2440d88dda4ccc34f39ef2.pdf) (second amendment on 27 June 2017, in force from 1 July 2017), Articles 35, 36 and 37, together govern evidence collection and the burden of proof. This topic models their statutory conditions separately. The main module is [EvidenceBurdenRules.lean](../../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/EvidenceBurdenRules.lean).

| Theorem | Article | Model rule and three-valued semantics |
| --- | --- | --- |
| `art35_self_collect_bar_expected` | Article 35 | Gives the full return equation of the five-element conjunction for the self-initiated collection bar over input facts for actor, stage, self-initiation, collecting act and protected target. |
| `art35_self_collect_bar_established_iff` | Article 35 | The bar is established iff all five statutory elements are established inputs. |
| `art35_self_collect_bar_negated_iff` | Article 35 | The bar is negated iff at least one of the five statutory elements is a negated input, regardless of other unassessed elements. |
| `art36_deferral_expected_eq` | Article 36(1) | Gives the full return equation of the two fields deferral grounds and deferral permission, where grounds are the conjunction of prior collection and just cause. |
| `art36_deferral_allowed_established_iff` | Article 36(1) | Deferral permission is established iff deferral grounds are established and court permission is established. |
| `art36_deferral_allowed_negated_iff` | Article 36(1) | Deferral permission is negated iff at least one of prior collection, just cause or court permission is a negated input. |
| `art36_supplement_expected_eq` | Article 36(2) | Gives the full return equation of the two fields supplement grounds and supplement permission, with plaintiff or third party computed by disjunction. |
| `art36_supplement_allowed_established_iff` | Article 36(2) | Supplement permission is established iff either plaintiff or third party has raised new matter and court permission is established. |
| `art36_supplement_allowed_negated_iff` | Article 36(2) | Supplement permission is negated iff both plaintiff and third party are negated, new matter is negated, or court permission is negated. |
| `art36_pending_permission_keeps_grounds_established` | Article 36(2) | If plaintiff or third party has raised new matter and the ground is established while court permission remains undetermined, the ground output is established and the permission output stays undetermined. |
| `art37_expected_eq` | Article 37 | Gives the full return equation of plaintiff permitted scope, plaintiff evidence credited and defendant burden remains, computed as three independent components. |
| `art37_burden_remains_established_iff` | Article 37 | The defendant burden remains established iff the defendant burden basis is established and the burden is not yet performed, independent of plaintiff evidence fields. |
| `art37_burden_remains_negated_iff` | Article 37 | The defendant burden remains negated iff the burden basis is negated or the burden is performed, ruling out a constant-true component. |
| `art37_invalid_evidence_keeps_burden` | Article 37 | When the plaintiff has offered evidence that is negated as invalid while the defendant basis exists and is unperformed, the plaintiff evidence field is negated and the defendant burden field is established. |
| `art37_unknown_evidence_keeps_burden_and_evidence_pending` | Article 37 | When the plaintiff evidence validity is still undetermined, the plaintiff evidence field stays undetermined rather than negated and the defendant unperformed burden field stays established. |

Modeling boundaries: actor classification, litigation stage, self-initiation, just cause, court permission, evidentiary validity and the defendant's burden basis and performance are external facts supplied as three-valued inputs. Article 36 permission to defer or supplement submission to the people's court is not an exception allowing self-initiated collection from the plaintiff, third parties or witnesses under Article 35. This topic does not decide case-specific weight of evidence, court-initiated investigation rules, or sanctions for unauthorized supplementation.

The module also contains four source-provision pinning theorems (fixing law id, edition key, article and paragraph metadata) and four anonymous boundary examples. The coverage shard registers the fifteen universal theorems above across Articles 35, 36 and 37, all first-time coverage registrations for these three articles without altering other existing registrations of this law.
