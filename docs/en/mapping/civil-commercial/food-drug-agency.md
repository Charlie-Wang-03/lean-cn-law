## Food and drug purchasing agents: buyer claims and recourse after compensation

Module `CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodDrugAgency`, namespace `CnLaw.Semantics.FoodDrugAgency`.

The [Supreme People's Court interpretation on punitive compensation for food and drugs](https://www.court.gov.cn/fabu/xiangqing/440841.html), Fa Shi [2024] No. 9, was published on 21 August 2024 and took effect on 22 August 2024. Article 19 applies it to civil cases not finally adjudicated when it took effect, but excludes cases finally adjudicated before then and subsequently retried on application or under adjudication supervision. Later amendments or repeal require checking for the case at hand. The repository uses the pending key `spc-fashi-2024-9`, not a registered national-law identifier; this model does not claim complete statutory article coverage.

Article 3(1) supports a buyer's statutory punitive compensation claim against an agent who knowingly buys unsafe food or counterfeit or substandard drugs, except where the agent does not purchase as a business. Article 3(2), first sentence, denies recourse against the producer after a professional agent knowingly makes such a purchase and bears punitive compensation to the buyer. The second sentence supports recourse according to law after an unknowing agent bears compensation to the buyer; it does not require a professional agent or punitive compensation.

| Proof | Scope |
| --- | --- |
| `classified_review_iff`, `mismatched_basis`, `pending_matching` | The classified entry point constrains all three outputs and demonstrates mismatched and unresolved bases. |
| `review_iff` | Every input produces three components governed by their respective conjunctions. |
| `buyer_iff`, `denial_iff`, `recourse_iff` | Necessary and sufficient conditions for each established route; recourse is against the producer. |
| `professional_boundary`, `unpaid_boundary` | Profession and payment affect the respective routes; the exception does not extinguish other liability. |
| `unknowing_without_profession`, `different_payments` | Unknowing recourse after ordinary compensation requires neither professional status nor punitive compensation. |
| `pending_knowledge`, `pending_profession` | An unresolved fact is not a finding of ignorance or non-professional status. |
| `source_positions` | Main source is article 3(1); supporting source is article 3(2), with matching identity and edition. |

Inputs represent case-specific findings: product status, entrustment, knowledge, profession, requests and compensation must be independently verified. Ignorance must be established. A negative result excludes only the corresponding route, and an unresolved result records review progress. Article 19's temporal applicability, transaction identity, target of the claim and remaining legal conditions are external. The two kinds of compensation are separate inputs whose actual relationship needs review; the model does not decide the lawful scope or amount of recourse. The interpretation's rules and these modeling assumptions require separate review.

The `classifiedAgency.expected` entry point takes separate findings for unsafe food, counterfeit or substandard drugs, and claims under article 148(2) of the Food Safety Law and article 144(3) of the Drug Administration Law. The buyer route requires a matching product and legal basis; the recourse routes do not depend on the basis invoked by the buyer. This entry point replaces the product and buyer-claim fields in the base input with the classified findings. Evidence must support any simultaneous classifications; exclusivity is not assumed. Callers of the basic `agency.expected` entry point must supply an already matched finding. Other legal requirements, the relationship between the compensation findings, and transaction identity remain subject to external review.

Statutory references: [Food Safety Law, article 148(2), 2021 amendment](https://www.samr.gov.cn/spxts/gzdt/art/2023/art_a54cbedacfd44ff5bd2b40504ea98649.html); [Drug Administration Law, article 144(3), 2019 revision](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_b73ec9dabb2d468281d6c994b4bcdaf8.html). Other statutory requirements remain subject to review.
