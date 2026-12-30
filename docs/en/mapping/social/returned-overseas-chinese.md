---

## Protection of returned overseas Chinese and their relatives — benefits after settlement abroad

The [PRC Law on the Protection of the Rights and Interests of Returned Overseas Chinese and Their Relatives](https://www.gjxfj.gov.cn/gjxfj/xxgk/fgwj/flfg/webinfo/2016/03/1460585589853219.htm) (`cn_06_003`) took effect on 1991-01-01. The model uses the second amendment of 2009-08-27. Both paragraphs of Article 20 and Article 28 match `lexifina/china-law@8cfb75cf` including punctuation.
Module `CnLaw.Semantics.Social.ReturnedOverseasChinese.Settlement`, namespace `CnLaw.Semantics.ReturnedOverseasChinese`.

| Provision | Rule and limits | Public theorems |
| --- | --- | --- |
| Art. 20(1), final clause | No organization or individual may impair the lawful interests of a returned overseas Chinese person or a qualifying relative who settles abroad with approval. Applying or travelling alone does not establish settlement. | `nonImpairment_iff`, `no_settlement` |
| Art. 20(2) | For covered employees who settle abroad after special retirement (离休), retirement (退休) or withdrawal from service (退职), test continuation of each existing special retirement payment, retirement payment, withdrawal payment or pension separately. | `continuation_iff`, `any_fact_status` |
| Art. 28 | Stopping, withholding, appropriating or diverting a covered payment triggers an order by the relevant unit or competent authority to pay arrears, together with compensation according to law. | `arrears_iff`, `outside_scope` |
| Art. 28 | Administrative discipline applies to directly responsible supervisors and other directly responsible personnel. Criminal liability requires a crime. | `personal_effects_iff` |

Anonymous examples check missing approval and pension evidence for a retired relative, all three evidence states for diversion of a withdrawal payment, and the following synthetic case. A returned overseas Chinese special retiree settles abroad. The payment is withheld, the supervisor is directly responsible and no crime occurred. Arrears, compensation and discipline follow. If only direct responsibility becomes uncertain, discipline remains unresolved while monetary remedies stand. Ruling out the sole act of withholding removes all three triggers. Diversion alone also triggers monetary remedies for a covered withdrawal payment.

Article 23(1) of the [Implementing Measures, State Council Order No. 410](https://xzfg.moj.gov.cn/law/download?LawID=89&t=1781839280328&type=pdf), effective 2004-07-01, addresses retirement or special retirement under national rules, approval to settle abroad, pension collection by proxy and proof of life. The model tests only express statutory conditions. Missing approval evidence can leave Article 20(1) unresolved while paragraph 2 is assessed separately. This does not establish actual eligibility to collect without approval. Review is needed on withdrawal from service and collection procedures. Status, existing entitlement, conduct and criminal elements require external findings. The model determines neither amounts nor a legislative defect.
