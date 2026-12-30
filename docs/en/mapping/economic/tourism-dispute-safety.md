# Safety duties and third-party harm in tourism disputes

Module `CnLaw.Semantics.Economic.Tourism.DisputeSafetyLiability`, namespace `CnLaw.Semantics.Economic.Tourism.DisputeSafetyLiability`.

The Supreme People's Court adopted its Provisions on Several Issues concerning the Application of Law in the Trial of Tourism Dispute Cases (Interpretation No. 13 of 2010) on 13 September 2010, effective 1 November 2010. The [2020 amendment and amended text](https://www.court.gov.cn/fabu/xiangqing/282621.html) (Interpretation No. 17 of 2020) was adopted on 23 December, published on 29 December, and effective 1 January 2021. This model fixes that edition and does not exhaustively determine later amendments, repeal, or temporal application. Its repository identity remains pending under `spc-fashi-2010-13`; it is not national-law coverage of the Tourism Law.

| Source | Model and result |
| --- | --- |
| Article 1(3) | `auxiliaryDefinition` separately checks a contract with the operator, assistance in performing its tourism contract, and actual provision of tourism services. The list of services is open-ended. |
| Article 7(1) | `directRule` separately takes the subject, breach of the safety duty, resulting harm, and the tourist's request, yielding the conditions for supporting that request. |
| Article 7(2) | `thirdPersonRule` assesses third-person liability separately from the tourist’s claim for supplementary liability. The latter also requires a link between the breach of the safety duty and the harm caused by the third person. |
| Article 7(1)–(2) | `combined` returns support for the direct claim, third-person liability and support for the supplementary claim, in that order. `combined_established` and `combined_negated` characterize the first two states of each output. `combined_pending_inputs` proves that an output is pending exactly when no required fact is negated and at least one remains unresolved. |

## Which breach matters?

The model reads “corresponding” in Article 7(2) in the context of both paragraphs. It treats the connection to this harm as an interpretive premise. The court must assess three questions separately. Did the breach cause the loss under paragraph 1? Did a third person cause the harm? Did the breach contribute to the harm caused by that third person? The last question supplies `linkToThirdPartyHarm`. A breach elsewhere on the premises does not, by itself, establish that connection.

Suppose the operator left a swimming pool without a lifeguard and a third person injured a tourist elsewhere. If the missing lifeguard had no connection to that injury, the supplementary claim fails under this rule. If the connection remains unresolved and the other requirements hold, the claim remains pending. An established connection in those circumstances supports the claim. `link_controls_supplement` proves that changing this input alone leaves the other two outputs unchanged.

The model takes the subject’s status as an external fact. For an auxiliary provider this requires the Article 1 analysis. A person’s procedural role in a lawsuit does not establish that the person caused the harm. The model leaves the extent of liability, recourse and competing legal grounds open.
