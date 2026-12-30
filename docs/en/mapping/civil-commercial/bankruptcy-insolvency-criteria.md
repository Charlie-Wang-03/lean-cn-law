# Bankruptcy grounds where book assets exceed liabilities

Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.InsolvencyCriteria`, namespace `CnLaw.Semantics.Bankruptcy.InsolvencyCriteria`.

[Supreme People's Court Interpretation (I) on the Enterprise Bankruptcy Law](https://www.court.gov.cn/shenpan/xiangqing/3272.html), Judicial Interpretation No. 22 of 2011, adopted August 29, 2011, effective September 26, 2011. The model anchors the original edition. The Supreme Court’s 2013 tenth repeal list does not list this interpretation; the reported 2020 commercial-law amendments to Interpretations II and III still require independent verification. These checks do not exhaust subsequent changes or repeal decisions, and the edition applicable to a case requires verification. The pending identity `bankruptcy_interp1` is not a registered source or national-law article coverage. The existing `PetitionReview.cause` supplies the national law's article 2 combination; this model does not cover that entire article.

Article 2's three conditions, article 3's financial reports and sufficient contrary evidence, and article 4's five circumstances where book assets exceed liabilities are modeled separately. Under article 4(1), the causal connection to inability to pay must be independently assessed. Other circumstances, court enforcement and the strength of contrary evidence are also externally assessed. A negated specified route does not exclude other evidence or routes, and a bankruptcy ground alone does not establish that a petition must be accepted.

`combined` returns, in order, the specified overdue-debt route, report-based insufficiency route, manifest-inability route, and the bankruptcy ground composed from these routes. `established_conditions` gives the components for the first three and the composition of the fourth; `unknown_counterevidence` and `absent_causation` test pending contrary evidence and negated causation. Inputs have established, negated and undetermined states for the same debtor and time.

`negated_conditions` and `undetermined_conditions` characterize all four outputs; undetermined means neither the established nor the negated conditions hold. The fourth output is expressed in terms of the first three routes, which can be expanded using their own conditions. Each of the five article 4 circumstances has a reachable example, including separate examples for the three alternative first-item causes. These examples do not decide facts, causation, or the scope of the residual category.

`jointObjection` models article 1(2): both the joint obligor retaining ability to pay and the party raising the specified objection must be assessed. This objection does not alter `combined`'s assessment of the debtor. A negated result excludes this specific route only, not all other objections.

The [Supreme Court civil division interview](https://www.court.gov.cn/zixun/xiangqing/3154.html) discusses a presumption in creditor petitions. That explanation is not modeled as an operative rule here; proof, objections, and the specific application of presumptions remain outside the model. Unknown or unproven reports do not automatically establish solvency. Other routes and individual case outcomes remain outside scope.

`each_source_identity` independently fixes the source name, original edition date, article and paragraph for each of the four models. `source_texts` and `joint_objection_source_text` bind their quotations. `joint_objection_conditions` characterizes all three outputs for all objection inputs; the identities and objection facts remain externally assessed.

`combined_established_from_facts` characterizes the established combined result directly from all facts, without restricting the input domain.
