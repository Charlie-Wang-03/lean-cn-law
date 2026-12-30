# Counter-security after invalidity of a security contract

Module `CnLaw.Semantics.CivilCommercial.Property.CounterSecurityLiability`, namespace `CnLaw.Semantics.SecurityGuarantee.CounterSecurity`. This is a candidate for review, not a complete automated projection of the interpretation.

[The Supreme People's Court interpretation on the Civil Code security system](https://www.court.gov.cn/zixun/xiangqing/282721.html), Fa Shi [2020] No. 28, adopted 25 December 2020 and effective 1 January 2021, article 19(1), concerns a guarantor who has paid compensation requesting counter-security liability under the agreement within the amount paid. Paragraph 2 refers an invalid counter-security contract to article 17 and rejects invalidity claimed solely because the original security contract is invalid. The model binds the original text of article 17(1) and (2) as supporting provisions. `civil_code_security_interp` identifies the existing interpretation corpus; it is not a national-law registration or a claim of complete NormVerify coverage.

`rule` returns three findings in order. They concern the contractual claim, referral to article 17 for invalid counter-security, and rejection of invalidity asserted solely on the basis of original invalidity. The first two require opposite states of `counterInvalid`. Unresolved validity is never treated as established validity. A negative result excludes only the ground tested. It does not establish defeat of the claim or validity of the contract. The compensation paid, amount requested and terms of the agreement for the same payment must be established separately. Amounts are in fen.

The first output requires a valid counter-security contract as an additional modeling assumption. Paragraph 1 does not expressly state this condition. The second output follows the reading that invalid counter-security itself triggers the referral, without first requiring original invalidity, compensation paid or a contractual claim under paragraph 1. Whether paragraph 2 is limited to the circumstances in paragraph 1 remains open to legal review. The third output rejects only the specified ground and does not establish validity.

| Provision and boundary | What is checked | Proof |
| --- | --- | --- |
| Article 19, both paragraphs | The proofs specify when each of the three findings is established. If a finding is neither established nor negated, the result is undetermined. | `established_spec`, `pending_spec` |
| Paragraph 1, amount claimed | With the other conditions met, a request equal to the compensation paid is within the limit. Only a larger request exceeds it. | `within_some`, `outside_some` |
| Paragraph 1, effect of a failed requirement | If any requirement fails, the result for the contractual claim remains negated even if an amount is missing or other facts are unclear. The theorem also specifies when each finding under paragraph 2 is negated. | `negated_spec` |
| Paragraph 1, general test | For the contractual claim, the result is undetermined if and only if no requirement has failed and at least one remains unresolved. | `request_pending_inputs` |
| Paragraph 1, missing amounts | If all other requirements are met and the amount paid, the amount requested or both are missing, the result is undetermined. | `missing_amount_pending` |
| Sources for articles 19 and 17 | The corpus key, edition, article and paragraph for article 19(1), then the same identifiers in order for articles 19(2), 17(1) and 17(2). | `source_identity`, `supporting_source_identities` |

Proofs about source identifiers cannot replace textual comparison and legal review.

## How is compensation capped when counter-security is invalid?

`counterInquiry` retains all three article 19 results and adds the article 17 branch and the cap on the counter-security provider’s compensation. If invalidity is ruled out, the referral is negated. If validity remains unresolved, the referral is undetermined. Neither case supplies a cap or sets it to zero.

After referral, `counterBasis` handles confirmed third-party counter-security only. Establish separately which claim the counter-security secures, who the creditor, debtor and counter-security provider are, whether the underlying contract is valid, who was at fault and what amount the debtor cannot pay. All parties and the underlying contract in the table refer to this relationship. Invalidity of the original security does not establish invalidity of this underlying contract. Fault or inability to pay under the original security cannot stand in for findings in the counter-security relationship.

Suppose the original guarantor paid CNY 90 in compensation and requests CNY 60 under the agreement. The independently established unsatisfied amount under the counter-security is CNY 70.01. Referral under paragraph 2 can apply even if the contractual claim under paragraph 1 fails. The table gives article 17 ceilings only. It does not determine an award.

| Underlying contract for counter-security | Fault in this relationship | Calculation | Cap |
| --- | --- | --- | --- |
| Valid | Both creditor and counter-security provider at fault | Half the unsatisfied amount | CNY 35.00 |
| Valid | Only the counter-security provider at fault | Full unsatisfied amount | CNY 70.01 |
| Valid | Only the creditor at fault | No liability for compensation | CNY 0 |
| Invalid and caused invalidity of counter-security | Counter-security provider without fault | No liability for compensation | CNY 0 |
| Invalid and caused invalidity of counter-security | Counter-security provider at fault | One third of the unsatisfied amount | CNY 23.33 |

For a valid underlying contract, one of the first three fault combinations must be established. Neither party at fault or either party’s fault unresolved leaves the branch unselected. For an invalid contract, its invalidity must have caused the counter-security to be invalid. Once that link is established, only the provider’s fault matters in the last two rows. Unresolved creditor fault does not prevent calculation. A record asserting both validity and invalidity causing the failure of counter-security calls for review. A valid contract with the causation entry unresolved still follows the first three rows. No selected branch means the five cases do not yield a result on these inputs. It does not establish an exemption.

The inquiry reuses the article 17 function `capFen`. For one half and one third, it takes the greatest whole number of fen within the cap. At 2 fen, the one-third cap is zero whole fen. The selected branch still distinguishes this from no liability. Either no-liability branch yields zero even when the unsatisfied amount is missing. The other three branches remain selected but the cap is unresolved without an amount. Settlement of fractional remainders is outside the model.

| Proof | Scope |
| --- | --- |
| `counter_referral_text`, `counter_sources`, `counter_referral` | Shared article 19(2) text, sources, the original three outputs and absence of a cap for negated or unresolved referral. |
| `counter_branch_conditions` | Necessary and sufficient conditions for each of the five branches and for no selection. |
| `counter_ceiling_conditions`, `counter_known_amount` | Values and missing results, reuse of the existing calculation and the bound by the unsatisfied amount. |
| `counter_independent`, `counter_examples` | Holding counter-security validity and the separate facts fixed, original payments and requests cannot change the branch or cap. Examples cover zero, rounding and unresolved inputs. |

Validity, temporal applicability, other defenses and final liability require separate assessment. Where criminal and civil matters overlap, check articles 21 and 24 of [Fa Shi [2026] No. 19](https://www.court.gov.cn/fabu/xiangqing/512441.html) separately. The table cannot replace those special rules.
