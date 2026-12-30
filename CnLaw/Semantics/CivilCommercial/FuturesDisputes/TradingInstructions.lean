import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 最高人民法院关于审理期货纠纷案件若干问题的规定，2020年修正文本；后续效力待核。 -/
namespace CnLaw.Semantics.FuturesDisputes.TradingInstructions
open CnLaw CnLaw.Organization

@[legal_model] structure A18Facts where
  unclearAgreement : FactStatus
  cannotProveInstruction : FactStatus
  lossFromTrade : FactStatus
  ratification : FactStatus

@[legal_model] def a18 : LegalModel (A18Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 18, "1"⟩
                 quotation := "期货公司与客户签订的期货经纪合同对下达交易指令的方式未作约定或者约定不明确的，期货公司不能证明其所进行的交易是依据客户交易指令进行的，对该交易造成客户的损失，期货公司应当承担赔偿责任，客户予以追认的除外。" }
     methods := [.literal]
     conclusion := "公司赔偿责任的本条条件。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.unclearAgreement.and (f.cannotProveInstruction.and (f.lossFromTrade.and f.ratification.not))⟩

theorem a18_spec (f : A18Facts) : a18.expected f = (f.unclearAgreement.and (f.cannotProveInstruction.and (f.lossFromTrade.and f.ratification.not))) := by rfl

@[legal_model] structure A19Facts where
  nonAgentInstruction : FactStatus
  lossCaused : FactStatus
  ratification : FactStatus

@[legal_model] def a19 : LegalModel (A19Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 19, "1"⟩
                 quotation := "期货公司执行非受托人的交易指令造成客户损失，应当由期货公司承担赔偿责任，非受托人承担连带责任，客户予以追认的除外。" }
     methods := [.literal]
     conclusion := "公司赔偿及非受托人连带责任。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.nonAgentInstruction.and (f.lossCaused.and f.ratification.not)⟩

theorem a19_spec (f : A19Facts) : a19.expected f = (f.nonAgentInstruction.and (f.lossCaused.and f.ratification.not)) := by rfl

@[legal_auxiliary "第20条缺项逻辑的形式假设输入，不代表已确认的法律解释。"] structure A20AnyFacts where
  missingVariety : FactStatus
  missingQuantity : FactStatus
  missingDirection : FactStatus
  tradedWithoutRefusal : FactStatus
  lossCaused : FactStatus
  ratification : FactStatus

/-- 形式假设对照，不代表已建立的法律解释或责任结论。 -/
@[legal_auxiliary "仅比较缺项逻辑的形式假设，法律解释待复核。"] def a20Any (f : A20AnyFacts) : FactStatus :=
  (f.missingVariety.or (f.missingQuantity.or f.missingDirection)).and (f.tradedWithoutRefusal.and (f.lossCaused.and f.ratification.not))

@[legal_auxiliary "第20条缺项形式假设的逻辑性质，未确认法律解释，不构成法律判断。"]
theorem a20Any_spec (f : A20AnyFacts) : a20Any f = ((f.missingVariety.or (f.missingQuantity.or f.missingDirection)).and (f.tradedWithoutRefusal.and (f.lossCaused.and f.ratification.not))) := by rfl

@[legal_auxiliary "第20条缺项逻辑的形式假设输入，不代表已确认的法律解释。"] structure A20AllFacts where
  missingVariety : FactStatus
  missingQuantity : FactStatus
  missingDirection : FactStatus
  tradedWithoutRefusal : FactStatus
  lossCaused : FactStatus
  ratification : FactStatus

/-- 形式假设对照，不代表已建立的法律解释或责任结论。 -/
@[legal_auxiliary "仅比较缺项逻辑的形式假设，法律解释待复核。"] def a20All (f : A20AllFacts) : FactStatus :=
  (f.missingVariety.and (f.missingQuantity.and f.missingDirection)).and (f.tradedWithoutRefusal.and (f.lossCaused.and f.ratification.not))

@[legal_auxiliary "第20条缺项形式假设的逻辑性质，未确认法律解释，不构成法律判断。"]
theorem a20All_spec (f : A20AllFacts) : a20All f = ((f.missingVariety.and (f.missingQuantity.and f.missingDirection)).and (f.tradedWithoutRefusal.and (f.lossCaused.and f.ratification.not))) := by rfl

@[legal_model] structure A21DurationFacts where
  quantityClear : FactStatus
  directionClear : FactStatus
  missingDuration : FactStatus

@[legal_model] def a21Duration : LegalModel (A21DurationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 21, "1"⟩
                 quotation := "客户下达的交易指令数量和买卖方向明确，没有有效期限的，应当视为当日有效；没有成交价格的，应当视为按市价交易；没有开平仓方向的，应当视为开仓交易。" }
     methods := [.literal]
     conclusion := "视为当日有效。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.quantityClear.and (f.directionClear.and f.missingDuration)⟩

theorem a21Duration_spec (f : A21DurationFacts) : a21Duration.expected f = (f.quantityClear.and (f.directionClear.and f.missingDuration)) := by rfl

@[legal_model] structure A21PriceFacts where
  quantityClear : FactStatus
  directionClear : FactStatus
  missingPrice : FactStatus

@[legal_model] def a21Price : LegalModel (A21PriceFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 21, "1"⟩
                 quotation := "客户下达的交易指令数量和买卖方向明确，没有有效期限的，应当视为当日有效；没有成交价格的，应当视为按市价交易；没有开平仓方向的，应当视为开仓交易。" }
     methods := [.literal]
     conclusion := "视为市价交易。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.quantityClear.and (f.directionClear.and f.missingPrice)⟩

theorem a21Price_spec (f : A21PriceFacts) : a21Price.expected f = (f.quantityClear.and (f.directionClear.and f.missingPrice)) := by rfl

@[legal_model] structure A21OpeningFacts where
  quantityClear : FactStatus
  directionClear : FactStatus
  missingOpenClose : FactStatus

@[legal_model] def a21Opening : LegalModel (A21OpeningFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 21, "1"⟩
                 quotation := "客户下达的交易指令数量和买卖方向明确，没有有效期限的，应当视为当日有效；没有成交价格的，应当视为按市价交易；没有开平仓方向的，应当视为开仓交易。" }
     methods := [.literal]
     conclusion := "视为开仓交易。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.quantityClear.and (f.directionClear.and f.missingOpenClose)⟩

theorem a21Opening_spec (f : A21OpeningFacts) : a21Opening.expected f = (f.quantityClear.and (f.directionClear.and f.missingOpenClose)) := by rfl

@[legal_model] structure A22ExcessFacts where
  wrongExecution : FactStatus
  recognition : FactStatus
  excessQuantity : FactStatus

@[legal_model] def a22Excess : LegalModel (A22ExcessFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩
                 quotation := "期货公司错误执行客户交易指令，除客户认可的以外，交易的后果由期货公司承担，并按下列方式分别处理：\n（一）交易数量发生错误的，多于指令数量的部分由期货公司承担，少于指令数量的部分，由期货公司补足或者赔偿直接损失；\n（二）交易价格超出客户指令价位范围的，交易差价损失或者交易结果由期货公司承担。" }
     methods := [.literal]
     conclusion := "超出数量部分由公司承担。"
     scopeNote := "完整条文含总句及第（一）、（二）项，选区见引文。事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.wrongExecution.and (f.recognition.not.and f.excessQuantity)⟩

theorem a22Excess_spec (f : A22ExcessFacts) : a22Excess.expected f = (f.wrongExecution.and (f.recognition.not.and f.excessQuantity)) := by rfl

@[legal_model] structure A22ShortfallFacts where
  wrongExecution : FactStatus
  recognition : FactStatus
  shortQuantity : FactStatus

@[legal_model] def a22Shortfall : LegalModel (A22ShortfallFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩
                 quotation := "期货公司错误执行客户交易指令，除客户认可的以外，交易的后果由期货公司承担，并按下列方式分别处理：\n（一）交易数量发生错误的，多于指令数量的部分由期货公司承担，少于指令数量的部分，由期货公司补足或者赔偿直接损失；\n（二）交易价格超出客户指令价位范围的，交易差价损失或者交易结果由期货公司承担。" }
     methods := [.literal]
     conclusion := "不足部分补足或者赔偿直接损失。"
     scopeNote := "完整条文含总句及第（一）、（二）项，选区见引文。事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.wrongExecution.and (f.recognition.not.and f.shortQuantity)⟩

theorem a22Shortfall_spec (f : A22ShortfallFacts) : a22Shortfall.expected f = (f.wrongExecution.and (f.recognition.not.and f.shortQuantity)) := by rfl

@[legal_model] structure A22PriceFacts where
  wrongExecution : FactStatus
  recognition : FactStatus
  outsidePriceRange : FactStatus

@[legal_model] def a22Price : LegalModel (A22PriceFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩
                 quotation := "期货公司错误执行客户交易指令，除客户认可的以外，交易的后果由期货公司承担，并按下列方式分别处理：\n（一）交易数量发生错误的，多于指令数量的部分由期货公司承担，少于指令数量的部分，由期货公司补足或者赔偿直接损失；\n（二）交易价格超出客户指令价位范围的，交易差价损失或者交易结果由期货公司承担。" }
     methods := [.literal]
     conclusion := "差价损失或者交易结果由公司承担。"
     scopeNote := "完整条文含总句及第（一）、（二）项，选区见引文。事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.wrongExecution.and (f.recognition.not.and f.outsidePriceRange)⟩

theorem a22Price_spec (f : A22PriceFacts) : a22Price.expected f = (f.wrongExecution.and (f.recognition.not.and f.outsidePriceRange)) := by rfl

@[legal_model] structure A23DelayFacts where
  improperDelay : FactStatus
  lossCaused : FactStatus

@[legal_model] def a23Delay : LegalModel (A23DelayFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 23, "1"⟩
                 quotation := "期货公司不当延误执行客户交易指令给客户造成损失的，应当承担赔偿责任，但由于市场原因致客户交易指令未能全部或者部分成交的，期货公司不承担责任。" }
     methods := [.literal]
     conclusion := "仅检验第23条前段的不当延误与损失因果条件。"
     scopeNote := "本项不输出赔偿结论。须另查市场原因但书与损失归属。两项同时成立或待核时不得自动裁断。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.improperDelay.and f.lossCaused⟩

theorem a23Delay_spec (f : A23DelayFacts) : a23Delay.expected f = (f.improperDelay.and f.lossCaused) := by rfl

@[legal_model] structure A23MarketFacts where
  marketCausedNonexecution : FactStatus

@[legal_model] def a23Market : LegalModel (A23MarketFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 23, "1"⟩
                 quotation := "期货公司不当延误执行客户交易指令给客户造成损失的，应当承担赔偿责任，但由于市场原因致客户交易指令未能全部或者部分成交的，期货公司不承担责任。" }
     methods := [.literal]
     conclusion := "市场原因致未成交的责任例外。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.marketCausedNonexecution⟩

theorem a23Market_spec (f : A23MarketFacts) : a23Market.expected f = (f.marketCausedNonexecution) := by rfl

@[legal_model] structure A54Facts where
  unauthorizedInClientName : FactStatus
  nonRatificationOfResult : FactStatus
  lossCaused : FactStatus

@[legal_model] def a54 : LegalModel (A54Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 54, "1"⟩
                 quotation := "期货公司擅自以客户的名义进行交易，客户对交易结果不予追认的，所造成的损失由期货公司承担。" }
     methods := [.literal]
     conclusion := "公司承担损失。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.unauthorizedInClientName.and (f.nonRatificationOfResult.and f.lossCaused)⟩

theorem a54_spec (f : A54Facts) : a54.expected f = (f.unauthorizedInClientName.and (f.nonRatificationOfResult.and f.lossCaused)) := by rfl

@[legal_model] structure A56ComparisonFacts where
  varietyMatches : FactStatus
  directionMatches : FactStatus
  priceMatches : FactStatus
  timeMatches : FactStatus
  contraryProof : FactStatus

@[legal_model] def a56Comparison : LegalModel (A56ComparisonFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 56, "2"⟩
                 quotation := "确认期货公司是否将客户下达的交易指令入市交易，应当以期货交易所的交易记录、期货公司通知的交易结算结果与客户交易指令记录中的品种、买卖方向是否一致，价格、交易时间是否相符为标准，指令交易数量可以作为参考。但客户有相反证据证明其交易指令未入市交易的除外。" }
     methods := [.literal]
     conclusion := "比对标准满足且反证例外未成立。"
     scopeNote := "事实与证据由外部认定；本规则否定不代表其他法律后果否定。2020年修正，后续效力待核。"
     externalFacts := ["交易、证据、因果及客户意思表示分别由外部认定。"] },
   fun f => f.varietyMatches.and (f.directionMatches.and (f.priceMatches.and (f.timeMatches.and f.contraryProof.not)))⟩

theorem a56Comparison_spec (f : A56ComparisonFacts) : a56Comparison.expected f = (f.varietyMatches.and (f.directionMatches.and (f.priceMatches.and (f.timeMatches.and f.contraryProof.not)))) := by rfl


@[legal_model] def a56Burden : LegalModel FactStatus :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 56, "1"⟩
                 quotation := "期货公司应当对客户的交易指令是否入市交易承担举证责任。" }
     methods := [.literal]
     conclusion := "期货公司承担是否入市交易的举证责任。"
     scopeNote := "举证责任不等同于证明失败或者未入市。"
     externalFacts := [] }, .established⟩

theorem a18_established_iff (f : A18Facts) :
    a18.expected f = .established ↔ f.unclearAgreement = .established ∧ f.cannotProveInstruction = .established ∧ f.lossFromTrade = .established ∧ f.ratification = .negated := by
  simp only [a18, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem a19_established_iff (f : A19Facts) :
    a19.expected f = .established ↔ f.nonAgentInstruction = .established ∧ f.lossCaused = .established ∧ f.ratification = .negated := by
  simp only [a19, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

@[legal_auxiliary "第20条缺项形式假设的逻辑性质，未确认法律解释，不构成法律判断。"]
theorem a20Any_established_iff (f : A20AnyFacts) :
    a20Any f = .established ↔ (f.missingVariety = .established ∨ f.missingQuantity = .established ∨ f.missingDirection = .established) ∧ f.tradedWithoutRefusal = .established ∧ f.lossCaused = .established ∧ f.ratification = .negated := by
  simp only [a20Any, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

@[legal_auxiliary "第20条缺项形式假设的逻辑性质，未确认法律解释，不构成法律判断。"]
theorem a20All_established_iff (f : A20AllFacts) :
    a20All f = .established ↔ f.missingVariety = .established ∧ f.missingQuantity = .established ∧ f.missingDirection = .established ∧ f.tradedWithoutRefusal = .established ∧ f.lossCaused = .established ∧ f.ratification = .negated := by
  simp only [a20All, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

/-- 同一事实下两个形式假设给出不同结果；此定理不判断法律解释。 -/
@[legal_auxiliary "第20条缺项形式假设的逻辑性质，未确认法律解释，不构成法律判断。"]
theorem a20_hypothetical_divergence :
    a20Any ⟨.negated, .established, .negated, .established, .established, .negated⟩ = .established ∧
    a20All ⟨.negated, .established, .negated, .established, .established, .negated⟩ = .negated := by
  constructor <;> rfl

theorem a21Duration_established_iff (f : A21DurationFacts) :
    a21Duration.expected f = .established ↔ f.quantityClear = .established ∧ f.directionClear = .established ∧ f.missingDuration = .established := by
  simp only [a21Duration, FactStatus.and_eq_established_iff]

theorem a21Price_established_iff (f : A21PriceFacts) :
    a21Price.expected f = .established ↔ f.quantityClear = .established ∧ f.directionClear = .established ∧ f.missingPrice = .established := by
  simp only [a21Price, FactStatus.and_eq_established_iff]

theorem a21Opening_established_iff (f : A21OpeningFacts) :
    a21Opening.expected f = .established ↔ f.quantityClear = .established ∧ f.directionClear = .established ∧ f.missingOpenClose = .established := by
  simp only [a21Opening, FactStatus.and_eq_established_iff]

theorem a22Excess_established_iff (f : A22ExcessFacts) :
    a22Excess.expected f = .established ↔ f.wrongExecution = .established ∧ f.recognition = .negated ∧ f.excessQuantity = .established := by
  simp only [a22Excess, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem a22Shortfall_established_iff (f : A22ShortfallFacts) :
    a22Shortfall.expected f = .established ↔ f.wrongExecution = .established ∧ f.recognition = .negated ∧ f.shortQuantity = .established := by
  simp only [a22Shortfall, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem a22Price_established_iff (f : A22PriceFacts) :
    a22Price.expected f = .established ↔ f.wrongExecution = .established ∧ f.recognition = .negated ∧ f.outsidePriceRange = .established := by
  simp only [a22Price, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem a23Delay_established_iff (f : A23DelayFacts) :
    a23Delay.expected f = .established ↔ f.improperDelay = .established ∧ f.lossCaused = .established := by
  simp only [a23Delay, FactStatus.and_eq_established_iff]

theorem a23Market_established_iff (f : A23MarketFacts) :
    a23Market.expected f = .established ↔ f.marketCausedNonexecution = .established := by
  rfl

theorem a54_established_iff (f : A54Facts) :
    a54.expected f = .established ↔ f.unauthorizedInClientName = .established ∧ f.nonRatificationOfResult = .established ∧ f.lossCaused = .established := by
  simp only [a54, FactStatus.and_eq_established_iff]

theorem a56Comparison_established_iff (f : A56ComparisonFacts) :
    a56Comparison.expected f = .established ↔ f.varietyMatches = .established ∧ f.directionMatches = .established ∧ f.priceMatches = .established ∧ f.timeMatches = .established ∧ f.contraryProof = .negated := by
  simp only [a56Comparison, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

@[legal_model] structure A22GeneralFacts where
  wrongExecution : FactStatus
  recognition : FactStatus

@[legal_model] def a22General : LegalModel (A22GeneralFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩
                 quotation := "期货公司错误执行客户交易指令，除客户认可的以外，交易的后果由期货公司承担，并按下列方式分别处理：\n（一）交易数量发生错误的，多于指令数量的部分由期货公司承担，少于指令数量的部分，由期货公司补足或者赔偿直接损失；\n（二）交易价格超出客户指令价位范围的，交易差价损失或者交易结果由期货公司承担。" }
     methods := [.literal]
     conclusion := "错误执行的交易后果由公司承担。"
     scopeNote := "完整条文含总句及第（一）、（二）项，选区见引文。客户认可及错误执行须由外部认定。"
     externalFacts := ["错误执行和认可"] },
   fun f => f.wrongExecution.and f.recognition.not⟩

theorem a22General_established_iff (f : A22GeneralFacts) :
    a22General.expected f = .established ↔
      f.wrongExecution = .established ∧ f.recognition = .negated := by
  simp only [a22General, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

/-! 否定与待核的分界。触发条件的否定不等于相反的实体法律结论。 -/
@[legal_auxiliary "由正反充要条件刻画待核分支"]
theorem remaining_status (s : FactStatus) (yes no : Prop)
    (hy : s = .established ↔ yes) (hn : s = .negated ↔ no) :
    s = .undetermined ↔ ¬ yes ∧ ¬ no := by
  rw [← hy, ← hn]
  cases s <;> decide

theorem a56Burden_spec : a56Burden.expected = .established := by rfl

theorem a18_negated_iff (f : A18Facts) :
    a18.expected f = .negated ↔
      f.unclearAgreement = .negated ∨ f.cannotProveInstruction = .negated ∨ f.lossFromTrade = .negated ∨ f.ratification = .established := by
  simp only [a18_spec, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a18_undetermined_iff (f : A18Facts) :
    a18.expected f = .undetermined ↔
      ¬ (f.unclearAgreement = .established ∧ f.cannotProveInstruction = .established ∧ f.lossFromTrade = .established ∧ f.ratification = .negated) ∧
      ¬ (f.unclearAgreement = .negated ∨ f.cannotProveInstruction = .negated ∨ f.lossFromTrade = .negated ∨ f.ratification = .established) :=
  remaining_status _ _ _ (a18_established_iff f) (a18_negated_iff f)

theorem a19_negated_iff (f : A19Facts) :
    a19.expected f = .negated ↔
      f.nonAgentInstruction = .negated ∨ f.lossCaused = .negated ∨ f.ratification = .established := by
  simp only [a19_spec, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a19_undetermined_iff (f : A19Facts) :
    a19.expected f = .undetermined ↔
      ¬ (f.nonAgentInstruction = .established ∧ f.lossCaused = .established ∧ f.ratification = .negated) ∧
      ¬ (f.nonAgentInstruction = .negated ∨ f.lossCaused = .negated ∨ f.ratification = .established) :=
  remaining_status _ _ _ (a19_established_iff f) (a19_negated_iff f)

@[legal_auxiliary "第20条缺项假设的逻辑性质，不确定真实适用口径。"]
theorem a20Any_negated_iff (f : A20AnyFacts) :
    a20Any f = .negated ↔
      (f.missingVariety = .negated ∧ f.missingQuantity = .negated ∧ f.missingDirection = .negated) ∨ f.tradedWithoutRefusal = .negated ∨ f.lossCaused = .negated ∨ f.ratification = .established := by
  simp only [a20Any_spec, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

@[legal_auxiliary "第20条缺项假设的逻辑性质，不确定真实适用口径。"]
theorem a20Any_undetermined_iff (f : A20AnyFacts) :
    a20Any f = .undetermined ↔
      ¬ ((f.missingVariety = .established ∨ f.missingQuantity = .established ∨ f.missingDirection = .established) ∧ f.tradedWithoutRefusal = .established ∧ f.lossCaused = .established ∧ f.ratification = .negated) ∧
      ¬ ((f.missingVariety = .negated ∧ f.missingQuantity = .negated ∧ f.missingDirection = .negated) ∨ f.tradedWithoutRefusal = .negated ∨ f.lossCaused = .negated ∨ f.ratification = .established) :=
  remaining_status _ _ _ (a20Any_established_iff f) (a20Any_negated_iff f)

@[legal_auxiliary "第20条缺项假设的逻辑性质，不确定真实适用口径。"]
theorem a20All_negated_iff (f : A20AllFacts) :
    a20All f = .negated ↔
      f.missingVariety = .negated ∨ f.missingQuantity = .negated ∨ f.missingDirection = .negated ∨ f.tradedWithoutRefusal = .negated ∨ f.lossCaused = .negated ∨ f.ratification = .established := by
  simp only [a20All_spec, FactStatus.and_eq_negated_iff, or_assoc, FactStatus.not_eq_negated_iff]

@[legal_auxiliary "第20条缺项假设的逻辑性质，不确定真实适用口径。"]
theorem a20All_undetermined_iff (f : A20AllFacts) :
    a20All f = .undetermined ↔
      ¬ (f.missingVariety = .established ∧ f.missingQuantity = .established ∧ f.missingDirection = .established ∧ f.tradedWithoutRefusal = .established ∧ f.lossCaused = .established ∧ f.ratification = .negated) ∧
      ¬ (f.missingVariety = .negated ∨ f.missingQuantity = .negated ∨ f.missingDirection = .negated ∨ f.tradedWithoutRefusal = .negated ∨ f.lossCaused = .negated ∨ f.ratification = .established) :=
  remaining_status _ _ _ (a20All_established_iff f) (a20All_negated_iff f)

theorem a21Duration_negated_iff (f : A21DurationFacts) :
    a21Duration.expected f = .negated ↔
      f.quantityClear = .negated ∨ f.directionClear = .negated ∨ f.missingDuration = .negated := by
  simp only [a21Duration_spec, FactStatus.and_eq_negated_iff]

theorem a21Duration_undetermined_iff (f : A21DurationFacts) :
    a21Duration.expected f = .undetermined ↔
      ¬ (f.quantityClear = .established ∧ f.directionClear = .established ∧ f.missingDuration = .established) ∧
      ¬ (f.quantityClear = .negated ∨ f.directionClear = .negated ∨ f.missingDuration = .negated) :=
  remaining_status _ _ _ (a21Duration_established_iff f) (a21Duration_negated_iff f)

theorem a21Price_negated_iff (f : A21PriceFacts) :
    a21Price.expected f = .negated ↔
      f.quantityClear = .negated ∨ f.directionClear = .negated ∨ f.missingPrice = .negated := by
  simp only [a21Price_spec, FactStatus.and_eq_negated_iff]

theorem a21Price_undetermined_iff (f : A21PriceFacts) :
    a21Price.expected f = .undetermined ↔
      ¬ (f.quantityClear = .established ∧ f.directionClear = .established ∧ f.missingPrice = .established) ∧
      ¬ (f.quantityClear = .negated ∨ f.directionClear = .negated ∨ f.missingPrice = .negated) :=
  remaining_status _ _ _ (a21Price_established_iff f) (a21Price_negated_iff f)

theorem a21Opening_negated_iff (f : A21OpeningFacts) :
    a21Opening.expected f = .negated ↔
      f.quantityClear = .negated ∨ f.directionClear = .negated ∨ f.missingOpenClose = .negated := by
  simp only [a21Opening_spec, FactStatus.and_eq_negated_iff]

theorem a21Opening_undetermined_iff (f : A21OpeningFacts) :
    a21Opening.expected f = .undetermined ↔
      ¬ (f.quantityClear = .established ∧ f.directionClear = .established ∧ f.missingOpenClose = .established) ∧
      ¬ (f.quantityClear = .negated ∨ f.directionClear = .negated ∨ f.missingOpenClose = .negated) :=
  remaining_status _ _ _ (a21Opening_established_iff f) (a21Opening_negated_iff f)

theorem a22General_negated_iff (f : A22GeneralFacts) :
    a22General.expected f = .negated ↔
      f.wrongExecution = .negated ∨ f.recognition = .established := by
  simp only [a22General, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a22General_undetermined_iff (f : A22GeneralFacts) :
    a22General.expected f = .undetermined ↔
      ¬ (f.wrongExecution = .established ∧ f.recognition = .negated) ∧
      ¬ (f.wrongExecution = .negated ∨ f.recognition = .established) :=
  remaining_status _ _ _ (a22General_established_iff f) (a22General_negated_iff f)

theorem a22Excess_negated_iff (f : A22ExcessFacts) :
    a22Excess.expected f = .negated ↔
      f.wrongExecution = .negated ∨ f.recognition = .established ∨ f.excessQuantity = .negated := by
  simp only [a22Excess_spec, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a22Excess_undetermined_iff (f : A22ExcessFacts) :
    a22Excess.expected f = .undetermined ↔
      ¬ (f.wrongExecution = .established ∧ f.recognition = .negated ∧ f.excessQuantity = .established) ∧
      ¬ (f.wrongExecution = .negated ∨ f.recognition = .established ∨ f.excessQuantity = .negated) :=
  remaining_status _ _ _ (a22Excess_established_iff f) (a22Excess_negated_iff f)

theorem a22Shortfall_negated_iff (f : A22ShortfallFacts) :
    a22Shortfall.expected f = .negated ↔
      f.wrongExecution = .negated ∨ f.recognition = .established ∨ f.shortQuantity = .negated := by
  simp only [a22Shortfall_spec, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a22Shortfall_undetermined_iff (f : A22ShortfallFacts) :
    a22Shortfall.expected f = .undetermined ↔
      ¬ (f.wrongExecution = .established ∧ f.recognition = .negated ∧ f.shortQuantity = .established) ∧
      ¬ (f.wrongExecution = .negated ∨ f.recognition = .established ∨ f.shortQuantity = .negated) :=
  remaining_status _ _ _ (a22Shortfall_established_iff f) (a22Shortfall_negated_iff f)

theorem a22Price_negated_iff (f : A22PriceFacts) :
    a22Price.expected f = .negated ↔
      f.wrongExecution = .negated ∨ f.recognition = .established ∨ f.outsidePriceRange = .negated := by
  simp only [a22Price_spec, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a22Price_undetermined_iff (f : A22PriceFacts) :
    a22Price.expected f = .undetermined ↔
      ¬ (f.wrongExecution = .established ∧ f.recognition = .negated ∧ f.outsidePriceRange = .established) ∧
      ¬ (f.wrongExecution = .negated ∨ f.recognition = .established ∨ f.outsidePriceRange = .negated) :=
  remaining_status _ _ _ (a22Price_established_iff f) (a22Price_negated_iff f)

theorem a23Delay_negated_iff (f : A23DelayFacts) :
    a23Delay.expected f = .negated ↔
      f.improperDelay = .negated ∨ f.lossCaused = .negated := by
  simp only [a23Delay_spec, FactStatus.and_eq_negated_iff]

theorem a23Delay_undetermined_iff (f : A23DelayFacts) :
    a23Delay.expected f = .undetermined ↔
      ¬ (f.improperDelay = .established ∧ f.lossCaused = .established) ∧
      ¬ (f.improperDelay = .negated ∨ f.lossCaused = .negated) :=
  remaining_status _ _ _ (a23Delay_established_iff f) (a23Delay_negated_iff f)

/-- 第23条前段的事实齐备时，市场原因一项仍须独立查明。 -/
theorem a23_market_independent (market : FactStatus) :
    (a23Delay.expected ⟨.established, .established⟩, a23Market.expected ⟨market⟩) =
      (.established, market) := by rfl

/-- 两个局部条件可以同时成立，故不能把第一分量直接读成最终赔偿结论。 -/
theorem a23_concurrent_conditions (d : A23DelayFacts) (m : A23MarketFacts) :
    (a23Delay.expected d, a23Market.expected m) = (.established, .established) ↔
      d.improperDelay = .established ∧ d.lossCaused = .established ∧
        m.marketCausedNonexecution = .established := by
  simp only [Prod.mk.injEq, a23Delay_established_iff, a23Market_established_iff, and_assoc]

example : (a23Delay.expected ⟨.established, .established⟩, a23Market.expected ⟨.established⟩) =
    (.established, .established) := a23_market_independent _
example : (a23Delay.expected ⟨.established, .established⟩, a23Market.expected ⟨.negated⟩) =
    (.established, .negated) := a23_market_independent _
example : (a23Delay.expected ⟨.established, .established⟩, a23Market.expected ⟨.undetermined⟩) =
    (.established, .undetermined) := a23_market_independent _

theorem a23Market_negated_iff (f : A23MarketFacts) :
    a23Market.expected f = .negated ↔
      f.marketCausedNonexecution = .negated := by
  rfl

theorem a23Market_undetermined_iff (f : A23MarketFacts) :
    a23Market.expected f = .undetermined ↔
      ¬ (f.marketCausedNonexecution = .established) ∧
      ¬ (f.marketCausedNonexecution = .negated) :=
  remaining_status _ _ _ (a23Market_established_iff f) (a23Market_negated_iff f)

theorem a54_negated_iff (f : A54Facts) :
    a54.expected f = .negated ↔
      f.unauthorizedInClientName = .negated ∨ f.nonRatificationOfResult = .negated ∨ f.lossCaused = .negated := by
  simp only [a54_spec, FactStatus.and_eq_negated_iff]

theorem a54_undetermined_iff (f : A54Facts) :
    a54.expected f = .undetermined ↔
      ¬ (f.unauthorizedInClientName = .established ∧ f.nonRatificationOfResult = .established ∧ f.lossCaused = .established) ∧
      ¬ (f.unauthorizedInClientName = .negated ∨ f.nonRatificationOfResult = .negated ∨ f.lossCaused = .negated) :=
  remaining_status _ _ _ (a54_established_iff f) (a54_negated_iff f)

theorem a56Comparison_negated_iff (f : A56ComparisonFacts) :
    a56Comparison.expected f = .negated ↔
      f.varietyMatches = .negated ∨ f.directionMatches = .negated ∨ f.priceMatches = .negated ∨ f.timeMatches = .negated ∨ f.contraryProof = .established := by
  simp only [a56Comparison_spec, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem a56Comparison_undetermined_iff (f : A56ComparisonFacts) :
    a56Comparison.expected f = .undetermined ↔
      ¬ (f.varietyMatches = .established ∧ f.directionMatches = .established ∧ f.priceMatches = .established ∧ f.timeMatches = .established ∧ f.contraryProof = .negated) ∧
      ¬ (f.varietyMatches = .negated ∨ f.directionMatches = .negated ∨ f.priceMatches = .negated ∨ f.timeMatches = .negated ∨ f.contraryProof = .established) :=
  remaining_status _ _ _ (a56Comparison_established_iff f) (a56Comparison_negated_iff f)

example : a18.expected ⟨.established, .established, .established, .established⟩ = .negated := by rfl
example : a56Comparison.expected ⟨.established, .established, .established, .established, .established⟩ = .negated := by rfl
example : a21Price.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by rfl


/-- 法源定位与结论标签各自固定；不替代对事实输出的证明或法源登记。 -/
theorem a18_source_position :
    a18.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 18, "1"⟩ := by rfl

theorem a18_conclusion_label :
    a18.reading.conclusion = "公司赔偿责任的本条条件。" := by rfl

theorem a19_source_position :
    a19.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 19, "1"⟩ := by rfl

theorem a19_conclusion_label :
    a19.reading.conclusion = "公司赔偿及非受托人连带责任。" := by rfl

theorem a21Duration_source_position :
    a21Duration.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 21, "1"⟩ := by rfl

theorem a21Duration_conclusion_label :
    a21Duration.reading.conclusion = "视为当日有效。" := by rfl

theorem a21Price_source_position :
    a21Price.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 21, "1"⟩ := by rfl

theorem a21Price_conclusion_label :
    a21Price.reading.conclusion = "视为市价交易。" := by rfl

theorem a21Opening_source_position :
    a21Opening.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 21, "1"⟩ := by rfl

theorem a21Opening_conclusion_label :
    a21Opening.reading.conclusion = "视为开仓交易。" := by rfl

theorem a22Excess_source_position :
    a22Excess.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩ := by rfl

theorem a22Excess_conclusion_label :
    a22Excess.reading.conclusion = "超出数量部分由公司承担。" := by rfl

theorem a22Shortfall_source_position :
    a22Shortfall.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩ := by rfl

theorem a22Shortfall_conclusion_label :
    a22Shortfall.reading.conclusion = "不足部分补足或者赔偿直接损失。" := by rfl

theorem a22Price_source_position :
    a22Price.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩ := by rfl

theorem a22Price_conclusion_label :
    a22Price.reading.conclusion = "差价损失或者交易结果由公司承担。" := by rfl

theorem a22General_source_position :
    a22General.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 22, "1"⟩ := by rfl

theorem a22General_conclusion_label :
    a22General.reading.conclusion = "错误执行的交易后果由公司承担。" := by rfl

theorem a23Delay_source_position :
    a23Delay.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 23, "1"⟩ := by rfl

theorem a23Delay_conclusion_label :
    a23Delay.reading.conclusion = "仅检验第23条前段的不当延误与损失因果条件。" := by rfl

theorem a23Market_source_position :
    a23Market.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 23, "1"⟩ := by rfl

theorem a23Market_conclusion_label :
    a23Market.reading.conclusion = "市场原因致未成交的责任例外。" := by rfl

theorem a54_source_position :
    a54.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 54, "1"⟩ := by rfl

theorem a54_conclusion_label :
    a54.reading.conclusion = "公司承担损失。" := by rfl

theorem a56Comparison_source_position :
    a56Comparison.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 56, "2"⟩ := by rfl

theorem a56Comparison_conclusion_label :
    a56Comparison.reading.conclusion = "比对标准满足且反证例外未成立。" := by rfl

theorem a56Burden_source_position :
    a56Burden.reading.source.provision =
      ⟨.pending "spc_futures_disputes_2003" "最高人民法院关于审理期货纠纷案件若干问题的规定", "2020-12-23", .ordinary 56, "1"⟩ := by rfl

theorem a56Burden_conclusion_label :
    a56Burden.reading.conclusion = "期货公司承担是否入市交易的举证责任。" := by rfl

end CnLaw.Semantics.FuturesDisputes.TradingInstructions
