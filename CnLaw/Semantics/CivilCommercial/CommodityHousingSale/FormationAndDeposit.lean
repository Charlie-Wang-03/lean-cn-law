import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2003〕7号，依法释〔2020〕17号修正；修正决定自2021-01-01施行。
版别键为修正决定通过日，并非个案适用时间判定。 -/
namespace CnLaw.Semantics.CivilCommercial.CommodityHousingSale.FormationAndDeposit
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  presaleContract : FactStatus
  unlicensedAtContract : FactStatus
  licenseBeforeSuit : FactStatus
  agreement : FactStatus
  mainTerms : FactStatus
  priceReceivedAsAgreed : FactStatus
  subscriptionDepositReceived : FactStatus
  contractNotConcluded : FactStatus
  unilateralCause : FactStatus
  neitherAtFaultCause : FactStatus

@[legal_model] def licenseRule : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "commodity-housing-sale-interpretation" "最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释", "2020-12-23", 2, "1"⟩
                 quotation := "出卖人未取得商品房预售许可证明，与买受人订立的商品房预售合同，应当认定无效，但是在起诉前取得商品房预售许可证明的，可以认定有效。" }
     methods := [.literal]
     conclusion := "无证订约未在起诉前取得许可应认定无效；起诉前取得许可可以认定有效。"
     scopeNote := "可认定有效是裁量，不是必然有效；不评价行政责任。"
     externalFacts := ["预售合同、订约时许可及起诉前取得许可。"] },
   fun f => let s := f.presaleContract.and f.unlicensedAtContract
            (s.and f.licenseBeforeSuit.not, s.and f.licenseBeforeSuit)⟩

@[legal_model] def depositRule : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "commodity-housing-sale-interpretation" "最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释", "2020-12-23", 4, "1"⟩
                 quotation := "出卖人通过认购、订购、预订等方式向买受人收受定金作为订立商品房买卖合同担保的，如果因当事人一方原因未能订立商品房买卖合同，应当按照法律关于定金的规定处理；因不可归责于当事人双方的事由，导致商品房买卖合同未能订立的，出卖人应当将定金返还买受人。" }
     methods := [.literal]
     conclusion := "一方原因依定金规定处理；双方不可归责原因应返还。"
     scopeNote := "只处理订约定金；转介定金规范，不直接计算没收或双倍。"
     externalFacts := ["定金收受及用途、同一本约未订立及原因。"] },
   fun f => let s := f.subscriptionDepositReceived.and f.contractNotConcluded
            (s.and f.unilateralCause, s.and f.neitherAtFaultCause)⟩

@[legal_source] def salesTermsSource : LawSource.SourceText :=
  { provision := ⟨.pending "commodity-housing-sales-administration-measures" "商品房销售管理办法", "2001-06-01", 16, "2"⟩
    quotation := "商品房买卖合同应当明确以下主要内容：（一）当事人名称或者姓名和住所；（二）商品房基本状况；（三）商品房的销售方式；（四）商品房价款的确定方式及总价款、付款方式、付款时间；（五）交付使用条件及日期；（六）装饰、设备标准承诺；（七）供水、供电、供热、燃气、通讯、道路、绿化等配套基础设施和公共设施的交付承诺和有关权益、责任；（八）公共配套建筑的产权归属；（九）面积差异的处理方式；（十）办理产权登记有关事宜；（十一）解决争议的方法；（十二）违约责任；（十三）双方约定的其他事项。" }

@[legal_model] def formationRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "commodity-housing-sale-interpretation" "最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释", "2020-12-23", 5, "1"⟩
                 quotation := "商品房的认购、订购、预订等协议具备《商品房销售管理办法》第十六条规定的商品房买卖合同的主要内容，并且出卖人已经按照约定收受购房款的，该协议应当认定为商品房买卖合同。" }
     methods := [.literal]
     conclusion := "符合两项条件的认购等协议应认定为商品房买卖合同。"
     scopeNote := "不足以适用本条不等于合同不成立；主要内容须结合规章和个案认定。"
     supporting := [{ source := salesTermsSource, role := .relatedProvision, scopeNote := "第十六条第二款及各项为主要内容的参照，不机械断言每一项是司法解释的必要条件。" }]
     externalFacts := ["协议性质、主要内容及按约收受购房款。"] },
   fun f => f.agreement.and (f.mainTerms.and f.priceReceivedAsAgreed)⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := licenseRule.reading.source
     methods := [.literal]
     conclusion := "依次给出许可的无效与可认有效、定金转介与返还、协议认定本约。"
     scopeNote := "均针对同一协议；输出是规则触发状态，成立与生效相区分。"
     supporting := [{ source := depositRule.reading.source, role := .relatedProvision, scopeNote := "第4条的完整定金规则。" },
       { source := formationRule.reading.source, role := .relatedProvision, scopeNote := "第5条的完整协议认定规则。" },
       { source := salesTermsSource, role := .relatedProvision, scopeNote := "第16条第二款及各项，供第5条主要内容认定参考。" }]
     assumptions := ["输入涉及同一协议及同一本约；未订立状态由事实认定，不从第5条条件未证实推得。"]
     externalFacts := ["合同和款项性质、许可时间与未订约原因。"] },
   fun f => (licenseRule.expected f, depositRule.expected f, formationRule.expected f)⟩

 theorem components (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.presaleContract = .established ∧ f.unlicensedAtContract = .established ∧ f.licenseBeforeSuit = .negated) ∧
    ((combined.expected f).1.2 = .established ↔ f.presaleContract = .established ∧ f.unlicensedAtContract = .established ∧ f.licenseBeforeSuit = .established) ∧
    ((combined.expected f).2.1.1 = .established ↔ f.subscriptionDepositReceived = .established ∧ f.contractNotConcluded = .established ∧ f.unilateralCause = .established) ∧
    ((combined.expected f).2.1.2 = .established ↔ f.subscriptionDepositReceived = .established ∧ f.contractNotConcluded = .established ∧ f.neitherAtFaultCause = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.agreement = .established ∧ f.mainTerms = .established ∧ f.priceReceivedAsAgreed = .established) := by
  simp only [combined, licenseRule, depositRule, formationRule, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem components_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.presaleContract = .negated ∨ f.unlicensedAtContract = .negated ∨ f.licenseBeforeSuit = .established) ∧
    ((combined.expected f).1.2 = .negated ↔ f.presaleContract = .negated ∨ f.unlicensedAtContract = .negated ∨ f.licenseBeforeSuit = .negated) ∧
    ((combined.expected f).2.1.1 = .negated ↔ f.subscriptionDepositReceived = .negated ∨ f.contractNotConcluded = .negated ∨ f.unilateralCause = .negated) ∧
    ((combined.expected f).2.1.2 = .negated ↔ f.subscriptionDepositReceived = .negated ∨ f.contractNotConcluded = .negated ∨ f.neitherAtFaultCause = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.agreement = .negated ∨ f.mainTerms = .negated ∨ f.priceReceivedAsAgreed = .negated) := by
  simp only [combined, licenseRule, depositRule, formationRule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

theorem components_undetermined (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1.1 = .undetermined ↔ (combined.expected f).2.1.1 ≠ .established ∧ (combined.expected f).2.1.1 ≠ .negated) ∧
    ((combined.expected f).2.1.2 = .undetermined ↔ (combined.expected f).2.1.2 ≠ .established ∧ (combined.expected f).2.1.2 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _, h _⟩

/-- 同一协议：法律认定本约成立与事实认定未订立不可同时成立，是显式一致性假设。 -/
theorem same_contract_excludes_refund (f : Facts)
    (coherent : (combined.expected f).2.2 = .established → f.contractNotConcluded = .negated)
    (formed : (combined.expected f).2.2 = .established) :
    (combined.expected f).2.1.2 = .negated := by
  have h := coherent formed
  simp [combined, depositRule, h, FactStatus.and_negated, FactStatus.negated_and]

theorem source_locations :
    licenseRule.reading.source.provision = ⟨.pending "commodity-housing-sale-interpretation" "最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释", "2020-12-23", 2, "1"⟩ ∧
    depositRule.reading.source.provision = ⟨.pending "commodity-housing-sale-interpretation" "最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释", "2020-12-23", 4, "1"⟩ ∧
    formationRule.reading.source.provision = ⟨.pending "commodity-housing-sale-interpretation" "最高人民法院关于审理商品房买卖合同纠纷案件适用法律若干问题的解释", "2020-12-23", 5, "1"⟩ ∧
    salesTermsSource.provision = ⟨.pending "commodity-housing-sales-administration-measures" "商品房销售管理办法", "2001-06-01", 16, "2"⟩ := by decide

theorem licenseRule_quotation : licenseRule.reading.source.quotation = "出卖人未取得商品房预售许可证明，与买受人订立的商品房预售合同，应当认定无效，但是在起诉前取得商品房预售许可证明的，可以认定有效。" := rfl

theorem depositRule_quotation : depositRule.reading.source.quotation = "出卖人通过认购、订购、预订等方式向买受人收受定金作为订立商品房买卖合同担保的，如果因当事人一方原因未能订立商品房买卖合同，应当按照法律关于定金的规定处理；因不可归责于当事人双方的事由，导致商品房买卖合同未能订立的，出卖人应当将定金返还买受人。" := rfl

theorem salesTermsSource_quotation :
    formationRule.reading.supporting = [{ source := salesTermsSource, role := .relatedProvision, scopeNote := "第十六条第二款及各项为主要内容的参照，不机械断言每一项是司法解释的必要条件。" }] ∧
    salesTermsSource.quotation = "商品房买卖合同应当明确以下主要内容：（一）当事人名称或者姓名和住所；（二）商品房基本状况；（三）商品房的销售方式；（四）商品房价款的确定方式及总价款、付款方式、付款时间；（五）交付使用条件及日期；（六）装饰、设备标准承诺；（七）供水、供电、供热、燃气、通讯、道路、绿化等配套基础设施和公共设施的交付承诺和有关权益、责任；（八）公共配套建筑的产权归属；（九）面积差异的处理方式；（十）办理产权登记有关事宜；（十一）解决争议的方法；（十二）违约责任；（十三）双方约定的其他事项。" := by constructor <;> rfl

theorem formationRule_quotation : formationRule.reading.source.quotation = "商品房的认购、订购、预订等协议具备《商品房销售管理办法》第十六条规定的商品房买卖合同的主要内容，并且出卖人已经按照约定收受购房款的，该协议应当认定为商品房买卖合同。" := rfl

theorem source_mismatch_license :
    licenseRule.reading.source.provision.article ≠ 3 ∧ licenseRule.reading.source.provision.paragraph ≠ "2" ∧ licenseRule.reading.source.provision.edition ≠ "2003-06-01" ∧ licenseRule.reading.source.provision.law ≠ .registered "cn_04_021" := by decide

theorem source_mismatch_deposit :
    depositRule.reading.source.provision.article ≠ 5 ∧ depositRule.reading.source.provision.paragraph ≠ "2" ∧ depositRule.reading.source.provision.edition ≠ "2003-06-01" ∧ depositRule.reading.source.provision.law ≠ .registered "cn_04_021" := by decide

theorem source_mismatch_formation :
    formationRule.reading.source.provision.article ≠ 6 ∧ formationRule.reading.source.provision.paragraph ≠ "2" ∧ formationRule.reading.source.provision.edition ≠ "2003-06-01" ∧ formationRule.reading.source.provision.law ≠ .registered "cn_04_021" := by decide

theorem source_mismatch_terms :
    formationRule.reading.supporting = [{ source := salesTermsSource, role := .relatedProvision, scopeNote := "第十六条第二款及各项为主要内容的参照，不机械断言每一项是司法解释的必要条件。" }] ∧
    salesTermsSource.provision.article ≠ 15 ∧ salesTermsSource.provision.paragraph ≠ "1" ∧ salesTermsSource.provision.edition ≠ "2020-12-23" ∧ salesTermsSource.provision.law ≠ .registered "cn_04_021" := by
  constructor
  · rfl
  · decide

example : licenseRule.expected ⟨.established,.established,.undetermined,.established,.established,.established,.established,.negated,.negated,.negated⟩ = (.undetermined,.undetermined) := by decide
example : licenseRule.expected ⟨.established,.established,.established,.established,.established,.established,.established,.negated,.negated,.negated⟩ = (.negated,.established) := by decide
example : depositRule.expected ⟨.negated,.negated,.negated,.established,.negated,.negated,.established,.established,.negated,.established⟩ = (.negated,.established) := by decide
example : depositRule.expected ⟨.negated,.negated,.negated,.established,.negated,.negated,.established,.established,.established,.undetermined⟩ = (.established,.undetermined) := by decide
example : formationRule.expected ⟨.negated,.negated,.negated,.established,.undetermined,.established,.negated,.undetermined,.undetermined,.undetermined⟩ = .undetermined := by decide

end CnLaw.Semantics.CivilCommercial.CommodityHousingSale.FormationAndDeposit
