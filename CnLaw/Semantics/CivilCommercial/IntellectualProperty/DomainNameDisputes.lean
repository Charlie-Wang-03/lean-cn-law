import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2001〕24号，按法释〔2020〕19号修正，第四、五条。恶意最终认定外部输入。 -/
namespace CnLaw.Semantics.DomainNameDisputes
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  validRight : FactStatus
  famousCopy : FactStatus
  similarMark : FactStatus
  publicConfusion : FactStatus
  noInterest : FactStatus
  noJustification : FactStatus
  adjudicatedMalice : FactStatus
  commercialFamousRegistration : FactStatus
  commercialSimilarRegistrationUse : FactStatus
  deliberateConfusion : FactStatus
  misleadingVisit : FactStatus
  highPriceOffer : FactStatus
  improperGain : FactStatus
  registered : FactStatus
  noUse : FactStatus
  noPreparation : FactStatus
  intentToBlock : FactStatus
  otherMalice : FactStatus
  priorReputation : FactStatus
  distinguishable : FactStatus
  otherNoMalice : FactStatus
  courtDeclines : FactStatus

@[legal_model] def article4 : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_domain_name_civil_interpretation" "最高人民法院关于审理涉及计算机网络域名民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 4, "1"⟩
                 quotation := "人民法院审理域名纠纷案件，对符合以下各项条件的，应当认定被告注册、使用域名等行为构成侵权或者不正当竞争：（一）原告请求保护的民事权益合法有效；（二）被告域名或其主要部分构成对原告驰名商标的复制、模仿、翻译或音译；或者与原告的注册商标、域名等相同或近似，足以造成相关公众的误认；（三）被告对该域名或其主要部分不享有权益，也无注册、使用该域名的正当理由；（四）被告对该域名的注册、使用具有恶意。" }
     methods := [.literal]
     conclusion := "四项条件均成立时应认定侵权或者不正当竞争。"
     scopeNote := "误认限定第二个标识关系分支；恶意为外部认定，此解释须法学复核。否定仅排除本条路径。"
     externalFacts := ["权益、标识、误认、被告权益及理由与恶意由外部认定。"] },
   fun f => f.validRight.and ((f.famousCopy.or (f.similarMark.and f.publicConfusion)).and
     (f.noInterest.and (f.noJustification.and f.adjudicatedMalice)))⟩

@[legal_model] def article5First : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_domain_name_civil_interpretation" "最高人民法院关于审理涉及计算机网络域名民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 5, "1"⟩
                 quotation := "被告的行为被证明具有下列情形之一的，人民法院应当认定其具有恶意：（一）为商业目的将他人驰名商标注册为域名的；（二）为商业目的注册、使用与原告的注册商标、域名等相同或近似的域名，故意造成与原告提供的产品、服务或者原告网站的混淆，误导网络用户访问其网站或其他在线站点的；（三）曾要约高价出售、出租或者以其他方式转让该域名获取不正当利益的；（四）注册域名后自己并不使用也未准备使用，而有意阻止权利人注册该域名的；（五）具有其他恶意情形的。" }
     methods := [.literal]
     conclusion := "五种情形之一获证明，应当认定恶意。"
     scopeNote := "其他恶意独立判断；未证明各项不是认定无恶意。"
     externalFacts := ["各行为、目的及其他恶意情形由外部认定。"] },
   fun f => f.commercialFamousRegistration.or
      ((f.commercialSimilarRegistrationUse.and (f.deliberateConfusion.and f.misleadingVisit)).or
      ((f.highPriceOffer.and f.improperGain).or
      ((f.registered.and (f.noUse.and (f.noPreparation.and f.intentToBlock))).or f.otherMalice)))⟩

@[legal_model] def article5Second : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc_domain_name_civil_interpretation" "最高人民法院关于审理涉及计算机网络域名民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 5, "2"⟩
                 quotation := "被告举证证明在纠纷发生前其所持有的域名已经获得一定的知名度，且能与原告的注册商标、域名等相区别，或者具有其他情形足以证明其不具有恶意的，人民法院可以不认定被告具有恶意。" }
     methods := [.literal]
     conclusion := "抗辩事实成立时法院可以不认定恶意；是否行使裁量由外部输入。"
     scopeNote := "第一分量为裁量条件，第二分量为条件与外部选择的合取，不决定与第一款的优先关系。"
     externalFacts := ["纠纷前知名度、可区别性、其他无恶意情形及法院裁量选择。"] },
   fun f => let defence := (f.priorReputation.and f.distinguishable).or f.otherNoMalice
     (defence, defence.and f.courtDeclines)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := article4.reading.source
     methods := [.literal]
     conclusion := "依次返回第四条路径、第五条第一款应认定条件、第二款裁量条件及行使选择。"
     scopeNote := "第四条恶意为独立外部认定；第五条两款并列，不强加优先关系。"
     supporting := [{ source := article5First.reading.source, role := .relatedProvision, scopeNote := "第五条第一款。" },
       { source := article5Second.reading.source, role := .relatedProvision, scopeNote := "第五条第二款。" }]
     externalFacts := ["各要件、最终恶意认定及裁量由外部核定。"] },
   fun f => (article4.expected f, article5First.expected f, (article5Second.expected f).1, (article5Second.expected f).2)⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.validRight = .established ∧
      (f.famousCopy = .established ∨ (f.similarMark = .established ∧ f.publicConfusion = .established)) ∧
      f.noInterest = .established ∧ f.noJustification = .established ∧ f.adjudicatedMalice = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.commercialFamousRegistration = .established ∨
      (f.commercialSimilarRegistrationUse = .established ∧ f.deliberateConfusion = .established ∧ f.misleadingVisit = .established) ∨
      (f.highPriceOffer = .established ∧ f.improperGain = .established) ∨
      (f.registered = .established ∧ f.noUse = .established ∧ f.noPreparation = .established ∧ f.intentToBlock = .established) ∨ f.otherMalice = .established) ∧
    ((combined.expected f).2.2.1 = .established ↔ (f.priorReputation = .established ∧ f.distinguishable = .established) ∨ f.otherNoMalice = .established) ∧
    ((combined.expected f).2.2.2 = .established ↔ ((f.priorReputation = .established ∧ f.distinguishable = .established) ∨ f.otherNoMalice = .established) ∧ f.courtDeclines = .established) := by
  simp only [combined, article4, article5First, article5Second, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, iff_self, true_and]


theorem fourth_negated (f : Facts) :
    (combined.expected f).1 = .negated ↔ f.validRight = .negated ∨
      (f.famousCopy = .negated ∧ (f.similarMark = .negated ∨ f.publicConfusion = .negated)) ∨
      f.noInterest = .negated ∨ f.noJustification = .negated ∨ f.adjudicatedMalice = .negated := by
  simp only [combined, article4, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self]

theorem fifth_negated (f : Facts) :
    ((combined.expected f).2.1 = .negated ↔ f.commercialFamousRegistration = .negated ∧
      (f.commercialSimilarRegistrationUse = .negated ∨ f.deliberateConfusion = .negated ∨ f.misleadingVisit = .negated) ∧
      (f.highPriceOffer = .negated ∨ f.improperGain = .negated) ∧
      (f.registered = .negated ∨ f.noUse = .negated ∨ f.noPreparation = .negated ∨ f.intentToBlock = .negated) ∧ f.otherMalice = .negated) ∧
    ((combined.expected f).2.2.1 = .negated ↔ (f.priorReputation = .negated ∨ f.distinguishable = .negated) ∧ f.otherNoMalice = .negated) ∧
    ((combined.expected f).2.2.2 = .negated ↔ ((f.priorReputation = .negated ∨ f.distinguishable = .negated) ∧ f.otherNoMalice = .negated) ∨ f.courtDeclines = .negated) := by
  simp only [combined, article5First, article5Second, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem pending_exhaustion (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2.1 = .undetermined ↔ (combined.expected f).2.2.1 ≠ .established ∧ (combined.expected f).2.2.1 ≠ .negated) ∧
    ((combined.expected f).2.2.2 = .undetermined ↔ (combined.expected f).2.2.2 ≠ .established ∧ (combined.expected f).2.2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _⟩

theorem source_positions :
    article4.reading.source.provision.law = .pending "spc_domain_name_civil_interpretation" "最高人民法院关于审理涉及计算机网络域名民事纠纷案件适用法律若干问题的解释" ∧
    article4.reading.source.provision.article = .ordinary 4 ∧ article4.reading.source.provision.paragraph = "1" ∧
    article5First.reading.source.provision.article = .ordinary 5 ∧ article5First.reading.source.provision.paragraph = "1" ∧
    article5Second.reading.source.provision.article = .ordinary 5 ∧ article5Second.reading.source.provision.paragraph = "2" ∧
    article4.reading.source.provision.law = article5First.reading.source.provision.law ∧
    article4.reading.source.provision.law = article5Second.reading.source.provision.law := by decide

theorem source_mismatch :
    article4.reading.source.provision.article ≠ .ordinary 5 ∧
    article5First.reading.source.provision.paragraph ≠ "2" ∧
    article5Second.reading.source.provision.paragraph ≠ "1" ∧
    article5Second.reading.source.provision.article ≠ .ordinary 4 ∧
    article4.reading.source.provision.law ≠ .registered "cn_05_016" ∧
    article4.reading.source.provision.edition = "2020-12-23" ∧
    article5First.reading.source.provision.edition = "2020-12-23" ∧
    article5Second.reading.source.provision.edition = "2020-12-23" := by decide

theorem article4_quotation_exact : article4.reading.source.quotation = "人民法院审理域名纠纷案件，对符合以下各项条件的，应当认定被告注册、使用域名等行为构成侵权或者不正当竞争：（一）原告请求保护的民事权益合法有效；（二）被告域名或其主要部分构成对原告驰名商标的复制、模仿、翻译或音译；或者与原告的注册商标、域名等相同或近似，足以造成相关公众的误认；（三）被告对该域名或其主要部分不享有权益，也无注册、使用该域名的正当理由；（四）被告对该域名的注册、使用具有恶意。" := by rfl
theorem article5First_quotation_exact : article5First.reading.source.quotation = "被告的行为被证明具有下列情形之一的，人民法院应当认定其具有恶意：（一）为商业目的将他人驰名商标注册为域名的；（二）为商业目的注册、使用与原告的注册商标、域名等相同或近似的域名，故意造成与原告提供的产品、服务或者原告网站的混淆，误导网络用户访问其网站或其他在线站点的；（三）曾要约高价出售、出租或者以其他方式转让该域名获取不正当利益的；（四）注册域名后自己并不使用也未准备使用，而有意阻止权利人注册该域名的；（五）具有其他恶意情形的。" := by rfl
theorem article5Second_quotation_exact : article5Second.reading.source.quotation = "被告举证证明在纠纷发生前其所持有的域名已经获得一定的知名度，且能与原告的注册商标、域名等相区别，或者具有其他情形足以证明其不具有恶意的，人民法院可以不认定被告具有恶意。" := by rfl

example (f : Facts) (h : f.noJustification = .negated) : (combined.expected f).1 = .negated := by
  exact (fourth_negated f).2 (Or.inr (Or.inr (Or.inr (Or.inl h))))

example (f : Facts) (h : f.otherNoMalice = .established) (c : f.courtDeclines = .established) :
    (combined.expected f).2.2.2 = .established := by
  exact (combined_established f).2.2.2.2 ⟨Or.inr h, c⟩

example (f : Facts) (a : f.priorReputation = .established) (b : f.distinguishable = .undetermined)
    (c : f.otherNoMalice = .negated) : (combined.expected f).2.2.1 = .undetermined := by
  simp [combined, article5Second, a, b, c, FactStatus.and, FactStatus.or]

example (f : Facts) (a : f.commercialFamousRegistration = .negated)
    (b : f.commercialSimilarRegistrationUse = .negated) (c : f.highPriceOffer = .established)
    (d : f.improperGain = .undetermined) (e : f.registered = .negated) (g : f.otherMalice = .negated) :
    (combined.expected f).2.1 = .undetermined := by
  simp [combined, article5First, a, b, c, d, e, g, FactStatus.and, FactStatus.or]

example (f : Facts) (a : f.commercialFamousRegistration = .established)
    (b : f.otherNoMalice = .established) (c : f.courtDeclines = .established) :
    (combined.expected f).2.1 = .established ∧ (combined.expected f).2.2.2 = .established := by
  exact ⟨(combined_established f).2.1.2 (Or.inl a),
    (combined_established f).2.2.2.2 ⟨Or.inr b, c⟩⟩

example (f : Facts) (a : f.otherNoMalice = .established) (c : f.courtDeclines = .negated) :
    (combined.expected f).2.2.1 = .established ∧ (combined.expected f).2.2.2 = .negated := by
  exact ⟨(combined_established f).2.2.1.2 (Or.inr a), (fifth_negated f).2.2.2 (Or.inr c)⟩

end CnLaw.Semantics.DomainNameDisputes
