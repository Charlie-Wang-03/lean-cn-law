import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2017〕2号，2017-03-01施行；法释〔2020〕19号修正，2021-01-01施行。
修正后全文：https://www.court.gov.cn/xinshidai/xiangqing/282641.html
仅模拟各条明确规定的路径；事实与跨时适用由外部核实。 -/
namespace CnLaw.Semantics.CivilCommercial.TrademarkLaw.PriorNameAndCharacter
open CnLaw CnLaw.Organization

@[legal_model] structure NameFacts where
  claim : FactStatus
  identifies : FactStatus
  apparentPermission : FactStatus
  apparentConnection : FactStatus

@[legal_model] structure AliasFacts where
  claim : FactStatus
  reputation : FactStatus
  stableCorrespondence : FactStatus
  publicIdentifies : FactStatus

@[legal_model] structure CharacterFacts where
  claim : FactStatus
  objectIsWork : FactStatus
  claimantEntitled : FactStatus
  infringement : FactStatus

@[legal_model] structure WorkNameFacts where
  claim : FactStatus
  protectedTerm : FactStatus
  highReputation : FactStatus
  useOnRelevantGoods : FactStatus
  apparentPermission : FactStatus
  apparentConnection : FactStatus

@[legal_model] def nameRule : LegalModel (NameFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 20, "1"⟩, quotation := "当事人主张诉争商标损害其姓名权，如果相关公众认为该商标标志指代了该自然人，容易认为标记有该商标的商品系经过该自然人许可或者与该自然人存在特定联系的，人民法院应当认定该商标损害了该自然人的姓名权。" }
     methods := [.literal]
     conclusion := "符合本款条件应认定损害姓名权。"
     scopeNote := "许可和联系为公众容易形成的认识，不等于事实上的许可或联系。否定仅表示此充分路径不成立。"
     externalFacts := ["姓名权主张、公众指代以及商品的许可或特定联系的公众认识。"] },
   fun f => f.claim.and (f.identifies.and (f.apparentPermission.or f.apparentConnection))⟩

@[legal_model] def aliasRule : LegalModel (AliasFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 20, "2"⟩, quotation := "当事人以其笔名、艺名、译名等特定名称主张姓名权，该特定名称具有一定的知名度，与该自然人建立了稳定的对应关系，相关公众以其指代该自然人的，人民法院予以支持。" }
     methods := [.literal]
     conclusion := "所列条件成立时，特定名称具备作为姓名权保护对象的资格。"
     scopeNote := "此输出仅为特定名称资格，不是具体商标损害姓名权的完整主张结果；还须依第一款判断。名称种类不封闭，不增设本人主动使用。"
     externalFacts := ["特定名称主张、一定知名度、稳定对应和公众指代。"] },
   fun f => f.claim.and (f.reputation.and (f.stableCorrespondence.and f.publicIdentifies))⟩

@[legal_model] def characterRule : LegalModel (CharacterFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 22, "1"⟩, quotation := "当事人主张诉争商标损害角色形象著作权的，人民法院按照本规定第十九条进行审查。" }
     supporting := [⟨{ provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 19, "1"⟩, quotation := "当事人主张诉争商标损害其在先著作权的，人民法院应当依照著作权法等相关规定，对所主张的客体是否构成作品、当事人是否为著作权人或者其他有权主张著作权的利害关系人以及诉争商标是否构成对著作权的侵害等进行审查。" }, .relatedProvision, "转介第十九条第一款所列三个独立审查问题。"⟩]
     methods := [.literal, .systematic]
     conclusion := "角色形象著作权主张须按第十九条分别审查作品、权利主体和侵害。"
     scopeNote := "输出是三个受主张限定的待审事实状态，不是审查结果或著作权成立的判决；第十九条所列事项并非封闭。"
     externalFacts := ["角色形象著作权主张、作品客体、主体资格和侵害。"] },
   fun f => (f.claim.and f.objectIsWork, f.claim.and f.claimantEntitled, f.claim.and f.infringement)⟩

@[legal_model] def workNameRule : LegalModel (WorkNameFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 22, "2"⟩, quotation := "对于著作权保护期限内的作品，如果作品名称、作品中的角色名称等具有较高知名度，将其作为商标使用在相关商品上容易导致相关公众误认为其经过权利人的许可或者与权利人存在特定联系，当事人以此主张构成在先权益的，人民法院予以支持。" }
     methods := [.literal]
     conclusion := "保护期内作品名称或角色名称等符合本款条件时，支持相应在先权益主张。"
     scopeNote := "许可或联系是公众误认；高知名度与第二十条一定知名度分开。否定不排除其他保护路径。"
     externalFacts := ["在先权益主张、保护期、较高知名度、在相关商品上作为商标使用及公众误认许可或联系。"] },
   fun f => f.claim.and (f.protectedTerm.and (f.highReputation.and
     (f.useOnRelevantGoods.and (f.apparentPermission.or f.apparentConnection))))⟩

@[legal_model] def combined : LegalModel (NameFacts → AliasFacts → CharacterFacts → WorkNameFacts →
    FactStatus × FactStatus × (FactStatus × FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := nameRule.reading.source
     supporting := [⟨aliasRule.reading.source, .relatedProvision, "特定名称作为姓名权保护对象的资格。"⟩,
       ⟨characterRule.reading.source, .relatedProvision, "角色形象著作权审查。"⟩,
       ⟨{ provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 19, "1"⟩, quotation := "当事人主张诉争商标损害其在先著作权的，人民法院应当依照著作权法等相关规定，对所主张的客体是否构成作品、当事人是否为著作权人或者其他有权主张著作权的利害关系人以及诉争商标是否构成对著作权的侵害等进行审查。" }, .relatedProvision, "角色形象审查的三个事项。"⟩,
       ⟨workNameRule.reading.source, .relatedProvision, "作品及角色名称在先权益。"⟩]
     methods := [.literal, .systematic]
     conclusion := "依次组合姓名权损害路径、特定名称资格、角色形象三个审查事实及作品名称在先权益路径。"
     scopeNote := "各输入可涉及不同主体；特定名称资格不等于具体商标损害姓名权。未关联同一主体，不自行合并事实、不推断注册或无效。"
     externalFacts := ["分别核定四项主张及其事实；包括第十九条各审查事项。"] },
   fun n a c w => (nameRule.expected n, aliasRule.expected a, characterRule.expected c, workNameRule.expected w)⟩

 theorem combined_components (n : NameFacts) (a : AliasFacts) (c : CharacterFacts) (w : WorkNameFacts) :
    ((combined.expected n a c w).1 = .established ↔ n.claim = .established ∧ n.identifies = .established ∧ (n.apparentPermission = .established ∨ n.apparentConnection = .established)) ∧
    ((combined.expected n a c w).2.1 = .established ↔ a.claim = .established ∧ a.reputation = .established ∧ a.stableCorrespondence = .established ∧ a.publicIdentifies = .established) ∧
    ((combined.expected n a c w).2.2.1.1 = .established ↔ c.claim = .established ∧ c.objectIsWork = .established) ∧
    ((combined.expected n a c w).2.2.1.2.1 = .established ↔ c.claim = .established ∧ c.claimantEntitled = .established) ∧
    ((combined.expected n a c w).2.2.1.2.2 = .established ↔ c.claim = .established ∧ c.infringement = .established) ∧
    ((combined.expected n a c w).2.2.2 = .established ↔ w.claim = .established ∧ w.protectedTerm = .established ∧ w.highReputation = .established ∧ w.useOnRelevantGoods = .established ∧ (w.apparentPermission = .established ∨ w.apparentConnection = .established)) := by
  simp only [combined, nameRule, aliasRule, characterRule, workNameRule,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

theorem combined_exact (n : NameFacts) (a : AliasFacts) (c : CharacterFacts) (w : WorkNameFacts) :
    combined.expected n a c w =
      (n.claim.and (n.identifies.and (n.apparentPermission.or n.apparentConnection)),
       a.claim.and (a.reputation.and (a.stableCorrespondence.and a.publicIdentifies)),
       (c.claim.and c.objectIsWork, c.claim.and c.claimantEntitled, c.claim.and c.infringement),
       w.claim.and (w.protectedTerm.and (w.highReputation.and
         (w.useOnRelevantGoods.and (w.apparentPermission.or w.apparentConnection))))) := rfl

theorem name_alternatives :
    nameRule.expected ⟨.established, .established, .established, .undetermined⟩ = .established ∧
    nameRule.expected ⟨.established, .established, .undetermined, .established⟩ = .established ∧
    nameRule.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    nameRule.expected ⟨.established, .undetermined, .established, .negated⟩ = .undetermined := by decide

/-- 即使以同一主体解释两组事实，名称资格成立也不单独决定损害路径。 -/
theorem alias_qualification_not_damage :
    aliasRule.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    nameRule.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    nameRule.expected ⟨.established, .established, .undetermined, .negated⟩ = .undetermined ∧
    nameRule.expected ⟨.established, .established, .established, .negated⟩ = .established := by decide

theorem alias_and_work_boundaries :
    aliasRule.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    aliasRule.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    workNameRule.expected ⟨.established, .undetermined, .established, .established, .established, .negated⟩ = .undetermined ∧
    workNameRule.expected ⟨.established, .negated, .established, .established, .established, .negated⟩ = .negated ∧
    workNameRule.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .established ∧
    workNameRule.expected ⟨.established, .established, .established, .established, .negated, .negated⟩ = .negated := by decide

theorem character_separate :
    characterRule.expected ⟨.established, .undetermined, .established, .negated⟩ =
      (.undetermined, .established, .negated) := by decide

theorem nameRule_source_exact : nameRule.reading.source = { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 20, "1"⟩, quotation := "当事人主张诉争商标损害其姓名权，如果相关公众认为该商标标志指代了该自然人，容易认为标记有该商标的商品系经过该自然人许可或者与该自然人存在特定联系的，人民法院应当认定该商标损害了该自然人的姓名权。" } := rfl

theorem aliasRule_source_exact : aliasRule.reading.source = { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 20, "2"⟩, quotation := "当事人以其笔名、艺名、译名等特定名称主张姓名权，该特定名称具有一定的知名度，与该自然人建立了稳定的对应关系，相关公众以其指代该自然人的，人民法院予以支持。" } := rfl

theorem characterRule_source_exact : characterRule.reading.source = { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 22, "1"⟩, quotation := "当事人主张诉争商标损害角色形象著作权的，人民法院按照本规定第十九条进行审查。" } := rfl

theorem workNameRule_source_exact : workNameRule.reading.source = { provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 22, "2"⟩, quotation := "对于著作权保护期限内的作品，如果作品名称、作品中的角色名称等具有较高知名度，将其作为商标使用在相关商品上容易导致相关公众误认为其经过权利人的许可或者与权利人存在特定联系，当事人以此主张构成在先权益的，人民法院予以支持。" } := rfl

theorem combined_sources :
    combined.reading.source = nameRule.reading.source ∧
    combined.reading.supporting = [⟨aliasRule.reading.source, .relatedProvision, "特定名称作为姓名权保护对象的资格。"⟩,
      ⟨characterRule.reading.source, .relatedProvision, "角色形象著作权审查。"⟩,
      ⟨{ provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 19, "1"⟩, quotation := "当事人主张诉争商标损害其在先著作权的，人民法院应当依照著作权法等相关规定，对所主张的客体是否构成作品、当事人是否为著作权人或者其他有权主张著作权的利害关系人以及诉争商标是否构成对著作权的侵害等进行审查。" }, .relatedProvision, "角色形象审查的三个事项。"⟩,
      ⟨workNameRule.reading.source, .relatedProvision, "作品及角色名称在先权益。"⟩] := ⟨rfl, rfl⟩

theorem nameRule_mismatch :
    nameRule.reading.source.provision.article ≠ .ordinary 19 ∧
    nameRule.reading.source.provision.article ≠ .ordinary 21 ∧
    nameRule.reading.source.provision.paragraph ≠ "2" ∧
    nameRule.reading.source.provision.edition ≠ "2017-03-01" ∧
    nameRule.reading.source.provision.law ≠ .registered "cn_03_002" := by decide

theorem aliasRule_mismatch :
    aliasRule.reading.source.provision.article ≠ .ordinary 19 ∧
    aliasRule.reading.source.provision.article ≠ .ordinary 21 ∧
    aliasRule.reading.source.provision.paragraph ≠ "1" ∧
    aliasRule.reading.source.provision.edition ≠ "2017-03-01" ∧
    aliasRule.reading.source.provision.law ≠ .registered "cn_03_002" := by decide

theorem characterRule_mismatch :
    characterRule.reading.source.provision.article ≠ .ordinary 21 ∧
    characterRule.reading.source.provision.article ≠ .ordinary 23 ∧
    characterRule.reading.source.provision.paragraph ≠ "2" ∧
    characterRule.reading.source.provision.edition ≠ "2017-03-01" ∧
    characterRule.reading.source.provision.law ≠ .registered "cn_03_002" := by decide

theorem workNameRule_mismatch :
    workNameRule.reading.source.provision.article ≠ .ordinary 21 ∧
    workNameRule.reading.source.provision.article ≠ .ordinary 23 ∧
    workNameRule.reading.source.provision.paragraph ≠ "1" ∧
    workNameRule.reading.source.provision.edition ≠ "2017-03-01" ∧
    workNameRule.reading.source.provision.law ≠ .registered "cn_03_002" := by decide

theorem combined_negated (n : NameFacts) (a : AliasFacts) (c : CharacterFacts) (w : WorkNameFacts) :
    ((combined.expected n a c w).1 = .negated ↔ n.claim = .negated ∨ n.identifies = .negated ∨ (n.apparentPermission = .negated ∧ n.apparentConnection = .negated)) ∧
    ((combined.expected n a c w).2.1 = .negated ↔ a.claim = .negated ∨ a.reputation = .negated ∨ a.stableCorrespondence = .negated ∨ a.publicIdentifies = .negated) ∧
    ((combined.expected n a c w).2.2.1.1 = .negated ↔ c.claim = .negated ∨ c.objectIsWork = .negated) ∧
    ((combined.expected n a c w).2.2.1.2.1 = .negated ↔ c.claim = .negated ∨ c.claimantEntitled = .negated) ∧
    ((combined.expected n a c w).2.2.1.2.2 = .negated ↔ c.claim = .negated ∨ c.infringement = .negated) ∧
    ((combined.expected n a c w).2.2.2 = .negated ↔ w.claim = .negated ∨ w.protectedTerm = .negated ∨ w.highReputation = .negated ∨ w.useOnRelevantGoods = .negated ∨ (w.apparentPermission = .negated ∧ w.apparentConnection = .negated)) := by
  simp only [combined, nameRule, aliasRule, characterRule, workNameRule,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem character_support_exact : characterRule.reading.supporting = [⟨{ provision := ⟨.pending "trademark-authorization-administrative-2020" "最高人民法院关于审理商标授权确权行政案件若干问题的规定", "2021-01-01", 19, "1"⟩, quotation := "当事人主张诉争商标损害其在先著作权的，人民法院应当依照著作权法等相关规定，对所主张的客体是否构成作品、当事人是否为著作权人或者其他有权主张著作权的利害关系人以及诉争商标是否构成对著作权的侵害等进行审查。" }, .relatedProvision, "转介第十九条第一款所列三个独立审查问题。"⟩] := rfl

theorem combined_pending (n : NameFacts) (a : AliasFacts) (c : CharacterFacts) (w : WorkNameFacts) :
    ((combined.expected n a c w).1 = .undetermined ↔ (combined.expected n a c w).1 ≠ .established ∧ (combined.expected n a c w).1 ≠ .negated) ∧
    ((combined.expected n a c w).2.1 = .undetermined ↔ (combined.expected n a c w).2.1 ≠ .established ∧ (combined.expected n a c w).2.1 ≠ .negated) ∧
    ((combined.expected n a c w).2.2.1.1 = .undetermined ↔ (combined.expected n a c w).2.2.1.1 ≠ .established ∧ (combined.expected n a c w).2.2.1.1 ≠ .negated) ∧
    ((combined.expected n a c w).2.2.1.2.1 = .undetermined ↔ (combined.expected n a c w).2.2.1.2.1 ≠ .established ∧ (combined.expected n a c w).2.2.1.2.1 ≠ .negated) ∧
    ((combined.expected n a c w).2.2.1.2.2 = .undetermined ↔ (combined.expected n a c w).2.2.1.2.2 ≠ .established ∧ (combined.expected n a c w).2.2.1.2.2 ≠ .negated) ∧
    ((combined.expected n a c w).2.2.2 = .undetermined ↔ (combined.expected n a c w).2.2.2 ≠ .established ∧ (combined.expected n a c w).2.2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _, h _, h _⟩

end CnLaw.Semantics.CivilCommercial.TrademarkLaw.PriorNameAndCharacter
