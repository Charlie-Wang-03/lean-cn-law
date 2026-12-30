import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.TrademarkLicenseStanding
open CnLaw CnLaw.Organization
@[legal_source] def article3 : LawSource.SourceText where
  provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2021-01-01", .ordinary 3, "1"⟩
  quotation := "商标法第四十三条规定的商标使用许可包括以下三类：\n（一）独占使用许可，是指商标注册人在约定的期间、地域和以约定的方式，将该注册商标仅许可一个被许可人使用，商标注册人依约定不得使用该注册商标；\n（二）排他使用许可，是指商标注册人在约定的期间、地域和以约定的方式，将该注册商标仅许可一个被许可人使用，商标注册人依约定可以使用该注册商标但不得另行许可他人使用该注册商标；\n（三）普通使用许可，是指商标注册人在约定的期间、地域和以约定的方式，许可他人使用其注册商标，并可自行使用该注册商标和许可他人使用其注册商标。"
@[legal_source] def article4p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2021-01-01", .ordinary 4, "1"⟩
  quotation := "商标法第六十条第一款规定的利害关系人，包括注册商标使用许可合同的被许可人、注册商标财产权利的合法继承人等。"
@[legal_source] def article4p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2021-01-01", .ordinary 4, "2"⟩
  quotation := "在发生注册商标专用权被侵害时，独占使用许可合同的被许可人可以向人民法院提起诉讼；排他使用许可合同的被许可人可以和商标注册人共同起诉，也可以在商标注册人不起诉的情况下，自行提起诉讼；普通使用许可合同的被许可人经商标注册人明确授权，可以提起诉讼。"
@[legal_model] structure Facts where
  scope : FactStatus
  licensed : FactStatus
  onlyOne : FactStatus
  ownerMayUse : FactStatus
  ownerMayLicenseOthers : FactStatus
  infringement : FactStatus
  ownerDoesNotSue : FactStatus
  expressAuthorization : FactStatus
-- Agreement facts are all scoped to the same mark, period, territory and manner.
-- This is a data-consistency signal, not a decision on the contract's validity.
@[legal_auxiliary "识别同一范围的两个约定命题直接冲突"]
def agreementConflict (f : Facts) : Bool :=
  f.onlyOne == .established && f.ownerMayLicenseOthers == .established

@[legal_model] def classification : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := article3, methods := [.literal], conclusion := "分别判断独占、排他及普通许可结构。", scopeNote := "同一注册商标与约定期间、地域、方式由外部认定；约定冲突时待核。", externalFacts := ["许可及约定条件"] },
   fun f => if agreementConflict f then (.undetermined, .undetermined, .undetermined) else
     (f.scope.and (f.licensed.and (f.onlyOne.and (f.ownerMayUse.not.and f.ownerMayLicenseOthers.not))),
      f.scope.and (f.licensed.and (f.onlyOne.and (f.ownerMayUse.and f.ownerMayLicenseOthers.not))),
      f.scope.and (f.licensed.and (f.onlyOne.not.and (f.ownerMayUse.and f.ownerMayLicenseOthers))))⟩
@[legal_model] def paths : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := article4p2, methods := [.literal], conclusion := "独占起诉、排他共同起诉、排他自行起诉、普通许可授权起诉。", scopeNote := "仅判断本条路径；否定不排除其他诉权。", supporting := [{ source := article3, role := .relatedProvision, scopeNote := "许可分类" }, { source := article4p1, role := .relatedProvision, scopeNote := "利害关系人开放列举" }], externalFacts := ["侵权、许可约定、注册人不起诉及明确授权"] },
   fun f => let c := classification.expected f
     (f.infringement.and c.1, f.infringement.and c.2.1, f.infringement.and (c.2.1.and f.ownerDoesNotSue), f.infringement.and (c.2.2.and f.expressAuthorization))⟩

theorem article3_exact :
    classification.reading.source.provision.law = .pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释" ∧
    classification.reading.source.provision.edition = "2021-01-01" ∧ classification.reading.source.provision.article = .ordinary 3 ∧ classification.reading.source.provision.paragraph = "1" ∧
    classification.reading.source.quotation = "商标法第四十三条规定的商标使用许可包括以下三类：\n（一）独占使用许可，是指商标注册人在约定的期间、地域和以约定的方式，将该注册商标仅许可一个被许可人使用，商标注册人依约定不得使用该注册商标；\n（二）排他使用许可，是指商标注册人在约定的期间、地域和以约定的方式，将该注册商标仅许可一个被许可人使用，商标注册人依约定可以使用该注册商标但不得另行许可他人使用该注册商标；\n（三）普通使用许可，是指商标注册人在约定的期间、地域和以约定的方式，许可他人使用其注册商标，并可自行使用该注册商标和许可他人使用其注册商标。" := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article4p1_exact :
    paths.reading.supporting = [{ source := article3, role := .relatedProvision, scopeNote := "许可分类" }, { source := article4p1, role := .relatedProvision, scopeNote := "利害关系人开放列举" }] ∧
    article4p1.provision.law = .pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释" ∧
    article4p1.provision.edition = "2021-01-01" ∧ article4p1.provision.article = .ordinary 4 ∧ article4p1.provision.paragraph = "1" ∧
    article4p1.quotation = "商标法第六十条第一款规定的利害关系人，包括注册商标使用许可合同的被许可人、注册商标财产权利的合法继承人等。" := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem article4p2_exact :
    paths.reading.source.provision.law = .pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释" ∧
    paths.reading.source.provision.edition = "2021-01-01" ∧ paths.reading.source.provision.article = .ordinary 4 ∧ paths.reading.source.provision.paragraph = "2" ∧
    paths.reading.source.quotation = "在发生注册商标专用权被侵害时，独占使用许可合同的被许可人可以向人民法院提起诉讼；排他使用许可合同的被许可人可以和商标注册人共同起诉，也可以在商标注册人不起诉的情况下，自行提起诉讼；普通使用许可合同的被许可人经商标注册人明确授权，可以提起诉讼。" := ⟨rfl, rfl, rfl, rfl, rfl⟩

@[legal_auxiliary "以肯定及否定条件列示三态规格"]
def specified (yes no : Prop) [Decidable yes] [Decidable no] : FactStatus :=
  if yes then .established else if no then .negated else .undetermined

@[legal_auxiliary "按各许可约定列示独立三态规格"]
def classificationSpec1 (f : Facts) : FactStatus :=
  if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .established ∧ f.ownerMayUse = .negated ∧ f.ownerMayLicenseOthers = .negated) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .negated ∨ f.ownerMayUse = .established ∨ f.ownerMayLicenseOthers = .established)

theorem classification_spec1 (f : Facts) : (classification.expected f).1 = classificationSpec1 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> rfl

@[legal_auxiliary "按各许可约定列示独立三态规格"]
def classificationSpec2 (f : Facts) : FactStatus :=
  if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .established ∧ f.ownerMayUse = .established ∧ f.ownerMayLicenseOthers = .negated) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .negated ∨ f.ownerMayUse = .negated ∨ f.ownerMayLicenseOthers = .established)

theorem classification_spec2 (f : Facts) : (classification.expected f).2.1 = classificationSpec2 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> rfl

@[legal_auxiliary "按各许可约定列示独立三态规格"]
def classificationSpec3 (f : Facts) : FactStatus :=
  if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .negated ∧ f.ownerMayUse = .established ∧ f.ownerMayLicenseOthers = .established) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .established ∨ f.ownerMayUse = .negated ∨ f.ownerMayLicenseOthers = .negated)

theorem classification_spec3 (f : Facts) : (classification.expected f).2.2 = classificationSpec3 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> rfl

@[legal_auxiliary "起诉路径独立三态规格，冲突时保留已知否定"]
def pathsSpec1 (f : Facts) : FactStatus :=
  if f.infringement = .negated then .negated
  else if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .established ∧ f.ownerMayUse = .negated ∧ f.ownerMayLicenseOthers = .negated ∧ f.infringement = .established) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .negated ∨ f.ownerMayUse = .established ∨ f.ownerMayLicenseOthers = .established ∨ f.infringement = .negated)

theorem paths_spec1 (f : Facts) : (paths.expected f).1 = pathsSpec1 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> cases infringement <;> rfl

@[legal_auxiliary "起诉路径独立三态规格，冲突时保留已知否定"]
def pathsSpec2 (f : Facts) : FactStatus :=
  if f.infringement = .negated then .negated
  else if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .established ∧ f.ownerMayUse = .established ∧ f.ownerMayLicenseOthers = .negated ∧ f.infringement = .established) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .negated ∨ f.ownerMayUse = .negated ∨ f.ownerMayLicenseOthers = .established ∨ f.infringement = .negated)

theorem paths_spec2 (f : Facts) : (paths.expected f).2.1 = pathsSpec2 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> cases infringement <;> rfl

@[legal_auxiliary "起诉路径独立三态规格，冲突时保留已知否定"]
def pathsSpec3 (f : Facts) : FactStatus :=
  if f.infringement = .negated ∨ f.ownerDoesNotSue = .negated then .negated
  else if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .established ∧ f.ownerMayUse = .established ∧ f.ownerMayLicenseOthers = .negated ∧ f.infringement = .established ∧ f.ownerDoesNotSue = .established) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .negated ∨ f.ownerMayUse = .negated ∨ f.ownerMayLicenseOthers = .established ∨ f.infringement = .negated ∨ f.ownerDoesNotSue = .negated)

theorem paths_spec3 (f : Facts) : (paths.expected f).2.2.1 = pathsSpec3 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> cases infringement <;> cases ownerDoesNotSue <;> rfl

@[legal_auxiliary "起诉路径独立三态规格，冲突时保留已知否定"]
def pathsSpec4 (f : Facts) : FactStatus :=
  if f.infringement = .negated ∨ f.expressAuthorization = .negated then .negated
  else if f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established then .undetermined
  else specified (f.scope = .established ∧ f.licensed = .established ∧ f.onlyOne = .negated ∧ f.ownerMayUse = .established ∧ f.ownerMayLicenseOthers = .established ∧ f.infringement = .established ∧ f.expressAuthorization = .established) (f.scope = .negated ∨ f.licensed = .negated ∨ f.onlyOne = .established ∨ f.ownerMayUse = .negated ∨ f.ownerMayLicenseOthers = .negated ∨ f.infringement = .negated ∨ f.expressAuthorization = .negated)

theorem paths_spec4 (f : Facts) : (paths.expected f).2.2.2 = pathsSpec4 f := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases scope <;> cases licensed <;> cases onlyOne <;> cases ownerMayUse <;> cases ownerMayLicenseOthers <;> cases infringement <;> cases expressAuthorization <;> rfl

theorem agreement_conflict_iff (f : Facts) : agreementConflict f = true ↔
    f.onlyOne = .established ∧ f.ownerMayLicenseOthers = .established := by
  cases f with
  | mk scope licensed onlyOne ownerMayUse ownerMayLicenseOthers infringement ownerDoesNotSue expressAuthorization =>
    cases onlyOne <;> cases ownerMayLicenseOthers <;> simp [agreementConflict]

theorem conflict_classification (f : Facts) (h : agreementConflict f = true) :
    classification.expected f = (.undetermined, .undetermined, .undetermined) := by
  simp [classification, h]

theorem conflict_paths (f : Facts) (h : agreementConflict f = true)
    (hi : f.infringement = .established) (hs : f.ownerDoesNotSue = .established)
    (ha : f.expressAuthorization = .established) :
    paths.expected f = (.undetermined, .undetermined, .undetermined, .undetermined) := by
  simp [paths, classification, h, hi, hs, ha, FactStatus.and]

example : classification.expected ⟨.established, .established, .established, .negated, .established, .established, .established, .established⟩ = (.undetermined, .undetermined, .undetermined) := by decide
example : (classification.expected ⟨.established, .established, .undetermined, .established, .established, .established, .established, .established⟩).2.2 = .undetermined := by decide
example : paths.expected ⟨.established, .established, .established, .established, .negated, .established, .undetermined, .undetermined⟩ = (.negated, .established, .undetermined, .negated) := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .negated, .undetermined, .undetermined⟩).2.2.1 = .negated := by decide
example : (classification.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩).1 = .established := by decide
example : (classification.expected ⟨.negated, .established, .established, .negated, .negated, .established, .established, .established⟩).1 = .negated := by decide
example : (classification.expected ⟨.undetermined, .established, .established, .negated, .negated, .established, .established, .established⟩).1 = .undetermined := by decide
example : (classification.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established⟩).2.1 = .established := by decide
example : (classification.expected ⟨.negated, .established, .established, .established, .negated, .established, .established, .established⟩).2.1 = .negated := by decide
example : (classification.expected ⟨.undetermined, .established, .established, .established, .negated, .established, .established, .established⟩).2.1 = .undetermined := by decide
example : (classification.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established⟩).2.2 = .established := by decide
example : (classification.expected ⟨.negated, .established, .negated, .established, .established, .established, .established, .established⟩).2.2 = .negated := by decide
example : (classification.expected ⟨.undetermined, .established, .negated, .established, .established, .established, .established, .established⟩).2.2 = .undetermined := by decide
example : (paths.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩).1 = .established := by decide
example : (paths.expected ⟨.established, .established, .established, .negated, .negated, .negated, .established, .established⟩).1 = .negated := by decide
example : (paths.expected ⟨.established, .established, .established, .negated, .negated, .undetermined, .established, .established⟩).1 = .undetermined := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established⟩).2.1 = .established := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .negated, .established, .established⟩).2.1 = .negated := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .undetermined, .established, .established⟩).2.1 = .undetermined := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established⟩).2.2.1 = .established := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .negated, .established, .established⟩).2.2.1 = .negated := by decide
example : (paths.expected ⟨.established, .established, .established, .established, .negated, .undetermined, .established, .established⟩).2.2.1 = .undetermined := by decide
example : (paths.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established⟩).2.2.2 = .established := by decide
example : (paths.expected ⟨.established, .established, .negated, .established, .established, .negated, .established, .established⟩).2.2.2 = .negated := by decide
example : (paths.expected ⟨.established, .established, .negated, .established, .established, .undetermined, .established, .established⟩).2.2.2 = .undetermined := by decide
-- Competing literal reading is an exploratory comparator, not the public rule
-- and not a determination that this reading is legally authoritative.
@[legal_auxiliary "普通许可条文直读比较：不额外要求独立查明仅许可一人之否定"]
def ordinaryLiteralCandidate (f : Facts) : FactStatus :=
  f.scope.and (f.licensed.and (f.ownerMayUse.and f.ownerMayLicenseOthers))

theorem ordinary_interpretations_disagree :
    let f : Facts := ⟨.established, .established, .undetermined, .established,
      .established, .established, .established, .established⟩
    ordinaryLiteralCandidate f = .established ∧
    (classification.expected f).2.2 = .undetermined ∧
    (f.infringement.and ((ordinaryLiteralCandidate f).and f.expressAuthorization)) = .established ∧
    (paths.expected f).2.2.2 = .undetermined := by decide

end CnLaw.Semantics.TrademarkLicenseStanding
