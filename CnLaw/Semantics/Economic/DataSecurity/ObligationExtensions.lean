import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第四章 数据保护义务（补充：第 28、34、35 条）

第四章第 27、29、30、32、33、36 条见 `ProtectionAndReporting` 模块，出境路径与等级见 `TieredLiability` 模块。
本模块补齐第 28 条（新技术研发原则）、第 34 条（数据处理服务行政许可）与第 35 条（调取数据的程序义务与配合义务）。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.ObligationExtensions
open CnLaw CnLaw.Organization

/-- 第28条：数据处理与新技术研发的取向要求。 -/
@[legal_model] structure Art28NewTechnologyPrincipleOutcome where
  /-- obligationApplies -/
  obligationApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art28NewTechnologyPrinciple :
    LegalModel (FactStatus → FactStatus → FactStatus → Art28NewTechnologyPrincipleOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 28 "1" "开展数据处理活动以及研究开发数据新技术，应当有利于促进经济社会发展，增进人民福祉，符合社会公德和伦理。"
     methods := [.literal]
     conclusion := "开展数据处理活动以及研究开发数据新技术，应当有利于促进经济社会发展、增进人民福祉，符合社会公德和伦理；从事该等活动时义务成立，未有利于经济社会发展或未符合公德伦理的，违反成立。"
     scopeNote := "本条为原则性义务条款，不含直接罚则；“有利于”“增进”由外部事实合并认定，模型不细分其程度。"
     externalFacts := ["是否开展数据处理活动或研究开发数据新技术；是否有利于促进经济社会发展、增进人民福祉；是否符合社会公德和伦理。"] }, 
   fun conductsDataProcessingOrDevelopsNewTech promotesDevelopmentAndWellbeing conformsToPublicMoralsAndEthics => { obligationApplies := conductsDataProcessingOrDevelopsNewTech, violated := (conductsDataProcessingOrDevelopsNewTech).and (((promotesDevelopmentAndWellbeing).and (conformsToPublicMoralsAndEthics)).not) }⟩

theorem art28_new_technology_principle_duty_iff (a b c : FactStatus) :
    (art28NewTechnologyPrinciple.expected a b c).obligationApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art28_new_technology_principle_duty_negated_iff (a b c : FactStatus) :
    (art28NewTechnologyPrinciple.expected a b c).obligationApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art28_new_technology_principle_duty_undetermined_iff (a b c : FactStatus) :
    (art28NewTechnologyPrinciple.expected a b c).obligationApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> decide

theorem art28_new_technology_principle_violation_iff (a b c : FactStatus) :
    (art28NewTechnologyPrinciple.expected a b c).violated = .established ↔
      (a = .established ∧ ((b = .negated ∨ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art28_new_technology_principle_violation_negated_iff (a b c : FactStatus) :
    (art28NewTechnologyPrinciple.expected a b c).violated = .negated ↔
      (a = .negated ∨ ((b = .established ∧ c = .established))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art28_new_technology_principle_violation_undetermined_iff (a b c : FactStatus) :
    (art28NewTechnologyPrinciple.expected a b c).violated = .undetermined ↔
      (¬(a = .established ∧ ((b = .negated ∨ c = .negated))) ∧ ¬(a = .negated ∨ ((b = .established ∧ c = .established)))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第34条：数据处理服务的依法许可义务。 -/
@[legal_model] structure Art34AdministrativeLicensingDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art34AdministrativeLicensingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → Art34AdministrativeLicensingDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 34 "1" "法律、行政法规规定提供数据处理相关服务应当取得行政许可的，服务提供者应当依法取得许可。"
     methods := [.literal]
     conclusion := "法律、行政法规规定提供数据处理相关服务应当取得行政许可的，服务提供者应当依法取得许可；法律、行政法规有许可要求且提供相关服务时义务成立，未取得许可的违反成立。"
     scopeNote := "本条的许可要求须由法律、行政法规明定（法律保留）；本模型不判断是否存在该等规范，只核对给定前提下的义务与违反成立与否。"
     externalFacts := ["法律、行政法规是否规定提供数据处理相关服务应取得行政许可；是否提供数据处理相关服务；是否依法取得许可。"] }, 
   fun lawRequiresAdministrativeLicense providesDataProcessingServices obtainsLicense => { dutyApplies := (lawRequiresAdministrativeLicense).and (providesDataProcessingServices), violated := ((lawRequiresAdministrativeLicense).and (providesDataProcessingServices)).and ((obtainsLicense).not) }⟩

theorem art34_administrative_licensing_duty_duty_iff (a b c : FactStatus) :
    (art34AdministrativeLicensingDuty.expected a b c).dutyApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art34_administrative_licensing_duty_duty_negated_iff (a b c : FactStatus) :
    (art34AdministrativeLicensingDuty.expected a b c).dutyApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art34_administrative_licensing_duty_duty_undetermined_iff (a b c : FactStatus) :
    (art34AdministrativeLicensingDuty.expected a b c).dutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art34_administrative_licensing_duty_violation_iff (a b c : FactStatus) :
    (art34AdministrativeLicensingDuty.expected a b c).violated = .established ↔
      (a = .established ∧ b = .established ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art34_administrative_licensing_duty_violation_negated_iff (a b c : FactStatus) :
    (art34AdministrativeLicensingDuty.expected a b c).violated = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art34_administrative_licensing_duty_violation_undetermined_iff (a b c : FactStatus) :
    (art34AdministrativeLicensingDuty.expected a b c).violated = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .negated) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .established)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第35条前段：调取数据的程序义务。 -/
@[legal_model] structure Art35AccessProcedureDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art35AccessProcedureDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art35AccessProcedureDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 35 "1" "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪的需要调取数据，应当按照国家有关规定，经过严格的批准手续，依法进行，有关组织、个人应当予以配合。"
     methods := [.literal]
     conclusion := "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪的需要调取数据，应当按照国家有关规定，经过严格的批准手续，依法进行。有权机关为实现法定目的而调取数据时程序义务成立；未按国家有关规定、未经严格批准手续或未依法进行的，违反成立。"
     scopeNote := "本条程序义务的主体是公安机关、国家安全机关等有权机关；第 35 条后段的“有关组织、个人应当予以配合”另见 art35CooperationDuty 模型。"
     externalFacts := ["是否为公安机关、国家安全机关；是否因依法维护国家安全或者侦查犯罪的需要；是否在调取数据；是否按照国家有关规定；是否经过严格的批准手续；是否依法进行。"] }, 
   fun isPublicSecurityOrStateSecurityAuthority forNationalSecurityOrCriminalInvestigation collectsData compliesWithStateRegulations strictApprovalProcedure accordingToLaw => { dutyApplies := ((isPublicSecurityOrStateSecurityAuthority).and (forNationalSecurityOrCriminalInvestigation)).and (collectsData), violated := (((isPublicSecurityOrStateSecurityAuthority).and (forNationalSecurityOrCriminalInvestigation)).and (collectsData)).and ((((compliesWithStateRegulations).and (strictApprovalProcedure)).and (accordingToLaw)).not) }⟩

theorem art35_access_procedure_duty_duty_iff (a b c d e f : FactStatus) :
    (art35AccessProcedureDuty.expected a b c d e f).dutyApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art35_access_procedure_duty_duty_negated_iff (a b c d e f : FactStatus) :
    (art35AccessProcedureDuty.expected a b c d e f).dutyApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art35_access_procedure_duty_duty_undetermined_iff (a b c d e f : FactStatus) :
    (art35AccessProcedureDuty.expected a b c d e f).dutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art35_access_procedure_duty_violation_iff (a b c d e f : FactStatus) :
    (art35AccessProcedureDuty.expected a b c d e f).violated = .established ↔
      (a = .established ∧ b = .established ∧ c = .established ∧ ((d = .negated ∨ e = .negated ∨ f = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art35_access_procedure_duty_violation_negated_iff (a b c d e f : FactStatus) :
    (art35AccessProcedureDuty.expected a b c d e f).violated = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated ∨ ((d = .established ∧ e = .established ∧ f = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art35_access_procedure_duty_violation_undetermined_iff (a b c d e f : FactStatus) :
    (art35AccessProcedureDuty.expected a b c d e f).violated = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established ∧ ((d = .negated ∨ e = .negated ∨ f = .negated))) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated ∨ ((d = .established ∧ e = .established ∧ f = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide


/-! ### 第 35 条后段：配合义务的三值刻画

第 35 条只规定“有权机关依法定目的、经严格批准手续、依法调取数据”时有关组织、个人应当予以配合。
因此配合义务的三值状态为：
- 有权机关 + 法定目的 + 严格批准手续 + 依法进行 全部成立 → 配合义务成立；
- 有权机关或法定目的被否定 → 本条不产生配合义务（否定）；
- 其余情形（包括批准手续或“依法进行”被否定、或者要件未查明）→ 配合义务**未定**，
  而不是当然否定：条文没有规定要件瑕疵时相对人可以不配合。
配合义务成立后，相对人未予以配合的，违反成立。 -/

/-- 第 35 条后段配合义务的三值状态。 -/
@[legal_auxiliary "第35条配合义务三值状态辅助函数：按有权机关、法定目的、严格批准、依法进行四要件映射事实状态"]
def art35CooperationStatus (authority purpose approval lawful : FactStatus) : FactStatus :=
  if authority = .established ∧ purpose = .established ∧ approval = .established ∧ lawful = .established then
    .established
  else if authority = .negated ∨ purpose = .negated then
    .negated
  else
    .undetermined

@[legal_model] structure Art35CooperationDutyOutcome where
  /-- 有关组织、个人是否负有配合义务 -/
  cooperationDuty : FactStatus
  /-- 有关组织、个人是否违反配合义务 -/
  violated : FactStatus

@[legal_model] def art35CooperationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art35CooperationDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 35 "1" "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪的需要调取数据，应当按照国家有关规定，经过严格的批准手续，依法进行，有关组织、个人应当予以配合。"
     methods := [.literal]
     conclusion := "有权机关、法定目的、严格批准手续与依法进行四项全部成立时，有关组织、个人的配合义务成立；有权机关或法定目的被否定时，本条不产生配合义务；其余情形（含批准手续或依法要件被否定、未查明）配合义务未定。配合义务成立而相对人未予配合的，违反成立。"
     scopeNote := "本条只规定合规调取时相对人应当配合，并未规定要件欠缺时相对人可以拒绝配合或仍应配合，故要件瑕疵情形一律记为未定而非否定。"
     externalFacts := ["是否为公安机关、国家安全机关等有权机关", "是否因依法维护国家安全或者侦查犯罪的需要", "是否经过严格的批准手续", "是否依法进行", "有关组织、个人是否予以配合"] },
   fun authority purpose approval lawful cooperationGiven =>
     let duty := art35CooperationStatus authority purpose approval lawful
     { cooperationDuty := duty
       violated := duty.and cooperationGiven.not }⟩

theorem art35_cooperation_duty_iff (authority purpose approval lawful cooperationGiven : FactStatus) :
    (art35CooperationDuty.expected authority purpose approval lawful cooperationGiven).cooperationDuty = .established ↔
      authority = .established ∧ purpose = .established ∧ approval = .established ∧ lawful = .established := by
  cases authority <;> cases purpose <;> cases approval <;> cases lawful <;> cases cooperationGiven <;> decide

theorem art35_cooperation_duty_negated_iff (authority purpose approval lawful cooperationGiven : FactStatus) :
    (art35CooperationDuty.expected authority purpose approval lawful cooperationGiven).cooperationDuty = .negated ↔
      authority = .negated ∨ purpose = .negated := by
  cases authority <;> cases purpose <;> cases approval <;> cases lawful <;> cases cooperationGiven <;> decide

theorem art35_cooperation_duty_undetermined_iff (authority purpose approval lawful cooperationGiven : FactStatus) :
    (art35CooperationDuty.expected authority purpose approval lawful cooperationGiven).cooperationDuty = .undetermined ↔
      ¬(authority = .established ∧ purpose = .established ∧ approval = .established ∧ lawful = .established) ∧
      ¬(authority = .negated ∨ purpose = .negated) := by
  cases authority <;> cases purpose <;> cases approval <;> cases lawful <;> cases cooperationGiven <;> decide

theorem art35_cooperation_violation_iff (authority purpose approval lawful cooperationGiven : FactStatus) :
    (art35CooperationDuty.expected authority purpose approval lawful cooperationGiven).violated = .established ↔
      (authority = .established ∧ purpose = .established ∧ approval = .established ∧ lawful = .established) ∧
      cooperationGiven = .negated := by
  cases authority <;> cases purpose <;> cases approval <;> cases lawful <;> cases cooperationGiven <;> decide

theorem art35_cooperation_violation_negated_iff (authority purpose approval lawful cooperationGiven : FactStatus) :
    (art35CooperationDuty.expected authority purpose approval lawful cooperationGiven).violated = .negated ↔
      (authority = .negated ∨ purpose = .negated) ∨ cooperationGiven = .established := by
  cases authority <;> cases purpose <;> cases approval <;> cases lawful <;> cases cooperationGiven <;> decide

theorem art35_cooperation_violation_undetermined_iff (authority purpose approval lawful cooperationGiven : FactStatus) :
    (art35CooperationDuty.expected authority purpose approval lawful cooperationGiven).violated = .undetermined ↔
      ¬((authority = .established ∧ purpose = .established ∧ approval = .established ∧ lawful = .established) ∧
        cooperationGiven = .negated) ∧
      ¬((authority = .negated ∨ purpose = .negated) ∨ cooperationGiven = .established) := by
  cases authority <;> cases purpose <;> cases approval <;> cases lawful <;> cases cooperationGiven <;> decide


end CnLaw.Semantics.Economic.DataSecurity.ObligationExtensions
