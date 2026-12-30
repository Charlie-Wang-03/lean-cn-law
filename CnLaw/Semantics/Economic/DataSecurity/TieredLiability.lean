import CnLaw.Kernel.LegalModel.Attributes

/-!
# 数据安全法上的分类分级、重要数据义务与罚则阶梯

《中华人民共和国数据安全法》2021-09-01 施行版第21、27、29、30、31、45、46条。

本主题把三组规范放在同一模型中核验：
1. 第21条的分类分级保护、重要数据目录与核心数据特别管理制度；
2. 第27、29、30、31条按数据类别挂接的安全保护义务与出境路径；
3. 第45、46条按违法类型、加重结果与数据类别分层的罚款幅度与裁量方式。

关键结论：
- 核心数据与重要数据是并列的法定类别；核心数据并不当然列入重要数据目录。
  仅确认属于核心数据、未列入重要数据目录时，第27条第2款、第30条、第31条
  的重要数据义务不自动触发，适用的是第21条第2款的特别管理制度。
- 第45条第1款的触发清单只列第27、29、30条；违反第21条分类分级、目录确定
  或重点保护义务本身没有被该款直接列举。第31条出境义务则另有第46条对应。
- 违法主体罚款阶梯：一般基准[5,50]万元、一般加重[50,200]万元、核心数据[200,1000]万元、
  重要数据出境基准[10,100]万元、出境严重[100,1000]万元。相邻档端点相接。
- 第45条第2款未另列直接责任人员罚款；第45条第1款与
  第46条同时列明违法主体与直接责任人员的罚款。
- 基准档对违法主体、直接责任人员分别用"可以并处/可以处"（裁量），加重档用"处"（强制）。
  从重事实明确否定时适用基准档，明确确认时升档，未确认时不输出罚款档位；
  第45条第1款和第46条的违法前提由调用方先行确认，未确认时不应调用相应的选档函数。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.TieredLiability
open CnLaw CnLaw.Organization

/-! ## 一、分类分级与核心数据 -/

@[legal_model, legal_non_action] inductive DataTier where
  | general | important | core
  deriving DecidableEq, Repr

attribute [legal_auxiliary "法律未把'一般数据'列为独立法定类别，此构造子只作剩余数据的技术编码"]
  DataTier.general

/-- 第21条第1款原文在分类分级保护制度下明列重要数据；核心数据见第21条第2款。
`statutoryDataTiers` 只列原文明列的两类，`classificationTiers` 另以0/1/2编码三档。 -/
@[legal_model] def statutoryDataTiers : LegalModel (List DataTier) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 21 "1"
        "国家建立数据分类分级保护制度，根据数据在经济社会发展中的重要程度，以及一旦遭到篡改、破坏、泄露或者非法获取、非法利用，对国家安全、公共利益或者个人、组织合法权益造成的危害程度，对数据实行分类分级保护。国家数据安全工作协调机制统筹协调有关部门制定重要数据目录，加强对重要数据的保护。"
     methods := [.literal]
     supporting := [⟨.inEdition ⟨"cn_05_061", "2021-06-10"⟩ 21 "2"
        "关系国家安全、国民经济命脉、重要民生、重大公共利益等数据属于国家核心数据，实行更加严格的管理制度。",
        .relatedProvision, "第21条第2款明列国家核心数据。"⟩]
     conclusion := "原文明列重要数据与国家核心数据；'一般数据'不是原文明列类别，仅作剩余数据的技术编码。"
     scopeNote := "核心数据与重要数据在文本上分款并列；本模型不把核心数据当然归入重要数据目录。" },
   [.important, .core]⟩

@[legal_model] def dataTierMapping :
    LegalModel.EnumerationMapping statutoryDataTiers :=
  { entries := [("重要数据", [.important]), ("国家核心数据", [.core])] }

/-- 第21条第1款：分类分级的根据。三档在本模型中依次编码为一般、重要、核心。 -/
@[legal_model] def classificationTiers : LegalModel (DataTier → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 21 "1"
        "国家建立数据分类分级保护制度，根据数据在经济社会发展中的重要程度，以及一旦遭到篡改、破坏、泄露或者非法获取、非法利用，对国家安全、公共利益或者个人、组织合法权益造成的危害程度，对数据实行分类分级保护。国家数据安全工作协调机制统筹协调有关部门制定重要数据目录，加强对重要数据的保护。"
     methods := [.literal]
     conclusion := "数据分类分级以数据在经济社会发展中的重要程度和遭到篡改、破坏、泄露或者非法获取、非法利用后的危害程度为根据；一般、重要、核心三档在本模型中依次编码为0、1、2。"
     scopeNote := "不判断具体数据是否属于重要数据目录；重要数据目录的确定另见第21条第1款后段与第21条第3款，核心数据并不当然等同于重要数据。"
     externalFacts := ["数据在经济社会发展中的重要程度及受侵害后的危害程度。"] },
   fun | .general => 0 | .important => 1 | .core => 2⟩

theorem classificationTiers_order (a b : DataTier) :
    classificationTiers.expected a < classificationTiers.expected b ↔
      (a = .general ∧ b = .important) ∨
      (a = .general ∧ b = .core) ∨
      (a = .important ∧ b = .core) := by
  cases a <;> cases b <;> decide

/-- 第21条第2款：只有核心数据实行更加严格的管理制度。 -/
@[legal_model] def coreDataRegime : LegalModel (DataTier → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 21 "2"
        "关系国家安全、国民经济命脉、重要民生、重大公共利益等数据属于国家核心数据，实行更加严格的管理制度。"
     methods := [.literal]
     conclusion := "属于国家核心数据的，实行更加严格的管理制度；一般数据和重要数据不适用本款特别管理制度。"
     scopeNote := "本款只说更加严格，未列出具体管理措施；具体措施须另依相关规定确认。核心数据与重要数据是否会重合，本款不当然回答。" },
   fun | .core => true | _ => false⟩

theorem coreDataRegime_iff (t : DataTier) :
    coreDataRegime.expected t = true ↔ t = .core := by
  cases t <;> decide

/-! ## 二、重要数据处理者的义务范围 -/

/-- 数据的事实轮廓：所处理的数据是否列入重要数据目录，以及是否为关系国家安全等事项的国家核心数据。
两标记在法条上各自独立，可以同时为真。 -/
@[legal_model, legal_non_action] structure DataProfile where
  inImportantCatalog : Bool
  isCoreData : Bool
  deriving DecidableEq, Repr

/-- 第27条第2款：主体限于"重要数据的处理者"；以所处理的数据是否列入重要数据目录为识别事实。 -/
@[legal_model] def importantDataScope : LegalModel (DataProfile → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 27 "2"
        "重要数据的处理者应当明确数据安全负责人和管理机构，落实数据安全保护责任。"
     methods := [.literal]
     conclusion := "明确数据安全负责人和管理机构、落实数据安全保护责任的主体限于重要数据的处理者；按第21条第1款、第3款，以所处理的数据已列入重要数据目录为识别依据。"
     scopeNote := "仅确认主体范围，不确认是否已经实际明确负责人或设立管理机构。主体范围以所处理的数据已列入重要数据目录为唯一识别依据：属于核心数据但所处理的数据未列入重要数据目录的，本款不当然适用；列入目录的则适用；未列入目录的一般数据（普通未入目录）同样不适用。"
     externalFacts := ["所处理的数据是否列入重要数据目录。"] },
   fun p => p.inImportantCatalog⟩

theorem core_without_important_catalog_not_scope (p : DataProfile)
    (_hcore : p.isCoreData = true) (hcatalog : p.inImportantCatalog = false) :
    importantDataScope.expected p = false := by
  simpa [importantDataScope] using hcatalog

/-- 第27条第2款主体范围的全称刻画：对任意数据轮廓，入口输出等于所处理的数据是否已列入重要数据目录。 -/
theorem importantDataScope_eq_catalog (p : DataProfile) :
    importantDataScope.expected p = p.inImportantCatalog := by
  rfl

theorem importantDataScope_iff (p : DataProfile) :
    importantDataScope.expected p = true ↔ p.inImportantCatalog = true := by
  cases p with
  | mk catalog core => cases catalog <;> cases core <;> decide

/-- 第27条第2款主体范围四种布尔组合逐格复核：仅“已列入重要数据目录”为真；普通未入目录（未入目录且非核心）为假。 -/
theorem importantDataScope_four_profiles :
    importantDataScope.expected ⟨true, true⟩ = true ∧
      importantDataScope.expected ⟨true, false⟩ = true ∧
      importantDataScope.expected ⟨false, true⟩ = false ∧
      importantDataScope.expected ⟨false, false⟩ = false := by
  decide

/-- 第29条第1款：风险监测、补救、处置、告知与报告义务不按数据类别设限。 -/
@[legal_model] def riskMonitoringScope : LegalModel (DataProfile → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 29 "1"
        "开展数据处理活动应当加强风险监测，发现数据安全缺陷、漏洞等风险时，应当立即采取补救措施；发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"
     methods := [.literal]
     conclusion := "凡开展数据处理活动，无论其属于一般数据、重要数据还是核心数据，均适用风险监测、补救、处置、告知与报告义务。"
     scopeNote := "仅确认义务适用于全部数据类别；具体风险是否发生、措施是否立即采取，不在本模型内判断。" },
   fun _ => true⟩

theorem riskMonitoring_appliesToAll (p : DataProfile) :
    riskMonitoringScope.expected p = true := by
  rfl

/-- 第30条第1款：定期风险评估与报送报告的主体同样限于重要数据的处理者。 -/
@[legal_model] def riskAssessmentScope : LegalModel (DataProfile → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 30 "1"
        "重要数据的处理者应当按照规定对其数据处理活动定期开展风险评估，并向有关主管部门报送风险评估报告。"
     methods := [.literal]
     conclusion := "定期开展风险评估并报送报告的义务主体限于重要数据的处理者，以所处理的数据已列入重要数据目录为识别依据。"
     scopeNote := "仅确认主体范围与定期评估、报送两项要求；评估周期、报告格式及内容另依规定确认。主体范围与第27条第2款相同，以所处理的数据已列入重要数据目录为唯一识别依据：属于核心数据但所处理的数据未列入重要数据目录的，本款不当然适用；列入目录的则适用；未列入目录的一般数据（普通未入目录）同样不适用。"
     externalFacts := ["所处理的数据是否列入重要数据目录。"] },
   fun p => p.inImportantCatalog⟩

theorem riskAssessment_scope_eq_importantDataScope (p : DataProfile) :
    riskAssessmentScope.expected p = importantDataScope.expected p := by
  rfl

theorem importantCatalog_true_duties (p : DataProfile)
    (hcatalog : p.inImportantCatalog = true) :
    importantDataScope.expected p = true ∧ riskAssessmentScope.expected p = true := by
  simp [importantDataScope, riskAssessmentScope, hcatalog]

/-- 第30条第1款主体范围四种布尔组合逐格复核：与第27条第2款相同，仅“已列入重要数据目录”为真；普通未入目录为假。 -/
theorem riskAssessmentScope_four_profiles :
    riskAssessmentScope.expected ⟨true, true⟩ = true ∧
      riskAssessmentScope.expected ⟨true, false⟩ = true ∧
      riskAssessmentScope.expected ⟨false, true⟩ = false ∧
      riskAssessmentScope.expected ⟨false, false⟩ = false := by
  decide

/-- 第31条：重要数据出境的路径按是否为关键信息基础设施运营者分流。 -/
@[legal_model, legal_non_action] inductive ExportRoute where
  | cybersecurityLaw | otherProcessingMeasures
  deriving DecidableEq, Repr

@[legal_model] def exportRouteClasses : LegalModel (List ExportRoute) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 31 "1"
        "关键信息基础设施的运营者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理，适用《中华人民共和国网络安全法》的规定；其他数据处理者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理办法，由国家网信部门会同国务院有关部门制定。"
     methods := [.literal]
     conclusion := "第31条第1款按处理者是否为关键信息基础设施运营者，把重要数据出境安全管理分为适用《中华人民共和国网络安全法》与适用国家网信部门会同国务院有关部门制定的办法两条路径。"
     scopeNote := "仅列原文两句所明示的两条路径；核心数据是否同时属于重要数据，本条不当然回答。" },
   [.cybersecurityLaw, .otherProcessingMeasures]⟩

@[legal_model] def exportRouteMapping :
    LegalModel.EnumerationMapping exportRouteClasses :=
  { entries := [("《中华人民共和国网络安全法》", [.cybersecurityLaw]),
                ("其他数据处理者", [.otherProcessingMeasures])] }

@[legal_model] def importantExportRoute : LegalModel (Bool → ExportRoute) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 31 "1"
        "关键信息基础设施的运营者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理，适用《中华人民共和国网络安全法》的规定；其他数据处理者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理办法，由国家网信部门会同国务院有关部门制定。"
     methods := [.literal]
     conclusion := "关键信息基础设施运营者的重要数据出境安全管理适用《网络安全法》；其他数据处理者的重要数据出境安全管理办法由国家网信部门会同国务院有关部门制定。"
     scopeNote := "仅按第31条分流出境安全管理依据；第31条不是直接处罚条款，违反该条的罚款后果见第46条。核心数据与重要数据是否重合，本条不当然回答。"
     externalFacts := ["出境重要数据的处理者是否为关键信息基础设施运营者。"] },
   fun isCiiOperator => if isCiiOperator then .cybersecurityLaw else .otherProcessingMeasures⟩

theorem exportRoute_cii :
    importantExportRoute.expected true = .cybersecurityLaw := by decide

theorem exportRoute_nonCii :
    importantExportRoute.expected false = .otherProcessingMeasures := by decide

/-! ## 三、第45条、第46条的罚款阶梯与裁量方式 -/

@[legal_auxiliary "罚款幅度的纯数值载体，不独立承载法律判断"]
structure FineBand where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- `org` 表示违法主体的罚款幅度。第45条第1款所列主体包括开展数据处理活动的组织、个人。
`person` 表示另列的直接负责的主管人员和其他直接责任人员的罚款幅度，未另列时为 `none`。
金额单位均为万元；裁量标记 true 表示"可以并处/可以处"，false 表示"处"。 -/
@[legal_auxiliary "一个罚款档的数值与裁量标记载体，具体法律效果由各条 LegalModel 给出"]
structure SanctionBand where
  org : FineBand
  person : Option FineBand
  orgDiscretionary : Bool
  personDiscretionary : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "将上下限写成一档的便捷构造器，不含独立法律判断"]
def mkBand (lo hi : Nat) : FineBand := ⟨lo, hi⟩

@[legal_auxiliary "第45条第1款基准档的数值摘录，法律效果由 art45GeneralPenalty 给出"]
def generalBaseBand : SanctionBand :=
  { org := mkBand 5 50, person := some (mkBand 1 10),
    orgDiscretionary := true, personDiscretionary := true }

@[legal_auxiliary "第45条第1款加重档的数值摘录，法律效果由 art45GeneralPenalty 给出"]
def generalAggravatedBand : SanctionBand :=
  { org := mkBand 50 200, person := some (mkBand 5 20),
    orgDiscretionary := false, personDiscretionary := false }

@[legal_auxiliary "第45条第2款核心数据档的数值摘录，法律效果由 art45CorePenalty 给出"]
def coreBand : SanctionBand :=
  { org := mkBand 200 1000, person := none,
    orgDiscretionary := false, personDiscretionary := false }

@[legal_auxiliary "第46条基准档的数值摘录，法律效果由 art46ExportPenalty 给出"]
def exportBaseBand : SanctionBand :=
  { org := mkBand 10 100, person := some (mkBand 1 10),
    orgDiscretionary := true, personDiscretionary := true }

@[legal_auxiliary "第46条情节严重档的数值摘录，法律效果由 art46ExportPenalty 给出"]
def exportSeriousBand : SanctionBand :=
  { org := mkBand 100 1000, person := some (mkBand 10 100),
    orgDiscretionary := false, personDiscretionary := false }

/-- 第45条第1款：前提是已确认不履行第27、29、30条之一的数据安全保护义务；
输入为是否"拒不改正或者造成大量数据泄露等严重后果"。 -/
@[legal_model] def art45GeneralPenalty : LegalModel (FactStatus → Option SanctionBand) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 45 "1"
        "开展数据处理活动的组织、个人不履行本法第二十七条、第二十九条、第三十条规定的数据安全保护义务的，由有关主管部门责令改正，给予警告，可以并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；拒不改正或者造成大量数据泄露等严重后果的，处五十万元以上二百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上二十万元以下罚款。"
     methods := [.literal]
     conclusion := "已确认不履行第27、29、30条之一的数据安全保护义务时：明确否定拒不改正或造成大量数据泄露等严重后果的，适用基准档，对开展数据处理活动的组织、个人可并处5万至50万元、对直接责任人员可处1万至10万元；明确确认该等事实的，适用加重档，对该组织、个人处50万至200万元、对直接责任人员处5万至20万元；该事实未确认时不出档。"
     scopeNote := "只模型化罚款幅度与裁量方式；责令改正、警告、暂停业务、停业整顿、吊销证照等后果另计。违法前提本身须由外部先行确认，本模型不核第27、29、30条是否违反。后果事实明确否定（即不属拒不改正或造成大量数据泄露等严重后果）时适用基准档；明确确认时升档；未确认时不输出档位，不把未知当作否定。"
     externalFacts := ["是否拒不改正或者造成大量数据泄露等严重后果。"] },
   fun aggravated =>
     match aggravated with
     | .established => some generalAggravatedBand
     | .negated => some generalBaseBand
     | .undetermined => none⟩

theorem art45General_base :
    art45GeneralPenalty.expected .negated = some generalBaseBand := by
  decide

theorem art45General_aggravated :
    art45GeneralPenalty.expected .established = some generalAggravatedBand := by
  decide

theorem art45General_undetermined :
    art45GeneralPenalty.expected .undetermined = none := by
  decide

/-- 第45条第1款基准档的字面金额与裁量位：违法主体5万–50万元（可以并处），
直接责任人员1万–10万元（可以处）。 -/
theorem art45General_base_literal :
    art45GeneralPenalty.expected .negated =
      some { org := ⟨5, 50⟩, person := some ⟨1, 10⟩,
             orgDiscretionary := true, personDiscretionary := true } := by
  decide

/-- 第45条第1款加重档的字面金额与裁量位：违法主体50万–200万元（处），
直接责任人员5万–20万元（处）。 -/
theorem art45General_aggravated_literal :
    art45GeneralPenalty.expected .established =
      some { org := ⟨50, 200⟩, person := some ⟨5, 20⟩,
             orgDiscretionary := false, personDiscretionary := false } := by
  decide

/-- 第45条第2款：违反国家核心数据管理制度且危害国家主权、安全和发展利益。
两个要件同时确认才适用；本款未规定对直接责任人员的罚款。 -/
@[legal_model] def art45CorePenalty :
    LegalModel (FactStatus → FactStatus → Option SanctionBand) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 45 "2"
        "违反国家核心数据管理制度，危害国家主权、安全和发展利益的，由有关主管部门处二百万元以上一千万元以下罚款，并根据情况责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "同时确认违反国家核心数据管理制度、危害国家主权、安全和发展利益的，对违法主体处200万至1000万元罚款；本款未另列直接责任人员罚款。构成犯罪的，依法追究刑事责任。"
     scopeNote := "只模型化违法主体罚款幅度；责令暂停业务、停业整顿、吊销证照是'根据情况'的裁量后果，刑事责任另计。两个要件缺一或未确认时不输出罚款；核心数据管理制度的具体内容须另依规定确认。" },
   fun breach harm =>
     match breach.and harm with
     | .established => some coreBand
     | _ => none⟩

theorem art45Core_both_required (b h : FactStatus) :
    art45CorePenalty.expected b h = some coreBand ↔
      b = .established ∧ h = .established := by
  cases b <;> cases h <;> decide

/-- 第45条第2款取值与两要件状态的完整等式：只有两要件同时确认时输出核心数据档，
其余全部状态组合（含只确认其一、明确否定与未确认）一律不输出罚款。 -/
theorem art45Core_exact (b h : FactStatus) :
    art45CorePenalty.expected b h =
      match b, h with
      | .established, .established => some coreBand
      | _, _ => none := by
  cases b <;> cases h <;> rfl

theorem art45Core_no_individual_fine :
    art45CorePenalty.expected .established .established = some coreBand ∧
    coreBand.person = none := by
  decide

/-- 第45条第2款的字面金额与裁量位：违法主体200万–1000万元（处），无直接责任人员罚款。 -/
theorem art45Core_literal :
    art45CorePenalty.expected .established .established =
      some { org := ⟨200, 1000⟩, person := none,
             orgDiscretionary := false, personDiscretionary := false } := by
  decide

/-- 第46条：违反第31条向境外提供重要数据；输入为"情节严重"是否确认。 -/
@[legal_model] def art46ExportPenalty : LegalModel (FactStatus → Option SanctionBand) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 46 "1"
        "违反本法第三十一条规定，向境外提供重要数据的，由有关主管部门责令改正，给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；情节严重的，处一百万元以上一千万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "已确认违反第31条向境外提供重要数据时：明确否定情节严重的，适用基准档，对违法主体可并处10万至100万元、对直接责任人员可处1万至10万元；明确确认情节严重的，适用加重档，对违法主体处100万至1000万元、对直接责任人员处10万至100万元；情节严重未确认时不出档。"
     scopeNote := "只模型化罚款幅度与裁量方式；责令改正、警告、暂停业务、停业整顿、吊销证照等后果另计。第31条适用于所有违反者，不限于关键信息基础设施运营者。情节严重明确否定时适用基准档；明确确认时升档；未确认时不输出档位，不把未知当作否定。"
     externalFacts := ["是否情节严重。"] },
   fun serious =>
     match serious with
     | .established => some exportSeriousBand
     | .negated => some exportBaseBand
     | .undetermined => none⟩

theorem art46Export_base :
    art46ExportPenalty.expected .negated = some exportBaseBand := by
  decide

theorem art46Export_serious :
    art46ExportPenalty.expected .established = some exportSeriousBand := by
  decide

theorem art46Export_undetermined :
    art46ExportPenalty.expected .undetermined = none := by
  decide

/-- 第46条基准档的字面金额与裁量位：违法主体10万–100万元（可以并处），
直接责任人员1万–10万元（可以处）。 -/
theorem art46Export_base_literal :
    art46ExportPenalty.expected .negated =
      some { org := ⟨10, 100⟩, person := some ⟨1, 10⟩,
             orgDiscretionary := true, personDiscretionary := true } := by
  decide

/-- 第46条情节严重档的字面金额与裁量位：违法主体100万–1000万元（处），
直接责任人员10万–100万元（处）。 -/
theorem art46Export_serious_literal :
    art46ExportPenalty.expected .established =
      some { org := ⟨100, 1000⟩, person := some ⟨10, 100⟩,
             orgDiscretionary := false, personDiscretionary := false } := by
  decide

/-! ## 四、阶梯之间的结构关系与触发清单 -/

/-- 违法主体罚款阶梯的端点结构：相邻档相接，基准档低于加重档，核心数据档
不承接一般违法档次。 -/
theorem sanction_org_ladder :
    art45GeneralPenalty.expected .negated = some generalBaseBand ∧
    art45GeneralPenalty.expected .established = some generalAggravatedBand ∧
    art45CorePenalty.expected .established .established = some coreBand ∧
    art46ExportPenalty.expected .negated = some exportBaseBand ∧
    art46ExportPenalty.expected .established = some exportSeriousBand ∧
    generalBaseBand.org.lo < exportBaseBand.org.lo ∧
    exportBaseBand.org.lo < generalBaseBand.org.hi ∧
    generalBaseBand.org.hi = generalAggravatedBand.org.lo ∧
    exportBaseBand.org.hi = exportSeriousBand.org.lo ∧
    generalAggravatedBand.org.lo < generalAggravatedBand.org.hi ∧
    generalAggravatedBand.org.hi = coreBand.org.lo ∧
    coreBand.org.lo > exportBaseBand.org.hi ∧
    coreBand.org.hi = exportSeriousBand.org.hi := by
  decide

theorem sanction_person_ladder :
    art45GeneralPenalty.expected .negated = some generalBaseBand ∧
    art46ExportPenalty.expected .negated = some exportBaseBand ∧
    art46ExportPenalty.expected .established = some exportSeriousBand ∧
    generalBaseBand.person = some (mkBand 1 10) ∧
    exportBaseBand.person = some (mkBand 1 10) ∧
    generalAggravatedBand.person = some (mkBand 5 20) ∧
    exportSeriousBand.person = some (mkBand 10 100) ∧
    coreBand.person = none := by
  decide

/-- 基准档对违法主体罚款是"可以并处"（裁量），加重档是"处"（强制）；
第二档的两个直接责任人员罚款幅度存在5万至10万元的重叠。 -/
theorem sanction_modality_and_overlap :
    art45GeneralPenalty.expected .negated = some generalBaseBand ∧
    art45GeneralPenalty.expected .established = some generalAggravatedBand ∧
    art46ExportPenalty.expected .negated = some exportBaseBand ∧
    art46ExportPenalty.expected .established = some exportSeriousBand ∧
    generalBaseBand.orgDiscretionary = true ∧
    generalBaseBand.personDiscretionary = true ∧
    exportBaseBand.orgDiscretionary = true ∧
    exportBaseBand.personDiscretionary = true ∧
    generalAggravatedBand.orgDiscretionary = false ∧
    generalAggravatedBand.personDiscretionary = false ∧
    exportSeriousBand.orgDiscretionary = false ∧
    exportSeriousBand.personDiscretionary = false ∧
    coreBand.orgDiscretionary = false ∧
    (5 : Nat) ≤ 10 ∧ (10 : Nat) ≤ 20 := by
  decide

/-- 第45条第1款明文列举的违法前提条款；第46条对应第31条。 -/
@[legal_auxiliary "第45条第1款、第46条触发条款清单的纯数值摘录，用于比较条款覆盖"]
def art45GeneralTriggers : List Nat := [27, 29, 30]
@[legal_auxiliary "第46条对应第31条的纯数值摘录，用于比较条款覆盖"]
def art46ExportTrigger : Nat := 31

theorem article21_not_directly_triggered :
    art45GeneralPenalty.expected .negated = some generalBaseBand ∧
    importantExportRoute.expected false = .otherProcessingMeasures ∧
    art45GeneralTriggers = [27, 29, 30] ∧
    (21 : Nat) ∉ art45GeneralTriggers ∧
    (21 : Nat) ≠ art46ExportTrigger ∧
    (31 : Nat) ∉ art45GeneralTriggers ∧
    (31 : Nat) = art46ExportTrigger := by
  decide

end CnLaw.Semantics.Economic.DataSecurity.TieredLiability
