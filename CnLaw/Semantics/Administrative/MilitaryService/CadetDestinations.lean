import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国兵役法》第39至42条 军队院校学员的证书与回籍选择
2021年8月20日修订，10月1日施行。
https://bva.jinan.gov.cn/col44190/art/2021/art_44190_4764752.html
-/
namespace CnLaw.Semantics.MilitaryService.CadetDestinations
open CnLaw CnLaw.Organization

/-- 第六章的两种招生来源各自核实。分流方向指选择父母现户口地之前的安排。 -/
@[legal_model] structure Record where
  youthIntake : FactStatus
  servingIntake : FactStatus
  completed : FactStatus
  metGoal : FactStatus
  meetsRequirements : FactStatus
  routedHome : FactStatus
  expelled : FactStatus
  parentsTransferredDuringStudy : FactStatus
  choseParents : FactStatus
  deriving Repr

/-- 逐项查询条款的适用后果，允许多项同时成立。 -/
@[legal_model, legal_non_action] inductive Issue where
  | diploma
  | officerOrNco
  | certificateAndDiversion
  | diversionOption
  | reception
  | expulsionDefault
  | expulsionOption
  | processing
  | soldierExtension
  deriving DecidableEq, Repr

@[legal_model] def covered (r : Record) :=
  r.youthIntake.or r.servingIntake

@[legal_model] def graduation (r : Record) :=
  (covered r).and (r.completed.and r.metGoal)

@[legal_model] def diversion (r : Record) :=
  (covered r).and (r.metGoal.not.or r.meetsRequirements.not)

@[legal_model] def returnBranch (r : Record) :=
  (diversion r).and r.routedHome

@[legal_model] def expulsion (r : Record) :=
  (covered r).and r.expelled

/-- 原籍是基础去向。另选父母现户口地只影响实际去向，不消灭选择资格。 -/
@[legal_model] def parentsOption (r : Record) :=
  ((returnBranch r).or (expulsion r)).and r.parentsTransferredDuringStudy

@[legal_model] def originalDestination (r : Record) :=
  ((returnBranch r).or (expulsion r)).and
    (r.parentsTransferredDuringStudy.and r.choseParents).not

/-- 末句只查询选择父母现户口地时当地政府的事项，不裁断原籍政府职责。 -/
@[legal_model] def applies (r : Record) : Issue → FactStatus
  | .diploma | .officerOrNco => graduation r
  | .certificateAndDiversion => diversion r
  | .diversionOption => (returnBranch r).and r.parentsTransferredDuringStudy
  | .reception => ((returnBranch r).and r.parentsTransferredDuringStudy).and r.choseParents
  | .expulsionDefault => expulsion r
  | .expulsionOption => (expulsion r).and r.parentsTransferredDuringStudy
  | .processing => ((expulsion r).and r.parentsTransferredDuringStudy).and r.choseParents
  | .soldierExtension => r.servingIntake

@[legal_source] def art39 : LawSource.SourceText :=
  .inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 39) "1"
    "学员完成学业达到军队培养目标的，由院校发给毕业证书；按照规定任命为现役军官或者军士。"

@[legal_source] def art40 : LawSource.SourceText :=
  .inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 40) "1"
    "学员未达到军队培养目标或者不符合军队培养要求的，由院校按照国家和军队有关规定发给相应证书，并采取多种方式分流；其中，回入学前户口所在地的学员，就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地，由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定接收安置。"

@[legal_source] def art41 : LawSource.SourceText :=
  .inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 41) "1"
    "学员被开除学籍的，回入学前户口所在地；就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地，由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定办理。"

@[legal_source] def art42 : LawSource.SourceText :=
  .inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 42) "1"
    "军队院校从现役士兵中招收的学员，适用本法第三十九条、第四十条、第四十一条的规定。"

@[legal_model] def graduationModel :=
  art39.literalModel "毕业与任命共用完成学业和达标两个条件。" "不判断任命程序。" graduation
    (supporting := [.related art42 "现役士兵学员同样适用。"])

@[legal_model] def diversionModel :=
  art40.literalModel "两项培养条件任一不满足即分流，其中回籍人员可再核迁户。"
    "分流方向由外部认定。" (diversion, returnBranch)
    (supporting := [.related art42 "现役士兵学员同样适用。"])

@[legal_model] def homeModel :=
  art41.literalModel "开除与回籍分流各自足以启动原籍规则。学员就读期间其父母已办理户口迁移手续，且学员选择回父母现户口所在地时，去向才改变。"
    "仅计算这两条给出的去向，不处理依据竞合的最终裁断。" (expulsion, parentsOption, originalDestination)
    (supporting := [.related art40 "回籍分流有相同的迁户选择。", .related art42 "适用对象。"])

@[legal_model] def applicabilityModel :=
  art42.literalModel "从现役士兵中招收和从青年学生中招收的学员按同一条件逐项判断。"
    "第六章范围内按招生来源判断。政府事项查询限选择父母现户口地这一情形。" (covered, applies)
    (supporting := [.related art39 "毕业与任命。", .related art40 "分流及接收安置。", .related art41 "开除后的办理。"])
    (externalFacts := ["招生来源、学业完成与培养评定、分流去向、开除决定、就读期间父母迁户手续及学员选择。"])

@[legal_model] def diplomaModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 39) "1"
    "学员完成学业达到军队培养目标的，由院校发给毕业证书；").literalModel
    "完成学业且达标才触发毕业证书义务。" "第39条第1款，结合全款判断。" [.diploma]

@[legal_model] def diplomaMap : LegalModel.EnumerationMapping diplomaModel :=
  diplomaModel.mapSingleExplicit "学员完成学业达到军队培养目标的，由院校发给毕业证书" [.diploma]

@[norm_projection] def diplomaProjection : LegalModel.EnumerationProjection diplomaModel :=
  diplomaMap.statement .duty "院校"
    (decode := diplomaMap.decodeExact "发给毕业证书" "学员完成学业达到军队培养目标的，由院校发给毕业证书")
    (prerequisites := ["学员完成学业达到军队培养目标"])

@[legal_model] def officerOrNcoModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 39) "1"
    "按照规定任命为现役军官或者军士。").literalModel
    "承接前句毕业条件，任命依规定，不推定具体职别或任命机关。" "第39条第1款，结合全款判断。" [.officerOrNco]

@[legal_model] def officerOrNcoMap : LegalModel.EnumerationMapping officerOrNcoModel :=
  officerOrNcoModel.mapSingleExplicit "按照规定任命为现役军官或者军士" [.officerOrNco]

@[norm_projection] def officerOrNcoProjection : LegalModel.EnumerationProjection officerOrNcoModel :=
  officerOrNcoMap.statement .authority "院校"
    (decode := officerOrNcoMap.decodeExact "任命为现役军官或者军士" "按照规定任命为现役军官或者军士")
    (prerequisites := ["按照规定"])

@[legal_model] def certificateAndDiversionModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 40) "1"
    "学员未达到军队培养目标或者不符合军队培养要求的，由院校按照国家和军队有关规定发给相应证书，并采取多种方式分流；").literalModel
    "任一不足即触发相应证书和分流，具体方式另核。" "第40条第1款，结合全款判断。" [.certificateAndDiversion]

@[legal_model] def certificateAndDiversionMap : LegalModel.EnumerationMapping certificateAndDiversionModel :=
  certificateAndDiversionModel.mapSingleExplicit "学员未达到军队培养目标或者不符合军队培养要求的，由院校按照国家和军队有关规定发给相应证书，并采取多种方式分流" [.certificateAndDiversion]

@[norm_projection] def certificateAndDiversionProjection : LegalModel.EnumerationProjection certificateAndDiversionModel :=
  certificateAndDiversionMap.statement .duty "院校"
    (decode := certificateAndDiversionMap.decodeExact "发给相应证书，并采取多种方式分流" "学员未达到军队培养目标或者不符合军队培养要求的，由院校按照国家和军队有关规定发给相应证书，并采取多种方式分流")
    (prerequisites := ["学员未达到军队培养目标或者不符合军队培养要求"])

@[legal_model] def diversionOptionModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 40) "1"
    "其中，回入学前户口所在地的学员，就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地，").literalModel
    "分流中的回籍学员，在读期间父母已办迁户才有替代选择。" "第40条第1款，结合全款判断。" [.diversionOption]

@[legal_model] def diversionOptionMap : LegalModel.EnumerationMapping diversionOptionModel :=
  diversionOptionModel.mapSingleExplicit "其中，回入学前户口所在地的学员，就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地" [.diversionOption]

@[norm_projection] def diversionOptionProjection : LegalModel.EnumerationProjection diversionOptionModel :=
  diversionOptionMap.statement .permission "回入学前户口所在地的学员"
    (decode := diversionOptionMap.decodeExact "回父母现户口所在地" "其中，回入学前户口所在地的学员，就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地")
    (prerequisites := ["就读期间其父母已办理户口迁移手续"])

@[legal_model] def receptionModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 40) "1"
    "由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定接收安置。").literalModel
    "分流回籍学员选择随迁时，列明的地方政府按规定接收安置。" "第40条第1款，结合全款判断。" [.reception]

@[legal_model] def receptionMap : LegalModel.EnumerationMapping receptionModel :=
  receptionModel.mapSingleExplicit "由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定接收安置" [.reception]

@[norm_projection] def receptionProjection : LegalModel.EnumerationProjection receptionModel :=
  receptionMap.statement .duty "县、自治县、不设区的市、市辖区的人民政府"
    (decode := receptionMap.decodeExact "接收安置" "由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定接收安置")
    (prerequisites := ["按照国家有关规定"])

@[legal_model] def expulsionDefaultModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 41) "1"
    "学员被开除学籍的，回入学前户口所在地；").literalModel
    "开除即有原籍去向，无须另有分流决定。" "第41条第1款，结合全款判断。" [.expulsionDefault]

@[legal_model] def expulsionDefaultMap : LegalModel.EnumerationMapping expulsionDefaultModel :=
  expulsionDefaultModel.mapSingleExplicit "学员被开除学籍的，回入学前户口所在地" [.expulsionDefault]

@[norm_projection] def expulsionDefaultProjection : LegalModel.EnumerationProjection expulsionDefaultModel :=
  expulsionDefaultMap.statement .effect "学员"
    (decode := expulsionDefaultMap.decodeExact "回入学前户口所在地" "学员被开除学籍的，回入学前户口所在地")
    (prerequisites := ["被开除学籍"])

@[legal_model] def expulsionOptionModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 41) "1"
    "就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地，").literalModel
    "承接开除情形，在读期间父母已办迁户可另选其现户口地。" "第41条第1款，结合全款判断。" [.expulsionOption]

@[legal_model] def expulsionOptionMap : LegalModel.EnumerationMapping expulsionOptionModel :=
  expulsionOptionModel.mapSingleExplicit "就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地" [.expulsionOption]

@[norm_projection] def expulsionOptionProjection : LegalModel.EnumerationProjection expulsionOptionModel :=
  expulsionOptionMap.statement .permission "被开除学籍的学员"
    (decode := expulsionOptionMap.decodeExact "回父母现户口所在地" "就读期间其父母已办理户口迁移手续的，可以回父母现户口所在地")
    (prerequisites := ["就读期间其父母已办理户口迁移手续"])

@[legal_model] def processingModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 41) "1"
    "由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定办理。").literalModel
    "开除后选择随迁时，列明的地方政府按规定办理，未明示接收安置。" "第41条第1款，结合全款判断。" [.processing]

@[legal_model] def processingMap : LegalModel.EnumerationMapping processingModel :=
  processingModel.mapSingleExplicit "由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定办理" [.processing]

@[norm_projection] def processingProjection : LegalModel.EnumerationProjection processingModel :=
  processingMap.statement .duty "县、自治县、不设区的市、市辖区的人民政府"
    (decode := processingMap.decodeExact "办理" "由县、自治县、不设区的市、市辖区的人民政府按照国家有关规定办理")
    (prerequisites := ["按照国家有关规定"])

@[legal_model] def soldierExtensionModel : LegalModel (List Issue) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_006", "2021-08-20"⟩ (.ordinary 42) "1"
    "军队院校从现役士兵中招收的学员，适用本法第三十九条、第四十条、第四十一条的规定。").literalModel
    "现役士兵来源的学员也适用前三条的全部规则。" "第42条第1款，结合全款判断。" [.soldierExtension]

@[legal_model] def soldierExtensionMap : LegalModel.EnumerationMapping soldierExtensionModel :=
  soldierExtensionModel.mapSingleExplicit "军队院校从现役士兵中招收的学员，适用本法第三十九条、第四十条、第四十一条的规定" [.soldierExtension]

@[norm_projection] def soldierExtensionProjection : LegalModel.EnumerationProjection soldierExtensionModel :=
  soldierExtensionMap.statement .other "军队院校从现役士兵中招收的学员"
    (decode := soldierExtensionMap.decodeExact "适用本法第三十九条、第四十条、第四十一条的规定" "军队院校从现役士兵中招收的学员，适用本法第三十九条、第四十条、第四十一条的规定")


/-- 四个组合模型的每个位置都由原始事实确定，保留全部三态。 -/
theorem combined_models_expected (r : Record) :
    graduationModel.expected r =
      (r.youthIntake.or r.servingIntake).and (r.completed.and r.metGoal) ∧
    (diversionModel.expected.1 r, diversionModel.expected.2 r) =
      ((r.youthIntake.or r.servingIntake).and (r.metGoal.not.or r.meetsRequirements.not),
       ((r.youthIntake.or r.servingIntake).and (r.metGoal.not.or r.meetsRequirements.not)).and r.routedHome) ∧
    (homeModel.expected.1 r, homeModel.expected.2.1 r, homeModel.expected.2.2 r) =
      ((r.youthIntake.or r.servingIntake).and r.expelled,
       ((((r.youthIntake.or r.servingIntake).and (r.metGoal.not.or r.meetsRequirements.not)).and r.routedHome).or
         ((r.youthIntake.or r.servingIntake).and r.expelled)).and r.parentsTransferredDuringStudy,
       ((((r.youthIntake.or r.servingIntake).and (r.metGoal.not.or r.meetsRequirements.not)).and r.routedHome).or
         ((r.youthIntake.or r.servingIntake).and r.expelled)).and
         (r.parentsTransferredDuringStudy.and r.choseParents).not) ∧
    applicabilityModel.expected.1 r = r.youthIntake.or r.servingIntake ∧
    (∀ i, applicabilityModel.expected.2 r i = applies r i) := by
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- 组合模型的主法源与辅助法源顺序。 -/
theorem combined_model_sources :
    let p := fun n => LawSource.Provision.mk (.registered "cn_04_006")
      "2021-08-20" (.ordinary n) "1"
    let refs := fun {α : Type} (m : LegalModel α) => m.provision :: m.supporting.map (·.provision)
    [refs graduationModel, refs diversionModel, refs homeModel, refs applicabilityModel] =
      [[p 39, p 42], [p 40, p 42], [p 41, p 40, p 42], [p 42, p 39, p 40, p 41]] := by
  rfl

/-- 第39至42条逐项肯定判据。特别是第40条不要求先完成学业。 -/
theorem issue_established_iff (r : Record) (i : Issue) :
    applies r i = .established ↔
      let student := r.youthIntake = .established ∨ r.servingIntake = .established
      let splitCase := student ∧ (r.metGoal = .negated ∨ r.meetsRequirements = .negated)
      let fromSplit := (splitCase ∧ r.routedHome = .established) ∧
        r.parentsTransferredDuringStudy = .established
      let dismissed := student ∧ r.expelled = .established
      let fromDismissal := dismissed ∧ r.parentsTransferredDuringStudy = .established
      match i with
      | .diploma | .officerOrNco => student ∧ r.completed = .established ∧ r.metGoal = .established
      | .certificateAndDiversion => splitCase
      | .diversionOption => fromSplit
      | .reception => fromSplit ∧ r.choseParents = .established
      | .expulsionDefault => dismissed
      | .expulsionOption => fromDismissal
      | .processing => fromDismissal ∧ r.choseParents = .established
      | .soldierExtension => r.servingIntake = .established := by
  cases i <;> simp [applies, graduation, covered, returnBranch, diversion, expulsion,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

/-- 两项培养条件都肯定才能据此排除分流。未证成不等于排除。 -/
theorem issue_negated_iff (r : Record) (i : Issue) :
    applies r i = .negated ↔
      let outside := r.youthIntake = .negated ∧ r.servingIntake = .negated
      let noSplit := outside ∨ (r.metGoal = .established ∧ r.meetsRequirements = .established)
      let noSplitOption := (noSplit ∨ r.routedHome = .negated) ∨
        r.parentsTransferredDuringStudy = .negated
      let noDismissal := outside ∨ r.expelled = .negated
      let noDismissalOption := noDismissal ∨ r.parentsTransferredDuringStudy = .negated
      match i with
      | .diploma | .officerOrNco => outside ∨ r.completed = .negated ∨ r.metGoal = .negated
      | .certificateAndDiversion => noSplit
      | .diversionOption => noSplitOption
      | .reception => noSplitOption ∨ r.choseParents = .negated
      | .expulsionDefault => noDismissal
      | .expulsionOption => noDismissalOption
      | .processing => noDismissalOption ∨ r.choseParents = .negated
      | .soldierExtension => r.servingIntake = .negated := by
  cases i <;> simp [applies, graduation, covered, returnBranch, diversion, expulsion,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 完整三态下，合并资格恰等于两个分支选择权的析取。 -/
theorem option_union (r : Record) :
    parentsOption r = (applies r .diversionOption).or (applies r .expulsionOption) := by
  unfold parentsOption
  simp only [applies]
  cases returnBranch r <;> cases expulsion r <;> cases r.parentsTransferredDuringStudy <;> rfl

/-- 对两条回籍路径，只有迁户有效且已选择才改去向；其他未决组合保留待核。 -/
theorem original_destination_criteria (r : Record) :
    (originalDestination r = .established ↔
      (returnBranch r = .established ∨ expulsion r = .established) ∧
      (r.parentsTransferredDuringStudy = .negated ∨ r.choseParents = .negated)) ∧
    (originalDestination r = .negated ↔
      (returnBranch r = .negated ∧ expulsion r = .negated) ∨
      (r.parentsTransferredDuringStudy = .established ∧ r.choseParents = .established)) := by
  simp [originalDestination, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

/-- 两个政府事项并存恰需两条回籍依据都成立并选用父母现户口地。 -/
theorem both_local_matters_iff (r : Record) :
    (applies r .reception = .established ∧ applies r .processing = .established) ↔
    (r.youthIntake = .established ∨ r.servingIntake = .established) ∧
    (r.metGoal = .negated ∨ r.meetsRequirements = .negated) ∧
    r.routedHome = .established ∧ r.expelled = .established ∧
    r.parentsTransferredDuringStudy = .established ∧ r.choseParents = .established := by
  simp only [issue_established_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hs, hf⟩, hr⟩, hm⟩, hc⟩, ⟨⟨⟨_, he⟩, _⟩, _⟩⟩
    exact ⟨hs, hf, hr, he, hm, hc⟩
  · rintro ⟨hs, hf, hr, he, hm, hc⟩
    exact ⟨⟨⟨⟨⟨hs, hf⟩, hr⟩, hm⟩, hc⟩, ⟨⟨⟨hs, he⟩, hm⟩, hc⟩⟩

/-- 第42条的转致对前三条全部后果等效，包括待核输入。 -/
theorem intake_equivalence (r : Record) (i : Issue) (h : i ≠ .soldierExtension) :
    applies {r with youthIntake := .negated, servingIntake := .established} i =
    applies {r with youthIntake := .established, servingIntake := .negated} i := by
  cases i <;> first | rfl | exact (h rfl).elim

/-- 现役士兵学员达标毕业但另项培养要求不符合时，不能用先匹配毕业的方式吞掉分流。 -/
theorem concurrent_assessments :
    let r : Record := ⟨.negated, .established, .established, .established, .negated,
      .negated, .negated, .established, .established⟩
    applies r .diploma = .established ∧ applies r .officerOrNco = .established ∧
    applies r .certificateAndDiversion = .established ∧ parentsOption r = .negated ∧
    applies {r with completed := .undetermined} .diploma = .undetermined ∧
    applies {r with metGoal := .negated} .officerOrNco = .negated := by
  decide

/-- 只改分流方向或是否开除。两种地方政府事项可以分别成立，也可同时触发。 -/
theorem separate_local_matters :
    let r : Record := ⟨.established, .negated, .undetermined, .negated, .undetermined,
      .established, .negated, .established, .established⟩
    let both := {r with expelled := .established}
    let onlyDismissal := {both with routedHome := .negated}
    applies r .reception = .established ∧ applies r .processing = .negated ∧
    applies both .reception = .established ∧ applies both .processing = .established ∧
    applies onlyDismissal .reception = .negated ∧ applies onlyDismissal .processing = .established ∧
    parentsOption {onlyDismissal with routedHome := .undetermined} = .established := by
  decide

/-- 在读期间手续已办、未办、待核各自有不同后果。可回父母处仍可选择原籍。 -/
theorem choice_and_transfer :
    let r : Record := ⟨.undetermined, .established, .negated, .undetermined, .undetermined,
      .undetermined, .established, .established, .negated⟩
    let chosen := {r with choseParents := .established}
    let pending := {chosen with parentsTransferredDuringStudy := .undetermined}
    let outside := {chosen with parentsTransferredDuringStudy := .negated}
    parentsOption r = .established ∧ originalDestination r = .established ∧
    applies r .processing = .negated ∧ originalDestination chosen = .negated ∧
    originalDestination pending = .undetermined ∧ applies pending .processing = .undetermined ∧
    parentsOption outside = .negated ∧ originalDestination outside = .established ∧
    applies outside .processing = .negated := by
  decide

end CnLaw.Semantics.MilitaryService.CadetDestinations
