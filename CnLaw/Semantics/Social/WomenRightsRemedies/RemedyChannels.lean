import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国妇女权益保障法》第八章的联合约谈、农村救济与支持起诉
2022-10-30 修订，依第86条自2023-01-01施行。限此版本。
https://wjw.fujian.gov.cn/xxgk/fgwj/flfg/202211/t20221102_6032313.htm

第74、75、78条分别核权限、选择权、义务及许可。一次核同一事项、同一时点，
涉及特定受害人时指同一妇女。证据未核或冲突输入 undetermined。
否定限于所问条款和主体。每段先列法定效果，再核各效果的触发条件。
-/

namespace CnLaw.Semantics.Social.WomenRightsRemedies.RemedyChannels
open CnLaw CnLaw.Organization FactStatus

/-- 各分句的法律效果标签。联合措施作为整体，选择权与受理义务分列。 -/
@[legal_model, legal_non_action] inductive RemedyClause where
  | jointInterview -- 联合约谈、依法监督并要求限期纠正
  | coordination -- 申请协调
  | directSuit -- 向人民法院起诉
  | guidance -- 乡镇政府指导
  | correction -- 责令改正
  | arbitrationAcceptance -- 农村土地承包仲裁机构依法受理
  | courtAcceptance -- 人民法院依法受理
  | filingSupport -- 支持受侵害妇女向人民法院起诉
  deriving DecidableEq, Repr

@[legal_auxiliary "用独立的肯定及否定判据表示三态结果"]
def statusIff (s : FactStatus) (yes no : Prop) : Prop :=
  (s = established ↔ yes) ∧ (s = negated ↔ no) ∧ (s = undetermined ↔ ¬yes ∧ ¬no)

@[legal_auxiliary "三态穷尽，肯定和否定均不满足时恰为未定"]
private theorem classify (s : FactStatus) (yes no : Prop)
    (a : s = established ↔ yes) (b : s = negated ↔ no) : statusIff s yes no := by
  refine ⟨a, b, ?_⟩
  rw [← a, ← b]
  cases s <;> decide

@[legal_model] def jointText : LegalModel (List RemedyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 74 "1"
    "用人单位侵害妇女劳动和社会保障权益的，人力资源和社会保障部门可以联合工会、妇女联合会约谈用人单位，依法进行监督并要求其限期纠正。").literalModel
    "人社部门可联合工会、妇联约谈涉事单位，依法监督并要求限期纠正。"
    "仅列本分句的法定效果，个案条件由下列三态模型核对。" [.jointInterview]

@[legal_model] def jointMap : LegalModel.EnumerationMapping jointText :=
  jointText.mapSingleExplicit
    "用人单位侵害妇女劳动和社会保障权益的，人力资源和社会保障部门可以联合工会、妇女联合会约谈用人单位，依法进行监督并要求其限期纠正" [.jointInterview]

@[norm_projection] def jointProjection : LegalModel.EnumerationProjection jointText :=
  jointMap.statement .authority "人力资源和社会保障部门"
    (decode := jointMap.decodeExact
      "联合工会、妇女联合会约谈用人单位，依法进行监督并要求其限期纠正"
      "用人单位侵害妇女劳动和社会保障权益的，人力资源和社会保障部门可以联合工会、妇女联合会约谈用人单位，依法进行监督并要求其限期纠正")
    (prerequisites := ["用人单位侵害妇女劳动和社会保障权益"])

@[legal_model] def jointPower :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  jointText.reading.source.literalModel
    "拟行权者是人社部门，侵害归属于被约谈的用人单位，且属于妇女劳动和社会保障权益领域。"
    "联合对象固定为工会、妇联。只问整组措施的权限，不核一次单方行为、不定期限天数。"
    (fun department employer domain injury => department.and (employer.and (domain.and injury)))
    (externalFacts := ["人社部门身份、用人单位身份、权益领域及该单位侵害事实。"])

theorem joint_status (h e d i : FactStatus) :
    statusIff (jointPower.expected h e d i)
      (h = established ∧ e = established ∧ d = established ∧ i = established)
      (h = negated ∨ e = negated ∨ d = negated ∨ i = negated) := by
  apply classify <;> simp only [jointPower, LawSource.SourceText.literalModel,
    LegalModel.literal, and_eq_established_iff, and_eq_negated_iff]

@[legal_model] def routesText : LegalModel (List RemedyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 75 "1"
    "妇女在农村集体经济组织成员身份确认等方面权益受到侵害的，可以申请乡镇人民政府等进行协调，或者向人民法院起诉。").literalModel
    "妇女可选择申请乡镇人民政府等协调或向法院起诉，协调不作前置。"
    "仅列本分句的法定效果，个案条件由下列三态模型核对。" [.coordination, .directSuit]

@[legal_model] def routesMap : LegalModel.EnumerationMapping routesText :=
  routesText.mapSingleExplicit
    "妇女在农村集体经济组织成员身份确认等方面权益受到侵害的，可以申请乡镇人民政府等进行协调，或者向人民法院起诉" [.coordination, .directSuit]

@[norm_projection] def routesProjection : LegalModel.EnumerationProjection routesText :=
  routesMap.statement .right "妇女"
    (decode := routesMap.decodeExact
      "申请乡镇人民政府等进行协调，或者向人民法院起诉"
      "妇女在农村集体经济组织成员身份确认等方面权益受到侵害的，可以申请乡镇人民政府等进行协调，或者向人民法院起诉")
    (prerequisites := ["在农村集体经济组织成员身份确认等方面权益受到侵害"])

@[legal_model] def routes :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  routesText.reading.source.literalModel
    "成员身份确认是争议事项，无须预先确认成员资格。分别核申请协调与直接起诉。"
    "其他事项及其他协调主体须另有适用依据。选择权不推定已经提出或应当受理。"
    (fun injury membership other coordinator court =>
      let basis := injury.and (membership.or other)
      (basis.and coordinator, basis.and court))
    (externalFacts := ["妇女权益被侵害、成员身份确认事项、等方面的其他事项、拟申请的乡镇政府等主体、拟诉至的人民法院。"])

theorem routes_status (i m o t c : FactStatus) :
    statusIff (routes.expected i m o t c).1
      ((i = established ∧ (m = established ∨ o = established)) ∧ t = established)
      ((i = negated ∨ (m = negated ∧ o = negated)) ∨ t = negated) ∧
    statusIff (routes.expected i m o t c).2
      ((i = established ∧ (m = established ∨ o = established)) ∧ c = established)
      ((i = negated ∨ (m = negated ∧ o = negated)) ∨ c = negated) := by
  constructor <;> apply classify <;>
    simp only [routes, LawSource.SourceText.literalModel, LegalModel.literal,
      and_eq_established_iff, and_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff]

@[legal_model] def villageText : LegalModel (List RemedyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 75 "2"
    "乡镇人民政府应当对村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定进行指导，对其中违反法律、法规和国家政策规定，侵害妇女合法权益的内容责令改正；").literalModel
    "指导针对文件，责令改正另查其中违规且侵害妇女合法权益的内容。"
    "仅列本分句的法定效果，个案条件由下列三态模型核对。" [.guidance, .correction]

@[legal_model] def villageMap : LegalModel.EnumerationMapping villageText :=
  villageText.mapSingleExplicit
    "乡镇人民政府应当对村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定进行指导，对其中违反法律、法规和国家政策规定，侵害妇女合法权益的内容责令改正" [.guidance, .correction]

@[norm_projection] def villageProjection : LegalModel.EnumerationProjection villageText :=
  villageMap.statement .duty "乡镇人民政府"
    (decode := villageMap.decodeExact
      "对村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定进行指导，对其中违反法律、法规和国家政策规定，侵害妇女合法权益的内容责令改正"
      "乡镇人民政府应当对村民自治章程、村规民约，村民会议、村民代表会议的决定以及其他涉及村民利益事项的决定进行指导，对其中违反法律、法规和国家政策规定，侵害妇女合法权益的内容责令改正")

/-- 针对同一文件，违规和侵权针对同一内容。指导无需先确定具体受害人。 -/
@[legal_model] structure VillageReview where
  township : FactStatus
  charter : FactStatus -- 村民自治章程
  rules : FactStatus -- 村规民约
  meeting : FactStatus -- 村民会议决定
  representatives : FactStatus -- 村民代表会议决定
  otherDecision : FactStatus
  villagersInterest : FactStatus
  breach : FactStatus
  injury : FactStatus

@[legal_model] def villageDuties : LegalModel (VillageReview → FactStatus × FactStatus) :=
  villageText.reading.source.literalModel
    "四类明列文件或其他涉及村民利益事项的决定触发乡镇政府指导义务。责令改正须该内容违规且侵权。"
    "不把已经指导设为改正前提。涉及村民利益仅限定其他决定。"
    (fun r =>
      let docs := r.charter.or (r.rules.or (r.meeting.or (r.representatives.or
        (r.otherDecision.and r.villagersInterest))))
      let guide := r.township.and docs
      (guide, guide.and (r.breach.and r.injury)))
    (externalFacts := ["乡镇人民政府身份、文件类型、其他决定涉及村民利益、违反法律法规和国家政策规定的评价、侵害妇女合法权益。"])

theorem village_status (r : VillageReview) :
    let yes := r.township = established ∧ (r.charter = established ∨ r.rules = established ∨
      r.meeting = established ∨ r.representatives = established ∨
      (r.otherDecision = established ∧ r.villagersInterest = established))
    let no := r.township = negated ∨ (r.charter = negated ∧ r.rules = negated ∧
      r.meeting = negated ∧ r.representatives = negated ∧
      (r.otherDecision = negated ∨ r.villagersInterest = negated))
    statusIff (villageDuties.expected r).1 yes no ∧
    statusIff (villageDuties.expected r).2
      (yes ∧ r.breach = established ∧ r.injury = established)
      (no ∨ r.breach = negated ∨ r.injury = negated) := by
  constructor <;> apply classify <;>
    simp only [villageDuties, LawSource.SourceText.literalModel, LegalModel.literal,
      and_eq_established_iff, and_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff]

@[legal_model] def acceptanceText : LegalModel (List RemedyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 75 "2"
    "受侵害妇女向农村土地承包仲裁机构申请仲裁或者向人民法院起诉的，农村土地承包仲裁机构或者人民法院应当依法受理。").literalModel
    "申请仲裁和起诉分别对应相应机关的依法受理义务。"
    "仅列本分句的法定效果，个案条件由下列三态模型核对。" [.arbitrationAcceptance, .courtAcceptance]

@[legal_model] def acceptanceMap : LegalModel.EnumerationMapping acceptanceText :=
  acceptanceText.mapSingleExplicit
    "受侵害妇女向农村土地承包仲裁机构申请仲裁或者向人民法院起诉的，农村土地承包仲裁机构或者人民法院应当依法受理" [.arbitrationAcceptance, .courtAcceptance]

@[norm_projection] def acceptanceProjection : LegalModel.EnumerationProjection acceptanceText :=
  acceptanceMap.statement .duty "农村土地承包仲裁机构或者人民法院"
    (decode := acceptanceMap.decodeExact
      "依法受理"
      "受侵害妇女向农村土地承包仲裁机构申请仲裁或者向人民法院起诉的，农村土地承包仲裁机构或者人民法院应当依法受理")
    (prerequisites := ["受侵害妇女向农村土地承包仲裁机构申请仲裁或者向人民法院起诉"])

@[legal_model] def acceptance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  acceptanceText.reading.source.literalModel
    "受侵害妇女向哪一机关提出相应请求，就该路另核依法受理条件。"
    "不从第一款或改正命令推定受侵害妇女的适用范围。两路条件须按同一时点分别核实，包括程序排除事由。"
    (fun inScope applied sued arbitrationLaw courtLaw =>
      (inScope.and (applied.and arbitrationLaw), inScope.and (sued.and courtLaw)))
    (externalFacts := ["本句所指受侵害妇女、向农村土地承包仲裁机构申请仲裁、向人民法院起诉、仲裁与法院各自其余法定条件。"])

theorem acceptance_status (i a s x y : FactStatus) :
    statusIff (acceptance.expected i a s x y).1
      (i = established ∧ a = established ∧ x = established)
      (i = negated ∨ a = negated ∨ x = negated) ∧
    statusIff (acceptance.expected i a s x y).2
      (i = established ∧ s = established ∧ y = established)
      (i = negated ∨ s = negated ∨ y = negated) := by
  constructor <;> apply classify <;>
    simp only [acceptance, LawSource.SourceText.literalModel, LegalModel.literal,
      and_eq_established_iff, and_eq_negated_iff]

@[legal_model] def supportText : LegalModel (List RemedyClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_007", "2022-10-30"⟩ 78 "1"
    "国家机关、社会团体、企业事业单位对侵害妇女权益的行为，可以支持受侵害的妇女向人民法院起诉。").literalModel
    "国家机关、社会团体、企业事业单位可以支持受侵害的妇女起诉。"
    "仅列本分句的法定效果，个案条件由下列三态模型核对。" [.filingSupport]

@[legal_model] def supportMap : LegalModel.EnumerationMapping supportText :=
  supportText.mapSingleExplicit
    "国家机关、社会团体、企业事业单位对侵害妇女权益的行为，可以支持受侵害的妇女向人民法院起诉" [.filingSupport]

@[norm_projection] def supportProjection : LegalModel.EnumerationProjection supportText :=
  supportMap.statement .permission "国家机关、社会团体、企业事业单位"
    (decode := supportMap.decodeExact
      "支持受侵害的妇女向人民法院起诉"
      "国家机关、社会团体、企业事业单位对侵害妇女权益的行为，可以支持受侵害的妇女向人民法院起诉")
    (prerequisites := ["侵害妇女权益的行为"])

@[legal_model] def support :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  supportText.reading.source.literalModel
    "对侵害妇女权益的行为，同一支持者具有任一明列资格即可支持受侵害的妇女向法院起诉。"
    "不要求已经起诉，不推导代诉资格、公益诉权或一律应当帮助。"
    (fun injury organ association enterprise institution =>
      injury.and (organ.or (association.or (enterprise.or institution))))
    (externalFacts := ["该妇女权益受侵害、国家机关、社会团体、企业、事业单位四种资格。"])

theorem support_status (i g a e u : FactStatus) :
    statusIff (support.expected i g a e u)
      (i = established ∧ (g = established ∨ a = established ∨ e = established ∨ u = established))
      (i = negated ∨ (g = negated ∧ a = negated ∧ e = negated ∧ u = negated)) := by
  apply classify <;> simp only [support, LawSource.SourceText.literalModel, LegalModel.literal,
    and_eq_established_iff, and_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff]

/-- 同一妇女的成员身份确认权益受侵害且另核属受理句范围。企业可支持直接起诉。
仲裁申请不能替代起诉，起诉后法院的其余条件待核仍保留未定。各阶段独立核定程序条件。 -/
theorem filing_stages (other coordinator arbBefore arbAfter courtBefore : FactStatus) :
    routes.expected established established other coordinator established = (coordinator, established) ∧
    support.expected established negated negated established negated = established ∧
    acceptance.expected established established negated arbBefore courtBefore = (arbBefore, negated) ∧
    acceptance.expected established established established arbAfter undetermined =
      (arbAfter, undetermined) := by
  simp [routes, support, acceptance, LawSource.SourceText.literalModel, LegalModel.literal,
    established_and, established_or, negated_and, negated_or]

end CnLaw.Semantics.Social.WomenRightsRemedies.RemedyChannels
