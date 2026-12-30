import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《反食品浪费法》媒体、平台和内容提供者（第 22、30 条）

一次查询固定同一主体、节目或音视频信息及行为。分别认定用户行为、平台发现、
平台自身行为，分别评价两处严重性。罚款以分计，具体执法机关的职责范围外核。

中华人民共和国反食品浪费法，版别 2021-04-29，施行日 2021-04-29。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html
-/

namespace CnLaw.Semantics.FoodWaste.MediaDuties
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_model] structure Reporting where
  publicEducation : FactStatus
  positiveExamples : FactStatus
  exposureOfWaste : FactStatus
  guidance : FactStatus
  oversight : FactStatus
  truthful : FactStatus
  fair : FactStatus

/-- 在已查明新闻媒体身份且有相关宣传报道的场景，两列为五项任务和报道质量。 -/
@[legal_model] def journalism : LegalModel (Reporting → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "1"
         "新闻媒体应当开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正。"
     methods := [.literal]
     conclusion := "宣传、典型报道、曝光、引导与监督并列。宣传报道还须兼具真实性和公正性。"
     scopeNote := "只核同一考察期间的履行情况，不要求每条报道均同时承担五项任务。"
     externalFacts := ["各项履行证据，以及报道是否真实、公正。"] },
   fun r => (.all [r.publicEducation, r.positiveExamples, r.exposureOfWaste, r.guidance, r.oversight],
             r.truthful.and r.fair)⟩

@[legal_model] structure Content where
  /-- 节目或音视频信息具有宣扬量大多吃、暴饮暴食等浪费食品的内容。 -/
  promotesWaste : FactStatus
  produces : FactStatus
  publishes : FactStatus
  disseminates : FactStatus

@[legal_model] def prohibited : LegalModel (Content → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "2"
         "禁止制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息。"
     methods := [.literal]
     conclusion := "内容符合宣扬浪费的认定时，制作、发布或传播中任一行为即可触发禁令。"
     scopeNote := "据实曝光浪费现象本身不能推定为宣扬。"
     externalFacts := ["节目或音视频信息的性质，分别核实制作、发布和传播事实。"] },
   fun c => c.promotesWaste.and (c.produces.or (c.publishes.or c.disseminates))⟩

/-- 两列为应立即停止传输相关信息、应停止提供信息服务。 -/
@[legal_model] def intervention : LegalModel
    (Content → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "3"
         "网络音视频服务提供者发现用户有违反前款规定行为的，应当立即停止传输相关信息；情节严重的，应当停止提供信息服务。"
     methods := [.literal, .systematic]
     supporting := [⟨prohibited.reading.source, .relatedProvision, "用户行为须核到前款禁令。"⟩]
     conclusion := "网络音视频服务提供者发现用户违反前款即应立即停止传输，情节严重时还应停止提供服务。"
     scopeNote := "只查提供者对用户违法的处置义务。"
     externalFacts := ["用户行为、提供者身份、是否发现该行为及情节严重性。"] },
   fun user provider discovered serious =>
     let duty := provider.and (discovered.and (prohibited.expected user))
     (duty, duty.and serious)⟩

@[legal_model] structure Case where
  ownContent : Content
  radio : FactStatus
  television : FactStatus
  provider : FactStatus
  /-- 拟处理的广播电视、网信等部门对此事有相应职责。 -/
  competent : FactStatus
  refuses : FactStatus
  serious : FactStatus

/-- 三列为改正并警告、应罚款及可责令暂停相关业务或停业整顿、拟处罚款符合本档。
直接责任人员的法律责任不折算成对单位的罚款。 -/
@[legal_model] def enforcement : LegalModel (Case → Nat → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 30) "1"
         "违反本法规定，广播电台、电视台、网络音视频服务提供者制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿,对直接负责的主管人员和其他直接责任人员依法追究法律责任。"
     methods := [.literal, .systematic]
     supporting := [⟨prohibited.reading.source, .relatedProvision, "本条须另核所列主体自身行为。"⟩]
     conclusion := "所列主体自身违反禁令，由有职责部门责令改正并警告。拒不改正或情节严重触发罚款及可选停业措施。"
     scopeNote := "第二列只表示可选措施的权限条件，不强制停业。直接负责的主管人员和其他直接责任人员的责任另核。"
     externalFacts := ["主体身份、自身行为、部门职责、拒不改正、该行为的严重性。"] },
   fun c fen =>
     let base := (c.radio.or (c.television.or c.provider)).and
       ((prohibited.expected c.ownContent).and c.competent)
     let fine := base.and (c.refuses.or c.serious)
     (base, fine, fine.and (.ofBool (accepts (.band false 10000 100000) fen)))⟩

theorem journalism_criteria (r : Reporting) :
    (journalism.expected r).1 = .established ↔ r.publicEducation = .established ∧
    r.positiveExamples = .established ∧ r.exposureOfWaste = .established ∧
    r.guidance = .established ∧ r.oversight = .established := by
  simp only [journalism, FactStatus.all, FactStatus.and_eq_established_iff, and_true]

theorem quality (r : Reporting) :
    (journalism.expected r).2 = r.truthful.and r.fair := rfl

/-- 同时刻画触发与排除，余下事实组合均保留待核。 -/
theorem content_criteria (c : Content) :
    (prohibited.expected c = .established ↔ c.promotesWaste = .established ∧
      (c.produces = .established ∨ c.publishes = .established ∨ c.disseminates = .established)) ∧
    (prohibited.expected c = .negated ↔ c.promotesWaste = .negated ∨
      (c.produces = .negated ∧ c.publishes = .negated ∧ c.disseminates = .negated)) := by
  simp only [prohibited, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem response_order (u : Content) (p d s : FactStatus) :
    (intervention.expected u p d s).1 = p.and (d.and (prohibited.expected u)) ∧
    (intervention.expected u p d s).2 = (intervention.expected u p d s).1.and s :=
  ⟨rfl, rfl⟩

/-- 单独发现用户违法不能替代对平台自身行为的认定。 -/
theorem user_only (u : Content) (h : prohibited.expected u = .established)
    (c : Case) (own : prohibited.expected c.ownContent = .negated) (s : FactStatus) (n : Nat) :
    intervention.expected u .established .established s = (.established, s) ∧
    enforcement.expected c n = (.negated, .negated, .negated) := by
  simp [intervention, enforcement, h, own, FactStatus.established_and,
    FactStatus.negated_and, FactStatus.and_negated]

theorem authority_and_escalation (c : Case) (n : Nat) :
    (enforcement.expected c n).1 =
       (c.radio.or (c.television.or c.provider)).and ((prohibited.expected c.ownContent).and c.competent) ∧
    (enforcement.expected c n).2.1 = (enforcement.expected c n).1.and (c.refuses.or c.serious) :=
  ⟨rfl, rfl⟩

theorem fine_band (c : Case) (n : Nat) :
    (enforcement.expected c n).2.2 =
      if 1000000 ≤ n ∧ n ≤ 10000000 then (enforcement.expected c n).2.1 else .negated := by
  have h : accepts (.band false 10000 100000) n = true ↔
      1000000 ≤ n ∧ n ≤ 10000000 := by simp [accepts_band]
  cases hb : accepts (.band false 10000 100000) n <;>
    simp [← h, enforcement, hb, FactStatus.ofBool, FactStatus.and_established, FactStatus.and_negated]

/-- 用户一项行为已核实即可。严重性未核时保留停止服务的待定状态。 -/
example :
    intervention.expected ⟨.established, .negated, .established, .undetermined⟩
      .established .established .undetermined = (.established, .undetermined) ∧
    intervention.expected ⟨.negated, .established, .established, .established⟩
      .established .established .established = (.negated, .negated) := by decide

example :
    let c : Case := ⟨⟨.established, .established, .negated, .negated⟩,
      .negated, .negated, .established, .established, .negated, .established⟩
    enforcement.expected c 1000000 = (.established, .established, .established) ∧
    enforcement.expected c 10000001 = (.established, .established, .negated) ∧
    enforcement.expected {c with serious := .negated, refuses := .undetermined} 10000000 =
      (.established, .undetermined, .undetermined) := by decide

/-! ## 原文逐项核对

按全国语料中的规范记录分段，枚举只标识本专题的条款位置。
下列文字投影供原文对照，事实条件与后果由上文函数和定理分别核验。
-/

@[legal_model, legal_non_action] inductive Clause where
  | publicInterest
  | prohibitedContent
  | haltTransmission
  | haltService
  | providerLiability
  deriving DecidableEq, Repr

@[legal_model] def r22p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "1"
    "新闻媒体应当开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正。").literalModel
    "新闻媒体履行宣传报道、引导、监督义务，宣传报道应当真实、公正。"
    "仅定位第22条第1款的对应规范，适用条件见本模块的事实判断。" [.publicInterest]

@[legal_model] def r22p1Map : LegalModel.EnumerationMapping r22p1 :=
  r22p1.mapSingle "新闻媒体应当开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正。"

@[norm_projection] def r22p1Projection : LegalModel.EnumerationProjection r22p1 :=
  r22p1Map.statement .duty "新闻媒体"
    (decode := r22p1Map.decodeExact "开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正"
      "新闻媒体应当开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正。")

@[legal_model] def r22p2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "2"
    "禁止制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息。").literalModel
    "制作、发布、传播三类行为各受禁止。"
    "仅定位第22条第2款的对应规范，适用条件见本模块的事实判断。" [.prohibitedContent]

@[legal_model] def r22p2Map : LegalModel.EnumerationMapping r22p2 :=
  r22p2.mapSingle "禁止制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息。"

@[norm_projection] def r22p2Projection : LegalModel.EnumerationProjection r22p2 :=
  r22p2Map.statement .prohibition "任何组织和个人"
    (decode := r22p2Map.decodeExact "制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息"
      "禁止制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息。")

@[legal_model] def r22p3 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "3"
    "网络音视频服务提供者发现用户有违反前款规定行为的，应当立即停止传输相关信息；情节严重的，应当停止提供信息服务。").literalModel
    "发现用户违反前款时须立即停止传输相关信息。"
    "仅定位第22条第3款的对应规范，适用条件见本模块的事实判断。" [.haltTransmission]

@[legal_model] def r22p3Map : LegalModel.EnumerationMapping r22p3 :=
  r22p3.mapSingle "网络音视频服务提供者发现用户有违反前款规定行为的，应当立即停止传输相关信息；情节严重的，应当停止提供信息服务。"

@[norm_projection] def r22p3Projection : LegalModel.EnumerationProjection r22p3 :=
  r22p3Map.statement .duty "网络音视频服务提供者"
    (decode := r22p3Map.decodeExact "立即停止传输相关信息"
      "网络音视频服务提供者发现用户有违反前款规定行为的，应当立即停止传输相关信息；情节严重的，应当停止提供信息服务。")
    (prerequisites := ["发现用户有违反前款规定行为的"])

@[legal_model] def r22p3s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 22) "3"
    "情节严重的，应当停止提供信息服务。").literalModel
    "情节严重时还须停止提供信息服务。"
    "仅定位第22条第3款的对应规范，适用条件见本模块的事实判断。" [.haltService]

@[legal_model] def r22p3s2Map : LegalModel.EnumerationMapping r22p3s2 :=
  r22p3s2.mapSingle "情节严重的，应当停止提供信息服务。"

@[norm_projection] def r22p3s2Projection : LegalModel.EnumerationProjection r22p3s2 :=
  r22p3s2Map.statement .duty "网络音视频服务提供者"
    (decode := r22p3s2Map.decodeExact "停止提供信息服务"
      "情节严重的，应当停止提供信息服务。")
    (prerequisites := ["发现用户有违反前款规定行为且情节严重的"])

@[legal_model] def r30p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_074", "2021-04-29"⟩ (.ordinary 30) "1"
    "违反本法规定，广播电台、电视台、网络音视频服务提供者制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿,对直接负责的主管人员和其他直接责任人员依法追究法律责任。").literalModel
    "广播、电视和网络音视频主体自身违法与用户违法分开核实。"
    "仅定位第30条第1款的对应规范，适用条件见本模块的事实判断。" [.providerLiability]

@[legal_model] def r30p1Map : LegalModel.EnumerationMapping r30p1 :=
  r30p1.mapSingle "违反本法规定，广播电台、电视台、网络音视频服务提供者制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿,对直接负责的主管人员和其他直接责任人员依法追究法律责任。"

@[norm_projection] def r30p1Projection : LegalModel.EnumerationProjection r30p1 :=
  r30p1Map.statement .penalty "广播电台、电视台、网络音视频服务提供者"
    (decode := r30p1Map.decodeExact "制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿，对直接负责的主管人员和其他直接责任人员依法追究法律责任"
      "违反本法规定，广播电台、电视台、网络音视频服务提供者制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿,对直接负责的主管人员和其他直接责任人员依法追究法律责任。")
    (prerequisites := ["违反本法规定", "制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息"])
    (proceduralTiming := some "拒不改正或者情节严重时")
    (quantityConstraint := some "一万元以上十万元以下罚款")

end CnLaw.Semantics.FoodWaste.MediaDuties
