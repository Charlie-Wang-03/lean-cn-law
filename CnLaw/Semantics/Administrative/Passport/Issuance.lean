import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.PublicServices.Identity

/-!
# 《中华人民共和国护照法》签发、换补与拒发
2006-04-29 通过（权威版别 `2006-04-29`），2007-01-01 施行。https://www.nia.gov.cn/n741440/n741547/c1014017/content.html

第3、4、6、7条按证种核权限、办理材料与时限及登记项目和年限，第10、11、16条区分申请、换补渠道、宣布及效力，
第13、14条分别核当前事由与各次事件的期间。每次查同一申请或同一本证件。
未核定事实用三值，未核定年龄、日期用 none。第6条复用 `PublicServices.Identity` 的期限函数并补齐三值模型与法源绑定。
-/

namespace CnLaw.Semantics.Passport.Issuance
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "用于分解三值析取的确证条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 依次为普通、外交、公务护照。 -/
@[legal_model, legal_non_action] inductive Kind where
  | ordinary | diplomatic | service
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List Kind) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 3, "1"⟩,
       "护照分为普通护照、外交护照和公务护照。"⟩
     methods := [.literal]
     conclusion := "按三种护照分别检查签发权限。"
     scopeNote := "不含旅行证、出入境通行证。" },
   [.ordinary, .diplomatic, .service]⟩

@[legal_model] def kindTerms : LegalModel.EnumerationMapping kinds :=
  { entries := [("普通护照", [.ordinary]), ("外交护照", [.diplomatic]), ("公务护照", [.service])] }

/-- 针对同一机关核查。地方公安项含县级以上及出入境管理职能，外事项限
省、自治区、直辖市和设区的市政府外事部门。委托仅指本次签发权限。 -/
@[legal_model] structure Authority where
  ministryExitEntry : FactStatus
  localExitEntry : FactStatus
  policeMandate : FactStatus
  foreignMinistry : FactStatus
  embassyOrConsulate : FactStatus
  otherPost : FactStatus
  localForeignAffairs : FactStatus
  foreignMandate : FactStatus

/-- 输入一致性检查，统计被同时确证的互斥机关身份，不计委托事实。 -/
@[legal_model] def identities (a : Authority) : Nat :=
  [a.ministryExitEntry, a.localExitEntry, a.foreignMinistry, a.embassyOrConsulate,
    a.otherPost, a.localForeignAffairs].count .established

@[legal_model] def issuer : LegalModel (Kind → Authority → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 4, "1"⟩,
       "普通护照由公安部出入境管理机构或者公安部委托的县级以上地方人民政府公安机关出入境管理机构以及中华人民共和国驻外使馆、领馆和外交部委托的其他驻外机构签发。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2006-04-29", 4, "2"⟩,
       "外交护照由外交部签发。"⟩, .relatedProvision, "外交护照仅由外交部签发。"⟩,
       ⟨⟨⟨.registered "cn_04_048", "2006-04-29", 4, "3"⟩,
       "公务护照由外交部、中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构以及外交部委托的省、自治区、直辖市和设区的市人民政府外事部门签发。"⟩, .relatedProvision, "公务护照还涉及地方外事部门的委托。"⟩]
     conclusion := "使领馆可签普通和公务护照。其他驻外机构须有外交部委托。地方公安和地方外事分别核相应委托。"
     scopeNote := "判断法定权限类别，不推断实际管辖或是否应签发。"
     assumptions := ["单一签发机关同时被确认为数种互斥身份时，退回核实。"]
     externalFacts := ["按同一机关及所查证种核定身份、层级、职能和授权范围。相互冲突的身份材料须作未核定处理。"] },
   fun k a =>
     if identities a > 1 then .undetermined else
     let abroad := a.embassyOrConsulate.or (a.otherPost.and a.foreignMandate)
     match k with
     | .ordinary => (a.ministryExitEntry.or (a.localExitEntry.and a.policeMandate)).or abroad
     | .diplomatic => a.foreignMinistry
     | .service => (a.foreignMinistry.or abroad).or (a.localForeignAffairs.and a.foreignMandate)⟩

theorem ordinary_iff (a : Authority) (h : identities a ≤ 1) :
    issuer.expected .ordinary a = .established ↔
      (a.ministryExitEntry = .established ∨
        a.localExitEntry = .established ∧ a.policeMandate = .established) ∨
      a.embassyOrConsulate = .established ∨
        a.otherPost = .established ∧ a.foreignMandate = .established := by
  simp only [issuer, Nat.not_lt.mpr h, ↓reduceIte, either, FactStatus.and_eq_established_iff]

theorem service_iff (a : Authority) (h : identities a ≤ 1) :
    issuer.expected .service a = .established ↔
      (a.foreignMinistry = .established ∨ a.embassyOrConsulate = .established ∨
        a.otherPost = .established ∧ a.foreignMandate = .established) ∨
      a.localForeignAffairs = .established ∧ a.foreignMandate = .established := by
  simp only [issuer, Nat.not_lt.mpr h, ↓reduceIte, either, FactStatus.and_eq_established_iff]

theorem conflicting_identity (a : Authority) (k : Kind) (h : 2 ≤ identities a) :
    issuer.expected k a = .undetermined := by
  have h' : identities a > 1 := h
  simp only [issuer, h', ↓reduceIte]

/-- 仅具其他驻外机构身份时，即使受托也不取得外交护照签发权。 -/
theorem delegated_post (mandate : FactStatus) :
    let a : Authority := ⟨.negated, .negated, .negated, .negated, .negated,
      .established, .negated, mandate⟩
    kinds.expected.map (fun k => issuer.expected k a) = [mandate, .negated, mandate] := by
  cases mandate <;> rfl

@[legal_model] def termYears : LegalModel (Kind → Option Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 7, "2"⟩,
       "普通护照的有效期为：护照持有人未满十六周岁的五年，十六周岁以上的十年。"⟩
     methods := [.literal]
     conclusion := "未满与以上互补，满十六周岁当日归入十年档。复用普通护照的周岁分档。"
     scopeNote := "只返回本款规定的年数。其他证种或年龄不明不据此给出年限。"
     externalFacts := ["适用时点已满周岁数。"] },
   fun k age => if k = .ordinary then age.map PublicServices.OrdinaryPassport.years else none⟩

theorem duration_iff (k : Kind) (a n : Nat) :
    termYears.expected k (some a) = some n ↔
      k = .ordinary ∧ ((a ≤ 15 ∧ n = 5) ∨ (16 ≤ a ∧ n = 10)) := by
  cases k <;> simp [termYears, PublicServices.OrdinaryPassport.years] <;> split <;> omega

theorem no_duration_iff (k : Kind) (a : Option Nat) :
    termYears.expected k a = none ↔ k ≠ .ordinary ∨ a = none := by
  cases k <;> cases a <;> simp [termYears]

example : [15, 16, 17].map (fun a => termYears.expected .ordinary (some a)) =
    [some 5, some 10, some 10] := by decide

/-- 登记事项变更时，检查持证人是否完成本条所要求的申请。 -/
@[legal_model] def endorsement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 10, "1"⟩,
       "护照持有人所持护照的登记事项发生变更时，应当持相关证明材料，向护照签发机关申请护照变更加注。"⟩
     methods := [.literal]
     conclusion := "变更触发申请义务。核实已持证明材料且向签发机关提出变更加注申请，方确认履行。"
     scopeNote := "只核已触发且已履行这一组合，不判断是否批准。"
     externalFacts := ["登记事项变更、持相关证明、向签发机关申请加注。"] },
   fun changed proof filed => changed.and (proof.and filed)⟩

theorem endorsement_iff (c p f : FactStatus) :
    endorsement.expected c p f = .established ↔
      c = .established ∧ p = .established ∧ f = .established := by
  simp only [endorsement, FactStatus.and_eq_established_iff]

/-- 同一证件的遗失、被盗事实供换补申请及作废程序共用。 -/
@[legal_model] structure Missing where
  lost : FactStatus
  stolen : FactStatus

@[legal_model] structure Replacement where
  nearExpiry : FactStatus
  pagesNearlyUsed : FactStatus
  damaged : FactStatus
  unusable : FactStatus
  missing : Missing
  otherJustifiedNeed : FactStatus

@[legal_model] def mayApply : LegalModel (Replacement → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 11, "1"⟩,
       "有下列情形之一的，护照持有人可以按照规定申请换发或者补发护照：\n（一）护照有效期即将届满的；\n（二）护照签证页即将使用完毕的；\n（三）护照损毁不能使用的；\n（四）护照遗失或者被盗的；\n（五）有正当理由需要换发或者补发护照的其他情形。"⟩
     methods := [.literal]
     conclusion := "五项择一。损毁须达到不能使用，遗失与被盗任一即足，其他情形须有正当理由且确有换补需要。"
     scopeNote := "仅核持有人申请事由，不决定换发或补发的具体路径及结果。"
     externalFacts := ["即将届满、签证页即将用完、损毁及其后果、遗失、被盗、其他正当需要。"] },
   fun r => (r.nearExpiry.or r.pagesNearlyUsed).or
     ((r.damaged.and r.unusable).or
       ((r.missing.lost.or r.missing.stolen).or r.otherJustifiedNeed))⟩

theorem application_iff (r : Replacement) :
    mayApply.expected r = .established ↔
      (r.nearExpiry = .established ∨ r.pagesNearlyUsed = .established) ∨
      (r.damaged = .established ∧ r.unusable = .established) ∨
      (r.missing.lost = .established ∨ r.missing.stolen = .established) ∨
      r.otherJustifiedNeed = .established := by
  simp only [mayApply, either, FactStatus.and_eq_established_iff]

@[legal_model] def declarationGround : LegalModel (Missing → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 16, "1"⟩,
       "护照持有人丧失中华人民共和国国籍，或者护照遗失、被盗等情形，由护照签发机关宣布该护照作废。"⟩
     methods := [.literal]
     conclusion := "丧失国籍、遗失或被盗均触发签发机关宣布作废的规定。等字所及其他情形须另核。"
     scopeNote := "判断宣布事由，不能据此认定已经宣布。"
     externalFacts := ["同一证件的遗失或被盗、持有人丧失国籍、另有依据的其他同类情形。"] },
   fun m lossOfNationality other => (m.lost.or m.stolen).or (lossOfNationality.or other)⟩

/-- 丧失国籍、遗失、被盗或其他适格情形任一成立即可，四项都排除才否定宣布事由。 -/
theorem declaration_ground_status (m : Missing) (nationality other : FactStatus) :
    declarationGround.expected m nationality other =
      FactStatus.any [m.lost, m.stolen, nationality, other] := by
  simp [declarationGround, FactStatus.any, FactStatus.or_negated]
  cases m.lost <;> cases m.stolen <;> cases nationality <;> cases other <;> rfl

@[legal_model] def invalid : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 16, "2"⟩,
       "伪造、变造、骗取或者被签发机关宣布作废的护照无效。"⟩
     methods := [.literal]
     conclusion := "伪造、变造、骗取或签发机关已宣布作废任一成立即无效。"
     scopeNote := "只判断本款无效事由，均否定不能推出护照仍在有效期内。"
     externalFacts := ["伪造、变造、骗取、签发机关实际宣布作废。"] },
   fun forged altered fraud declared => (forged.or altered).or (fraud.or declared)⟩

theorem missing_routes (r : Replacement) (n o : FactStatus)
    (h : r.missing.lost = .established ∨ r.missing.stolen = .established) :
    mayApply.expected r = .established ∧ declarationGround.expected r.missing n o = .established := by
  simp only [application_iff, declarationGround, either, h, true_or, or_true, and_self]

theorem invalid_iff (f a b d : FactStatus) :
    invalid.expected f a b d = .established ↔
      (f = .established ∨ a = .established) ∨ b = .established ∨ d = .established := by
  simp only [invalid, either]

theorem lost_pending (n o : FactStatus) :
    declarationGround.expected ⟨.established, .negated⟩ n o = .established ∧
    invalid.expected .negated .negated .negated .undetermined = .undetermined := by
  cases n <;> cases o <;> decide

/-- 第13条同一申请的七项。第五项须核法院通知的内容，第七项须核主管部门判断。 -/
@[legal_model] structure Current where
  lacksNationality : FactStatus
  cannotProveIdentity : FactStatus
  falseApplication : FactStatus
  servingSentence : FactStatus
  civilExitNotice : FactStatus
  criminalDefendant : FactStatus
  suspect : FactStatus
  departmentFindsSecurityRisk : FactStatus
  departmentFindsMajorLoss : FactStatus

@[legal_model] def refusal : LegalModel (Current → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 13, "1"⟩,
       "申请人有下列情形之一的，护照签发机关不予签发护照：\n（一）不具有中华人民共和国国籍的；\n（二）无法证明身份的；\n（三）在申请过程中弄虚作假的；\n（四）被判处刑罚正在服刑的；\n（五）人民法院通知有未了结的民事案件不能出境的；\n（六）属于刑事案件被告人或者犯罪嫌疑人的；\n（七）国务院有关主管部门认为出境后将对国家安全造成危害或者对国家利益造成重大损失的。"⟩
     methods := [.literal]
     conclusion := "七项任一成立即不予签发。被告人与犯罪嫌疑人择一，两种主管部门判断也择一。"
     scopeNote := "仅核本条，身份举证能力待核时，不直接认定无法证明身份。"
     externalFacts := ["国籍、身份举证能力、申请造假、正在服刑、人民法院通知因未结民事案件不能出境、刑事身份、国务院有关主管部门对出境后危害或重大损失的判断。"] },
   fun c => (c.lacksNationality.or c.cannotProveIdentity).or
     ((c.falseApplication.or c.servingSentence).or
       (c.civilExitNotice.or ((c.criminalDefendant.or c.suspect).or
         (c.departmentFindsSecurityRisk.or c.departmentFindsMajorLoss))))⟩

theorem refusal_iff (c : Current) :
    refusal.expected c = .established ↔
      (c.lacksNationality = .established ∨ c.cannotProveIdentity = .established) ∨
      (c.falseApplication = .established ∨ c.servingSentence = .established) ∨
      c.civilExitNotice = .established ∨ (c.criminalDefendant = .established ∨ c.suspect = .established) ∨
      c.departmentFindsSecurityRisk = .established ∨ c.departmentFindsMajorLoss = .established := by
  simp only [refusal, either]

theorem clear_iff (c : Current) :
    refusal.expected c = .negated ↔
      (c.lacksNationality = .negated ∧ c.cannotProveIdentity = .negated) ∧
      (c.falseApplication = .negated ∧ c.servingSentence = .negated) ∧
      c.civilExitNotice = .negated ∧ (c.criminalDefendant = .negated ∧ c.suspect = .negated) ∧
      c.departmentFindsSecurityRisk = .negated ∧ c.departmentFindsMajorLoss = .negated := by
  simp only [refusal, FactStatus.or_eq_negated_iff]

/-- 一个起算事件。起算日未核或尚未发生时不给日期。末日是个案确定的最后一日。 -/
@[legal_model] structure Clock where
  start : Option Ymd
  last : Option Ymd

/-- 起日计入，按自然月计算最后一日。末日未核时只取所有合限期间的共同结论。 -/
@[legal_model] def window (today : Ymd) (clock : Clock) : FactStatus :=
  match clock.start with
  | none => .undetermined
  | some start =>
    if !today.valid || !start.valid || today.lt start then .undetermined
    else
      match start.addMonthsInclusive? 6, start.addMonthsInclusive? 36 with
      | some lo, some hi =>
        match clock.last with
        | some stop =>
          if stop.valid && lo.le stop && stop.le hi then .ofBool (today.le stop)
          else .undetermined
        | none =>
          if today.le lo then .established
          else if hi.lt today then .negated else .undetermined
      | _, _ => .undetermined

/-- 两类事件独立计期。遣返各项均指因该原因被遣返回国，不能仅据违法行为认定。 -/
@[legal_model] structure History where
  borderCrimePunished : FactStatus
  completion : Clock
  returnedForExit : FactStatus
  returnedForStay : FactStatus
  returnedForWork : FactStatus
  returnHome : Clock

@[legal_model] def temporary : LegalModel (Ymd → History → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 14, "1"⟩,
       "申请人有下列情形之一的，护照签发机关自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内不予签发护照：\n（一）因妨害国（边）境管理受到刑事处罚的；\n（二）因非法出境、非法居留、非法就业被遣返回国的。"⟩
     methods := [.literal]
     conclusion := "妨害国（边）境管理受刑事处罚按刑罚执行完毕日起算，三类遣返按被遣返回国日起算。六个月为期间下限，三年为上限，均含本数。"
     scopeNote := "各查一次事件，不为多次事件另设合并规则。起日未核、倒序、日期无效或个案末日越界时该期间未决。"
     assumptions := ["起日计入，三年按36个自然月，采用内核包含起日的月末处理。按日比较，末日计入，不推定具体裁量期限或假日顺延。"]
     externalFacts := ["核查日、处罚原因、遣返原因、对应事件的实际日期及个案末日。"] },
   fun d h => (h.borderCrimePunished.and (window d h.completion)).or
     (((h.returnedForExit.or h.returnedForStay).or h.returnedForWork).and (window d h.returnHome))⟩

theorem temporary_iff (d : Ymd) (h : History) :
    temporary.expected d h = .established ↔
      (h.borderCrimePunished = .established ∧ window d h.completion = .established) ∨
      (((h.returnedForExit = .established ∨ h.returnedForStay = .established) ∨
        h.returnedForWork = .established) ∧ window d h.returnHome = .established) := by
  simp only [temporary, either, FactStatus.and_eq_established_iff]

theorem unknown_start (d : Ymd) (stop : Option Ymd) :
    window d ⟨none, stop⟩ = .undetermined := by rfl

theorem invalid_calendar (d s : Ymd) (stop : Option Ymd)
    (h : d.valid = false ∨ s.valid = false ∨ d.lt s = true) :
    window d ⟨some s, stop⟩ = .undetermined := by
  rcases h with h | h | h <;> simp [window, h]

/-- 已知末日时，须同时通过合法日期、上下界与核查日检验。 -/
theorem known_end (d s lo hi e : Ymd)
    (hd : d.valid = true) (hs : s.valid = true) (ord : d.lt s = false)
    (l : s.addMonthsInclusive? 6 = some lo) (u : s.addMonthsInclusive? 36 = some hi) :
    window d ⟨some s, some e⟩ =
      if e.valid ∧ lo.le e ∧ e.le hi then FactStatus.ofBool (d.le e) else .undetermined := by
  simp [window, hd, hs, ord, l, u, and_assoc]

theorem unknown_end (d s lo hi : Ymd)
    (hd : d.valid = true) (hs : s.valid = true) (ord : d.lt s = false)
    (l : s.addMonthsInclusive? 6 = some lo) (u : s.addMonthsInclusive? 36 = some hi) :
    (window d ⟨some s, none⟩ = .established ↔ d.le lo = true) ∧
    (window d ⟨some s, none⟩ = .negated ↔ d.le lo = false ∧ hi.lt d = true) := by
  cases a : d.le lo <;> cases b : hi.lt d <;> simp [window, hd, hs, ord, l, u, a, b]

/-- 只合并两个拒发依据，不据此作准予决定。 -/
@[legal_model] def combined : LegalModel (Current → Ymd → History → FactStatus) :=
  ⟨{ source := temporary.reading.source
     methods := [.systematic]
     supporting := [⟨refusal.reading.source, .relatedProvision, "另核第十三条独立拒发事由。"⟩]
     conclusion := "期间届满不排除仍有其他拒发事由。"
     scopeNote := "同一核查日的当前事由及两类历史事件。正在服刑与已执行完毕如同时确证，须属不同刑罚。"
     externalFacts := ["各项证据按事件区分，同一事件矛盾材料留待核实。"] },
   fun c d h => (refusal.expected c).or (temporary.expected d h)⟩

theorem independent_bars (c : Current) (d : Ymd) (h : History) :
    (combined.expected c d h = .established ↔
      refusal.expected c = .established ∨ temporary.expected d h = .established) ∧
    (combined.expected c d h = .negated ↔
      refusal.expected c = .negated ∧ temporary.expected d h = .negated) :=
  ⟨either _ _, FactStatus.or_eq_negated_iff _ _⟩

example :
    let c : Clock := ⟨some ⟨2024, 1, 1⟩, none⟩
    [⟨2024, 6, 29⟩, ⟨2024, 6, 30⟩, ⟨2024, 7, 1⟩,
     ⟨2026, 12, 30⟩, ⟨2026, 12, 31⟩, ⟨2027, 1, 1⟩].map (fun d => window d c) =
      [.established, .established, .undetermined, .undetermined, .undetermined, .negated] := by decide

example :
    [⟨2024, 6, 29⟩, ⟨2024, 6, 30⟩, ⟨2024, 7, 1⟩, ⟨2026, 12, 30⟩,
      ⟨2026, 12, 31⟩, ⟨2027, 1, 1⟩, ⟨2025, 2, 29⟩].map
      (fun e => window ⟨2024, 7, 1⟩ ⟨some ⟨2024, 1, 1⟩, some e⟩) =
      [.undetermined, .negated, .established, .established, .established,
       .undetermined, .undetermined] := by decide

-- 刑罚执行完毕后已过最长期间，近期遣返仍可独立触发。仅变更遣返原因。
example :
    let check := fun work => temporary.expected ⟨2026, 1, 1⟩
      ⟨.established, ⟨some ⟨2022, 1, 1⟩, none⟩, .negated, .negated, work,
        ⟨some ⟨2025, 12, 31⟩, none⟩⟩
    [FactStatus.established, .undetermined, .negated].map check =
      [.established, .undetermined, .negated] := by decide

-- 交叉核对证种、三款签发权限及各后续规则的定位，防止条号漂移。
example :
    let refs := [kinds.reading.source, issuer.reading.source] ++
      issuer.reading.supporting.map (·.source) ++
      [termYears.reading.source, endorsement.reading.source, mayApply.reading.source,
       refusal.reading.source, temporary.reading.source, declarationGround.reading.source,
       invalid.reading.source]
    refs.map (fun r => (r.provision.article, r.provision.paragraph)) =
      [(3,"1"), (4,"1"), (4,"2"), (4,"3"), (7,"2"), (10,"1"), (11,"1"),
       (13,"1"), (14,"1"), (16,"1"), (16,"2")] := by decide

/-! ## 第6、7、11条补充规则模型（办理材料与时限、普通护照登记项目、换补渠道） -/

/-- 第6条第1款普通护照申请材料。国家工作人员因第5条原因出境申请时，还须按国家有关规定提交相关证明文件。 -/
@[legal_model] structure OrdinaryMaterials where
  idCard : FactStatus
  hukouBooklet : FactStatus
  recentBareheadedPhoto : FactStatus
  reasonMaterials : FactStatus
  isStateFunctionary : FactStatus
  stateFunctionaryProof : FactStatus

/-- 核查普通护照申请材料是否齐备：基础四项均须提交；若系国家工作人员须补交相关证明文件，
若已提交相关证明文件则即使国家工作人员身份未核定也不阻断齐备判断。 -/
@[legal_model] def ordinaryMaterials : LegalModel (OrdinaryMaterials → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 6, "1"⟩,
       "公民申请普通护照，应当提交本人的居民身份证、户口簿、近期免冠照片以及申请事由的相关材料。国家工作人员因本法第五条规定的原因出境申请普通护照的，还应当按照国家有关规定提交相关证明文件。"⟩
     methods := [.literal]
     conclusion := "基础四项材料缺一不可；国家工作人员另须提交相关证明文件，非国家工作人员或已提交该证明文件的均满足附加材料要求。"
     scopeNote := "仅核材料提交要件，不决定是否符合签发条件。"
     externalFacts := ["居民身份证、户口簿、近期免冠照片、申请事由材料、是否国家工作人员及国家有关规定要求的相关证明文件。"] },
   fun m =>
     let base := (m.idCard.and m.hukouBooklet).and (m.recentBareheadedPhoto.and m.reasonMaterials)
     let extra := m.isStateFunctionary.not.or m.stateFunctionaryProof
     base.and extra⟩

theorem ordinary_materials_iff (m : OrdinaryMaterials) :
    (ordinaryMaterials.expected m = .established ↔
      m.idCard = .established ∧ m.hukouBooklet = .established ∧
      m.recentBareheadedPhoto = .established ∧ m.reasonMaterials = .established ∧
      (m.isStateFunctionary = .negated ∨ m.stateFunctionaryProof = .established)) ∧
    (ordinaryMaterials.expected m = .negated ↔
      m.idCard = .negated ∨ m.hukouBooklet = .negated ∨
      m.recentBareheadedPhoto = .negated ∨ m.reasonMaterials = .negated ∨
      (m.isStateFunctionary = .established ∧ m.stateFunctionaryProof = .negated)) := by
  have hnot_est : ∀ s : FactStatus, s.not = .established ↔ s = .negated := fun s => by cases s <;> decide
  have hnot_neg : ∀ s : FactStatus, s.not = .negated ↔ s = .established := fun s => by cases s <;> decide
  simp [ordinaryMaterials, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    either, FactStatus.or_eq_negated_iff, hnot_est, hnot_neg, and_assoc, or_assoc]

/-- 第6条第2至4款普通护照15日签发、经批准延长至30日及加急及时办理核验（复用 `PublicServices.OrdinaryPassport`）。 -/
@[legal_model] def ordinaryIssuanceTimeline :
    LegalModel (PublicServices.OrdinaryPassport.Extension → Nat → Nat → Bool → Bool → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 6, "2"⟩,
       "公安机关出入境管理机构应当自收到申请材料之日起十五日内签发普通护照；"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_048", "2006-04-29", 6, "3"⟩,
         "在偏远地区或者交通不便的地区或者因特殊情况，不能按期签发护照的，经护照签发机关负责人批准，签发时间可以延长至三十日。"⟩,
        .relatedProvision, "经批准延长至三十日为总期限，不在十五日外另加三十日。"⟩,
       ⟨⟨⟨.registered "cn_04_048", "2006-04-29", 6, "4"⟩,
         "公民因合理紧急事由请求加急办理的，公安机关出入境管理机构应当及时办理。"⟩,
        .relatedProvision, "有合理紧急事由请求加急办理的，还须及时办理。"⟩]
     conclusion := "收到申请材料起15日内签发，符合法定延长条件并经负责人批准的延长至30日；存在合理紧急事由请求加急时另须及时办理。"
     scopeNote := "复用 `PublicServices.OrdinaryPassport.issuanceCheck`，不为“及时”附加法定外天数。"
     externalFacts := ["收到申请材料日、签发日、偏远/交通不便/特殊情况、不能按期签发、负责人批准、合理紧急加急请求与及时办理。"] },
   PublicServices.OrdinaryPassport.issuanceCheck⟩

theorem ordinary_issuance_timeline_iff (e : PublicServices.OrdinaryPassport.Extension)
    (receipt issueDay : Nat) (urgentRequest timelyHandling : Bool) :
    ordinaryIssuanceTimeline.expected e receipt issueDay urgentRequest timelyHandling = true ↔
      receipt ≤ issueDay ∧
      issueDay ≤ receipt + (if PublicServices.OrdinaryPassport.mayExtend e then 30 else 15) ∧
      (urgentRequest = false ∨ timelyHandling = true) := by
  simp only [ordinaryIssuanceTimeline, PublicServices.OrdinaryPassport.issuanceCheck,
    PublicServices.OrdinaryPassport.inWindow, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, and_assoc]

/-- 第6条第2款后段：对不符合规定不予签发普通护照时的书面说明理由与双轨救济告知义务。 -/
@[legal_model] def ordinaryRefusalNotice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 6, "2"⟩,
       "对不符合规定不予签发的，应当书面说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利。"⟩
     methods := [.literal]
     conclusion := "不予签发时须书面说明理由，并同时告知申请行政复议与提起行政诉讼两项救济权利；非属不予签发情形时不触发本款告知义务判断。"
     scopeNote := "仅在确认作出不予签发决定时核查告知义务履行情况，与 `PublicServices.OrdinaryPassport.refusalNotice` 一致。"
     externalFacts := ["是否作出不予签发决定、是否书面说明理由、是否告知行政复议权及行政诉讼权。"] },
   fun refused writtenReasons toldReviewRight toldSuitRight =>
     if refused = .established then
       writtenReasons.and (toldReviewRight.and toldSuitRight)
     else .undetermined⟩

theorem ordinary_refusal_notice_iff (refused written review suit : FactStatus) :
    (ordinaryRefusalNotice.expected refused written review suit = .established ↔
      refused = .established ∧ written = .established ∧ review = .established ∧ suit = .established) ∧
    (ordinaryRefusalNotice.expected refused written review suit = .negated ↔
      refused = .established ∧ (written = .negated ∨ review = .negated ∨ suit = .negated)) := by
  by_cases h : refused = .established
  · simp [ordinaryRefusalNotice, h, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [ordinaryRefusalNotice, h]

/-- 第7条第1款普通护照八项法定登记项目（较第9条第1款外交/公务护照多“签发地点”一项）。 -/
@[legal_model, legal_non_action] inductive OrdinaryPassportItem where
  | name | gender | birthDate | birthPlace | issueDate | validityPeriod | issuePlace | issuingAuthority
  deriving DecidableEq, Repr

@[legal_model] def ordinaryPassportItems : LegalModel (List OrdinaryPassportItem) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 7, "1"⟩,
       "普通护照的登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期、签发地点和签发机关。"⟩
     methods := [.literal]
     conclusion := "普通护照法定登记项目共八项，明确包含“签发地点”。"
     scopeNote := "仅列普通护照登记项目，外交护照与公务护照见第9条第1款。"
     externalFacts := ["普通护照载明的登记项目清单。"] },
   [.name, .gender, .birthDate, .birthPlace, .issueDate, .validityPeriod, .issuePlace, .issuingAuthority]⟩

@[legal_model] def ordinaryPassportItemTerms : LegalModel.EnumerationMapping ordinaryPassportItems :=
  ordinaryPassportItems.mapAtoms [
    ("姓名", .name), ("性别", .gender), ("出生日期", .birthDate), ("出生地", .birthPlace),
    ("签发日期", .issueDate), ("有效期", .validityPeriod), ("签发地点", .issuePlace),
    ("签发机关", .issuingAuthority)]

theorem ordinary_passport_items_count :
    ordinaryPassportItems.expected.length = 8 ∧
    OrdinaryPassportItem.issuePlace ∈ ordinaryPassportItems.expected := by
  decide

/-- 第11条第2款普通护照换发或补发的三类法定申请情形。 -/
@[legal_model, legal_non_action] inductive OrdinaryReplacementVenue where
  | domesticHukouPolice | abroadEmbassyOrPost | returnedOverseasTempPolice
  deriving DecidableEq, Repr

@[legal_model] def ordinaryReplacementVenues : LegalModel (List OrdinaryReplacementVenue) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 11, "2"⟩,
       "护照持有人申请换发或者补发普通护照，在国内，由本人向户籍所在地的县级以上地方人民政府公安机关出入境管理机构提出；在国外，由本人向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构提出。定居国外的中国公民回国后申请换发或者补发普通护照的，由本人向暂住地的县级以上地方人民政府公安机关出入境管理机构提出。"⟩
     methods := [.literal]
     conclusion := "普通护照换补按国内、国外、定居国外回国后三类场景区分受理机关，均须由本人提出。"
     scopeNote := "仅刻画2006年法定三类申请路径，不取代第11条第1款申请事由核查。"
     externalFacts := ["申请人所处境内外及定居状态、是否本人申请及受理机关类别。"] },
   [.domesticHukouPolice, .abroadEmbassyOrPost, .returnedOverseasTempPolice]⟩

@[legal_model] def ordinaryReplacementVenueTerms :
    LegalModel.EnumerationMapping ordinaryReplacementVenues :=
  ordinaryReplacementVenues.mapAtoms [
    ("在国内", .domesticHukouPolice),
    ("在国外", .abroadEmbassyOrPost),
    ("定居国外的中国公民回国后", .returnedOverseasTempPolice)]

@[legal_model] def ordinaryReplacementChannel :
    LegalModel (OrdinaryReplacementVenue → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨ordinaryReplacementVenues.reading,
   fun venue inPerson hukouPolice abroadPost tempPolice =>
     let organ := match venue with
       | .domesticHukouPolice => hukouPolice
       | .abroadEmbassyOrPost => abroadPost
       | .returnedOverseasTempPolice => tempPolice
     inPerson.and organ⟩

theorem ordinary_replacement_channel_iff
    (venue : OrdinaryReplacementVenue) (inPerson hukou abroad temp : FactStatus) :
    (ordinaryReplacementChannel.expected venue inPerson hukou abroad temp = .established ↔
      inPerson = .established ∧
        match venue with
        | .domesticHukouPolice => hukou = .established
        | .abroadEmbassyOrPost => abroad = .established
        | .returnedOverseasTempPolice => temp = .established) ∧
    (ordinaryReplacementChannel.expected venue inPerson hukou abroad temp = .negated ↔
      inPerson = .negated ∨
        match venue with
        | .domesticHukouPolice => hukou = .negated
        | .abroadEmbassyOrPost => abroad = .negated
        | .returnedOverseasTempPolice => temp = .negated) := by
  cases venue <;>
    simp [ordinaryReplacementChannel, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 第11条第3款：外交护照、公务护照的换发或补发按照外交部的有关规定办理。 -/
@[legal_model] def officialReplacementChannel : LegalModel (Kind → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_048", "2006-04-29", 11, "3"⟩,
       "外交护照、公务护照的换发或者补发，按照外交部的有关规定办理。"⟩
     methods := [.literal]
     conclusion := "外交护照与公务护照的换发或补发适用外交部有关规定；普通护照不适用本款。"
     scopeNote := "对普通护照返回未定，应转由第11条第2款核查。"
     externalFacts := ["待换补护照种类及是否符合外交部有关规定。"] },
   fun k followsMfaRules =>
     match k with
     | .ordinary => .undetermined
     | .diplomatic | .service => followsMfaRules⟩

theorem official_replacement_channel_iff (k : Kind) (follows : FactStatus) :
    (officialReplacementChannel.expected k follows = .established ↔
      (k = .diplomatic ∨ k = .service) ∧ follows = .established) ∧
    (officialReplacementChannel.expected k follows = .negated ↔
      (k = .diplomatic ∨ k = .service) ∧ follows = .negated) := by
  cases k <;> simp [officialReplacementChannel]

/-! ## 逐条机器核验投影（第3、4、6、7、10、11、13、14、16条）

注：
- 第3、4、6、7、10、16条全部 `CnLawNational.N` 记录结构忠实、无上游截断，均建立真实 `@[norm_projection]`；
- 第11条第1款与第14条第1款上游 `CnLawNational.N` 结构字段（`cond`/`when`/`amt`）忠实完整，但 `quote` 仅取统领句未录分项（上游部分覆盖上限），故对统领句记录建真实 `@[norm_projection]`，并以 `mapAtoms` 完整映射全部明列分项原文；
- 第13条第1款上游 `CnLawNational.N`（`i_28`）触发旧抽取器 6 项截断上限（Issue #2638），整项遗漏第（七）项“国务院有关主管部门认为出境后将对国家安全造成危害或者对国家利益造成重大损失的”，故严守忠实核验红线，不伪造缩水 `@[norm_projection]`，仅以 `art13p1FullMapping` 逐字映射全部统领句与七项原文（诚实记为 `partial`）。
-/

@[legal_model, legal_non_action] inductive IssuanceNormClause where
  | art3p1Kinds
  | art3p2MfaPromotion
  | art4p1OrdinaryIssuer
  | art4p2DiplomaticIssuer
  | art4p3ServiceIssuer
  | art6p1CitizenMaterials
  | art6p1StaffProof
  | art6p2FifteenDayIssuance
  | art6p2RefusalNotice
  | art6p3ThirtyDayExtension
  | art6p4UrgentHandling
  | art7p1OrdinaryItems
  | art7p2OrdinaryValidity
  | art7p3MpsMeasures
  | art10p1EndorsementDuty
  | art11p1ReplacementLead
  | art11p1Item1NearExpiry
  | art11p1Item2PagesUsed
  | art11p1Item3DamagedUnusable
  | art11p1Item4LostOrStolen
  | art11p1Item5OtherJustified
  | art11p2OrdinaryChannel
  | art11p3OfficialChannel
  | art13p1RefusalLead
  | art13p1Item1Nationality
  | art13p1Item2Identity
  | art13p1Item3Fraud
  | art13p1Item4ServingSentence
  | art13p1Item5CivilNotice
  | art13p1Item6CriminalStatus
  | art13p1Item7NationalSecurityOrInterest
  | art14p1TempBanLead
  | art14p1Item1BorderCrime
  | art14p1Item2Repatriation
  | art16p1CancelDeclaration
  | art16p2InvalidPassport
  deriving DecidableEq, Repr

@[legal_model] def art3p1Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 3) "1"
    "护照分为普通护照、外交护照和公务护照。").literalModel
    "第3条第1款将护照分为普通护照、外交护照和公务护照三类。"
    "仅核对第3条第1款护照分类规范。"
    [.art3p1Kinds]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit "护照分为普通护照、外交护照和公务护照" [.art3p1Kinds]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .composition "护照"
    (decode := art3p1Mapping.decodeExact
      "分为普通护照、外交护照和公务护照"
      "护照分为普通护照、外交护照和公务护照")

@[legal_model] def art3p2Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 3) "2"
    "护照由外交部通过外交途径向外国政府推介。").literalModel
    "第3条第2款规定护照由外交部通过外交途径向外国政府推介。"
    "仅核对第3条第2款对外推介职责。"
    [.art3p2MfaPromotion]

@[legal_model] def art3p2Mapping : LegalModel.EnumerationMapping art3p2Model :=
  art3p2Model.mapSingleExplicit "护照由外交部通过外交途径向外国政府推介" [.art3p2MfaPromotion]

@[norm_projection] def art3p2Projection : LegalModel.EnumerationProjection art3p2Model :=
  art3p2Mapping.statement .duty "外交部"
    (decode := art3p2Mapping.decodeExact
      "通过外交途径向外国政府推介护照"
      "护照由外交部通过外交途径向外国政府推介")

@[legal_model] def art4p1Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 4) "1"
    "普通护照由公安部出入境管理机构或者公安部委托的县级以上地方人民政府公安机关出入境管理机构以及中华人民共和国驻外使馆、领馆和外交部委托的其他驻外机构签发。").literalModel
    "第4条第1款规定普通护照的境内公安出入境与驻外机构签发权限。"
    "仅核对第4条第1款普通护照签发权限。"
    [.art4p1OrdinaryIssuer]

@[legal_model] def art4p1Mapping : LegalModel.EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit
    "普通护照由公安部出入境管理机构或者公安部委托的县级以上地方人民政府公安机关出入境管理机构以及中华人民共和国驻外使馆、领馆和外交部委托的其他驻外机构签发"
    [.art4p1OrdinaryIssuer]

@[norm_projection] def art4p1Projection : LegalModel.EnumerationProjection art4p1Model :=
  art4p1Mapping.statement .authority
    "公安部出入境管理机构、公安部委托的县级以上地方人民政府公安机关出入境管理机构、中华人民共和国驻外使馆、领馆和外交部委托的其他驻外机构"
    (decode := art4p1Mapping.decodeExact
      "签发普通护照"
      "普通护照由公安部出入境管理机构或者公安部委托的县级以上地方人民政府公安机关出入境管理机构以及中华人民共和国驻外使馆、领馆和外交部委托的其他驻外机构签发")

@[legal_model] def art4p2Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 4) "2"
    "外交护照由外交部签发。").literalModel
    "第4条第2款规定外交护照由外交部专属签发。"
    "仅核对第4条第2款外交护照签发权限。"
    [.art4p2DiplomaticIssuer]

@[legal_model] def art4p2Mapping : LegalModel.EnumerationMapping art4p2Model :=
  art4p2Model.mapSingleExplicit "外交护照由外交部签发" [.art4p2DiplomaticIssuer]

@[norm_projection] def art4p2Projection : LegalModel.EnumerationProjection art4p2Model :=
  art4p2Mapping.statement .authority "外交部"
    (decode := art4p2Mapping.decodeExact "签发外交护照" "外交护照由外交部签发")

@[legal_model] def art4p3Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 4) "3"
    "公务护照由外交部、中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构以及外交部委托的省、自治区、直辖市和设区的市人民政府外事部门签发。").literalModel
    "第4条第3款规定公务护照由外交部、驻外机构及受委托地方外事部门签发。"
    "仅核对第4条第3款公务护照签发权限。"
    [.art4p3ServiceIssuer]

@[legal_model] def art4p3Mapping : LegalModel.EnumerationMapping art4p3Model :=
  art4p3Model.mapSingleExplicit
    "公务护照由外交部、中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构以及外交部委托的省、自治区、直辖市和设区的市人民政府外事部门签发"
    [.art4p3ServiceIssuer]

@[norm_projection] def art4p3Projection : LegalModel.EnumerationProjection art4p3Model :=
  art4p3Mapping.statement .authority
    "外交部、中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构以及外交部委托的省、自治区、直辖市和设区的市人民政府外事部门"
    (decode := art4p3Mapping.decodeExact
      "签发公务护照"
      "公务护照由外交部、中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构以及外交部委托的省、自治区、直辖市和设区的市人民政府外事部门签发")

@[legal_model] def art6p1CitizenModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 6) "1"
    "公民申请普通护照，应当提交本人的居民身份证、户口簿、近期免冠照片以及申请事由的相关材料。").literalModel
    "第6条第1款前句规定公民申请普通护照应当提交四项基础材料。"
    "仅核对第6条第1款前句基础材料提交义务。"
    [.art6p1CitizenMaterials]

@[legal_model] def art6p1CitizenMapping : LegalModel.EnumerationMapping art6p1CitizenModel :=
  art6p1CitizenModel.mapSingleExplicit
    "公民申请普通护照，应当提交本人的居民身份证、户口簿、近期免冠照片以及申请事由的相关材料"
    [.art6p1CitizenMaterials]

@[norm_projection] def art6p1CitizenProjection : LegalModel.EnumerationProjection art6p1CitizenModel :=
  art6p1CitizenMapping.statement .duty "公民"
    (decode := art6p1CitizenMapping.decodeExact
      "提交本人的居民身份证、户口簿、近期免冠照片以及申请事由的相关材料"
      "公民申请普通护照，应当提交本人的居民身份证、户口簿、近期免冠照片以及申请事由的相关材料")
    (prerequisites := ["申请普通护照"])

@[legal_model] def art6p1StaffModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 6) "1"
    "国家工作人员因本法第五条规定的原因出境申请普通护照的，还应当按照国家有关规定提交相关证明文件。").literalModel
    "第6条第1款后句规定国家工作人员因第5条原因出境申请普通护照的附加证明义务。"
    "仅核对第6条第1款后句国家工作人员附加证明义务。"
    [.art6p1StaffProof]

@[legal_model] def art6p1StaffMapping : LegalModel.EnumerationMapping art6p1StaffModel :=
  art6p1StaffModel.mapSingleExplicit
    "国家工作人员因本法第五条规定的原因出境申请普通护照的，还应当按照国家有关规定提交相关证明文件"
    [.art6p1StaffProof]

@[norm_projection] def art6p1StaffProjection : LegalModel.EnumerationProjection art6p1StaffModel :=
  art6p1StaffMapping.statement .duty "国家工作人员"
    (decode := art6p1StaffMapping.decodeExact
      "按照国家有关规定提交相关证明文件"
      "国家工作人员因本法第五条规定的原因出境申请普通护照的，还应当按照国家有关规定提交相关证明文件")
    (prerequisites := ["因本法第五条规定的原因出境申请普通护照"])

@[legal_model] def art6p2IssueModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 6) "2"
    "公安机关出入境管理机构应当自收到申请材料之日起十五日内签发普通护照；").literalModel
    "第6条第2款前句规定公安机关出入境管理机构15日签发普通护照期限。"
    "仅核对第6条第2款前句15日签发程序。"
    [.art6p2FifteenDayIssuance]

@[legal_model] def art6p2IssueMapping : LegalModel.EnumerationMapping art6p2IssueModel :=
  art6p2IssueModel.mapSingleExplicit
    "公安机关出入境管理机构应当自收到申请材料之日起十五日内签发普通护照"
    [.art6p2FifteenDayIssuance]

@[norm_projection] def art6p2IssueProjection : LegalModel.EnumerationProjection art6p2IssueModel :=
  art6p2IssueMapping.statement .procedure "公安机关出入境管理机构"
    (decode := art6p2IssueMapping.decodeExact
      "自收到申请材料之日起十五日内签发普通护照"
      "公安机关出入境管理机构应当自收到申请材料之日起十五日内签发普通护照")
    (proceduralTiming := some "自收到申请材料之日起十五日内")
    (quantityConstraint := some "十五日")

@[legal_model] def art6p2RefusalModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 6) "2"
    "对不符合规定不予签发的，应当书面说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利。").literalModel
    "第6条第2款后句规定不予签发时的书面说明理由与复议诉讼告知义务。"
    "仅核对第6条第2款后句拒发说明及救济告知义务。"
    [.art6p2RefusalNotice]

@[legal_model] def art6p2RefusalMapping : LegalModel.EnumerationMapping art6p2RefusalModel :=
  art6p2RefusalModel.mapSingleExplicit
    "对不符合规定不予签发的，应当书面说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利"
    [.art6p2RefusalNotice]

@[norm_projection] def art6p2RefusalProjection : LegalModel.EnumerationProjection art6p2RefusalModel :=
  art6p2RefusalMapping.statement .duty "公安机关出入境管理机构"
    (decode := art6p2RefusalMapping.decodeExact
      "书面说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利"
      "对不符合规定不予签发的，应当书面说明理由，并告知申请人享有依法申请行政复议或者提起行政诉讼的权利")
    (prerequisites := ["对不符合规定不予签发"])

@[legal_model] def art6p3ExtendModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 6) "3"
    "在偏远地区或者交通不便的地区或者因特殊情况，不能按期签发护照的，经护照签发机关负责人批准，签发时间可以延长至三十日。").literalModel
    "第6条第3款规定偏远、交通不便或特殊情况下经负责人批准延长至30日。"
    "仅核对第6条第3款签发延期程序。"
    [.art6p3ThirtyDayExtension]

@[legal_model] def art6p3ExtendMapping : LegalModel.EnumerationMapping art6p3ExtendModel :=
  art6p3ExtendModel.mapSingleExplicit
    "在偏远地区或者交通不便的地区或者因特殊情况，不能按期签发护照的，经护照签发机关负责人批准，签发时间可以延长至三十日"
    [.art6p3ThirtyDayExtension]

@[norm_projection] def art6p3ExtendProjection : LegalModel.EnumerationProjection art6p3ExtendModel :=
  art6p3ExtendMapping.statement .procedure "护照签发机关"
    (decode := art6p3ExtendMapping.decodeExact
      "签发时间可以延长至三十日"
      "在偏远地区或者交通不便的地区或者因特殊情况，不能按期签发护照的，经护照签发机关负责人批准，签发时间可以延长至三十日")
    (prerequisites := ["在偏远地区或者交通不便的地区或者因特殊情况，不能按期签发护照", "经护照签发机关负责人批准"])
    (quantityConstraint := some "三十日")

@[legal_model] def art6p4UrgentModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 6) "4"
    "公民因合理紧急事由请求加急办理的，公安机关出入境管理机构应当及时办理。").literalModel
    "第6条第4款规定公民因合理紧急事由请求加急办理时公安机关出入境管理机构应当及时办理。"
    "仅核对第6条第4款加急办理义务。"
    [.art6p4UrgentHandling]

@[legal_model] def art6p4UrgentMapping : LegalModel.EnumerationMapping art6p4UrgentModel :=
  art6p4UrgentModel.mapSingleExplicit
    "公民因合理紧急事由请求加急办理的，公安机关出入境管理机构应当及时办理"
    [.art6p4UrgentHandling]

@[norm_projection] def art6p4UrgentProjection : LegalModel.EnumerationProjection art6p4UrgentModel :=
  art6p4UrgentMapping.statement .duty "公安机关出入境管理机构"
    (decode := art6p4UrgentMapping.decodeExact
      "及时办理加急办理请求"
      "公民因合理紧急事由请求加急办理的，公安机关出入境管理机构应当及时办理")
    (prerequisites := ["公民因合理紧急事由请求加急办理"])

@[legal_model] def art7p1Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 7) "1"
    "普通护照的登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期、签发地点和签发机关。").literalModel
    "第7条第1款规定普通护照的八项法定登记项目。"
    "仅核对第7条第1款登记项目构成。"
    [.art7p1OrdinaryItems]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit
    "普通护照的登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期、签发地点和签发机关"
    [.art7p1OrdinaryItems]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .composition "普通护照"
    (decode := art7p1Mapping.decodeExact
      "登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期、签发地点和签发机关"
      "普通护照的登记项目包括：护照持有人的姓名、性别、出生日期、出生地，护照的签发日期、有效期、签发地点和签发机关")

@[legal_model] def art7p2Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 7) "2"
    "普通护照的有效期为：护照持有人未满十六周岁的五年，十六周岁以上的十年。").literalModel
    "第7条第2款按持有人是否年满十六周岁规定普通护照五年与十年有效期。"
    "仅核对第7条第2款有效期分档。"
    [.art7p2OrdinaryValidity]

@[legal_model] def art7p2Mapping : LegalModel.EnumerationMapping art7p2Model :=
  art7p2Model.mapSingleExplicit
    "普通护照的有效期为：护照持有人未满十六周岁的五年，十六周岁以上的十年"
    [.art7p2OrdinaryValidity]

@[norm_projection] def art7p2Projection : LegalModel.EnumerationProjection art7p2Model :=
  art7p2Mapping.statement .composition "普通护照"
    (decode := art7p2Mapping.decodeExact
      "有效期为：护照持有人未满十六周岁的五年，十六周岁以上的十年"
      "普通护照的有效期为：护照持有人未满十六周岁的五年，十六周岁以上的十年")
    (quantityConstraint := some "未满十六周岁：五年；十六周岁以上：十年")

@[legal_model] def art7p3Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 7) "3"
    "普通护照的具体签发办法，由公安部规定。").literalModel
    "第7条第3款授权公安部规定普通护照的具体签发办法。"
    "仅核对第7条第3款规章制定授权。"
    [.art7p3MpsMeasures]

@[legal_model] def art7p3Mapping : LegalModel.EnumerationMapping art7p3Model :=
  art7p3Model.mapSingleExplicit "普通护照的具体签发办法，由公安部规定" [.art7p3MpsMeasures]

@[norm_projection] def art7p3Projection : LegalModel.EnumerationProjection art7p3Model :=
  art7p3Mapping.statement .authority "公安部"
    (decode := art7p3Mapping.decodeExact
      "规定普通护照的具体签发办法"
      "普通护照的具体签发办法，由公安部规定")

@[legal_model] def art10p1Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 10) "1"
    "护照持有人所持护照的登记事项发生变更时，应当持相关证明材料，向护照签发机关申请护照变更加注。").literalModel
    "第10条规定护照登记事项变更时持有人申请变更加注的义务。"
    "仅核对第10条第1款变更加注义务。"
    [.art10p1EndorsementDuty]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit
    "护照持有人所持护照的登记事项发生变更时，应当持相关证明材料，向护照签发机关申请护照变更加注"
    [.art10p1EndorsementDuty]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .duty "护照持有人"
    (decode := art10p1Mapping.decodeExact
      "持相关证明材料，向护照签发机关申请护照变更加注"
      "护照持有人所持护照的登记事项发生变更时，应当持相关证明材料，向护照签发机关申请护照变更加注")
    (prerequisites := ["所持护照的登记事项发生变更"])

@[legal_model] def art11p1LeadModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 11) "1"
    "有下列情形之一的，护照持有人可以按照规定申请换发或者补发护照：").literalModel
    "第11条第1款规定五类情形下护照持有人可申请换发或补发护照。"
    "核对第11条第1款上游统领句记录；五项明列子项由 `art11p1ItemsMapping` 逐字映射。"
    [.art11p1ReplacementLead]

@[legal_model] def art11p1LeadMapping : LegalModel.EnumerationMapping art11p1LeadModel :=
  art11p1LeadModel.mapSingleExplicit
    "有下列情形之一的，护照持有人可以按照规定申请换发或者补发护照"
    [.art11p1ReplacementLead]

@[norm_projection] def art11p1LeadProjection : LegalModel.EnumerationProjection art11p1LeadModel :=
  art11p1LeadMapping.statement .permission "护照持有人"
    (decode := art11p1LeadMapping.decodeExact
      "可以按照规定申请换发或者补发护照"
      "有下列情形之一的，护照持有人可以按照规定申请换发或者补发护照")
    (prerequisites := ["有下列情形之一的：护照有效期即将届满的；护照签证页即将使用完毕的；护照损毁不能使用的；护照遗失或者被盗的；有正当理由需要换发或者补发护照的其他情形"])

@[legal_model] def art11p1ItemsModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 11) "1"
    "有下列情形之一的，护照持有人可以按照规定申请换发或者补发护照：\n（一）护照有效期即将届满的；\n（二）护照签证页即将使用完毕的；\n（三）护照损毁不能使用的；\n（四）护照遗失或者被盗的；\n（五）有正当理由需要换发或者补发护照的其他情形。").literalModel
    "第11条第1款五项换发或补发护照法定事由原文映射。"
    "补齐上游 `CnLawNational.N` 引文截断的五项子项原文字符映射，供整条核验核查。"
    [.art11p1Item1NearExpiry, .art11p1Item2PagesUsed, .art11p1Item3DamagedUnusable,
     .art11p1Item4LostOrStolen, .art11p1Item5OtherJustified]

@[legal_model] def art11p1ItemsMapping : LegalModel.EnumerationMapping art11p1ItemsModel :=
  art11p1ItemsModel.mapAtoms [
    ("护照有效期即将届满的", .art11p1Item1NearExpiry),
    ("护照签证页即将使用完毕的", .art11p1Item2PagesUsed),
    ("护照损毁不能使用的", .art11p1Item3DamagedUnusable),
    ("护照遗失或者被盗的", .art11p1Item4LostOrStolen),
    ("有正当理由需要换发或者补发护照的其他情形", .art11p1Item5OtherJustified)]

@[legal_model] def art11p2Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 11) "2"
    "护照持有人申请换发或者补发普通护照，在国内，由本人向户籍所在地的县级以上地方人民政府公安机关出入境管理机构提出；在国外，由本人向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构提出。定居国外的中国公民回国后申请换发或者补发普通护照的，由本人向暂住地的县级以上地方人民政府公安机关出入境管理机构提出。").literalModel
    "第11条第2款规定普通护照换补在国内、国外及定居国外回国后的受理机关。"
    "仅核对第11条第2款普通护照换补受理渠道。"
    [.art11p2OrdinaryChannel]

@[legal_model] def art11p2Mapping : LegalModel.EnumerationMapping art11p2Model :=
  art11p2Model.mapSingleExplicit
    "护照持有人申请换发或者补发普通护照，在国内，由本人向户籍所在地的县级以上地方人民政府公安机关出入境管理机构提出；在国外，由本人向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构提出。定居国外的中国公民回国后申请换发或者补发普通护照的，由本人向暂住地的县级以上地方人民政府公安机关出入境管理机构提出"
    [.art11p2OrdinaryChannel]

@[norm_projection] def art11p2Projection : LegalModel.EnumerationProjection art11p2Model :=
  art11p2Mapping.statement .procedure "护照持有人"
    (decode := art11p2Mapping.decodeExact
      "在国内，由本人向户籍所在地的县级以上地方人民政府公安机关出入境管理机构提出；在国外，由本人向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构提出。定居国外的中国公民回国后申请换发或者补发普通护照的，由本人向暂住地的县级以上地方人民政府公安机关出入境管理机构提出"
      "护照持有人申请换发或者补发普通护照，在国内，由本人向户籍所在地的县级以上地方人民政府公安机关出入境管理机构提出；在国外，由本人向中华人民共和国驻外使馆、领馆或者外交部委托的其他驻外机构提出。定居国外的中国公民回国后申请换发或者补发普通护照的，由本人向暂住地的县级以上地方人民政府公安机关出入境管理机构提出")
    (prerequisites := ["申请换发或者补发普通护照"])

@[legal_model] def art11p3Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 11) "3"
    "外交护照、公务护照的换发或者补发，按照外交部的有关规定办理。").literalModel
    "第11条第3款规定外交护照、公务护照换发或补发按外交部有关规定办理。"
    "仅核对第11条第3款外交与公务护照换补程序。"
    [.art11p3OfficialChannel]

@[legal_model] def art11p3Mapping : LegalModel.EnumerationMapping art11p3Model :=
  art11p3Model.mapSingleExplicit
    "外交护照、公务护照的换发或者补发，按照外交部的有关规定办理"
    [.art11p3OfficialChannel]

@[norm_projection] def art11p3Projection : LegalModel.EnumerationProjection art11p3Model :=
  art11p3Mapping.statement .procedure "外交护照、公务护照的换发或者补发"
    (decode := art11p3Mapping.decodeExact
      "按照外交部的有关规定办理"
      "外交护照、公务护照的换发或者补发，按照外交部的有关规定办理")

-- 第13条第1款：上游 `CnLawNational.N` (`i_28`) 因旧6项上限缺陷遗漏第（七）项（Issue #2638），
-- 故不建失真 `@[norm_projection]`，保留全部统领句与七项逐字映射。
@[legal_model] def art13p1FullModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 13) "1"
    "申请人有下列情形之一的，护照签发机关不予签发护照：\n（一）不具有中华人民共和国国籍的；\n（二）无法证明身份的；\n（三）在申请过程中弄虚作假的；\n（四）被判处刑罚正在服刑的；\n（五）人民法院通知有未了结的民事案件不能出境的；\n（六）属于刑事案件被告人或者犯罪嫌疑人的；\n（七）国务院有关主管部门认为出境后将对国家安全造成危害或者对国家利益造成重大损失的。").literalModel
    "第13条第1款规定七项法定不予签发护照事由。"
    "因上游 `CnLawNational.N` 抽取记录 `i_28` 遗漏第（七）项且截断全部子项引文，本映射保留全部七项原文供诚实 `partial` 核查，不伪造缩水投影。"
    [.art13p1RefusalLead, .art13p1Item1Nationality, .art13p1Item2Identity,
     .art13p1Item3Fraud, .art13p1Item4ServingSentence, .art13p1Item5CivilNotice,
     .art13p1Item6CriminalStatus, .art13p1Item7NationalSecurityOrInterest]

@[legal_model] def art13p1FullMapping : LegalModel.EnumerationMapping art13p1FullModel :=
  art13p1FullModel.mapAtoms [
    ("申请人有下列情形之一的，护照签发机关不予签发护照", .art13p1RefusalLead),
    ("不具有中华人民共和国国籍的", .art13p1Item1Nationality),
    ("无法证明身份的", .art13p1Item2Identity),
    ("在申请过程中弄虚作假的", .art13p1Item3Fraud),
    ("被判处刑罚正在服刑的", .art13p1Item4ServingSentence),
    ("人民法院通知有未了结的民事案件不能出境的", .art13p1Item5CivilNotice),
    ("属于刑事案件被告人或者犯罪嫌疑人的", .art13p1Item6CriminalStatus),
    ("国务院有关主管部门认为出境后将对国家安全造成危害或者对国家利益造成重大损失的", .art13p1Item7NationalSecurityOrInterest)]

@[legal_model] def art14p1LeadModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 14) "1"
    "申请人有下列情形之一的，护照签发机关自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内不予签发护照：").literalModel
    "第14条第1款规定两类情形自刑罚执行完毕或遣返回国起六个月至三年以内不予签发护照。"
    "核对第14条第1款上游统领句记录；两项明列事由由 `art14p1ItemsMapping` 逐字映射。"
    [.art14p1TempBanLead]

@[legal_model] def art14p1LeadMapping : LegalModel.EnumerationMapping art14p1LeadModel :=
  art14p1LeadModel.mapSingleExplicit
    "申请人有下列情形之一的，护照签发机关自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内不予签发护照"
    [.art14p1TempBanLead]

@[norm_projection] def art14p1LeadProjection : LegalModel.EnumerationProjection art14p1LeadModel :=
  art14p1LeadMapping.statement .prohibition "护照签发机关"
    (decode := art14p1LeadMapping.decodeExact
      "不予签发护照"
      "申请人有下列情形之一的，护照签发机关自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内不予签发护照")
    (prerequisites := ["因妨害国（边）境管理受到刑事处罚", "因非法出境、非法居留、非法就业被遣返回国"])
    (proceduralTiming := some "自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内")
    (quantityConstraint := some "六个月至三年")

@[legal_model] def art14p1ItemsModel : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 14) "1"
    "申请人有下列情形之一的，护照签发机关自其刑罚执行完毕或者被遣返回国之日起六个月至三年以内不予签发护照：\n（一）因妨害国（边）境管理受到刑事处罚的；\n（二）因非法出境、非法居留、非法就业被遣返回国的。").literalModel
    "第14条第1款两项限期不予签发事由原文映射。"
    "补齐上游 `CnLawNational.N` 引文截断的两项子项原文字符映射。"
    [.art14p1Item1BorderCrime, .art14p1Item2Repatriation]

@[legal_model] def art14p1ItemsMapping : LegalModel.EnumerationMapping art14p1ItemsModel :=
  art14p1ItemsModel.mapAtoms [
    ("因妨害国（边）境管理受到刑事处罚的", .art14p1Item1BorderCrime),
    ("因非法出境、非法居留、非法就业被遣返回国的", .art14p1Item2Repatriation)]

@[legal_model] def art16p1Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 16) "1"
    "护照持有人丧失中华人民共和国国籍，或者护照遗失、被盗等情形，由护照签发机关宣布该护照作废。").literalModel
    "第16条第1款规定丧失国籍、护照遗失、被盗等情形由护照签发机关宣布作废。"
    "仅核对第16条第1款宣布护照作废职权。"
    [.art16p1CancelDeclaration]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Model :=
  art16p1Model.mapSingleExplicit
    "护照持有人丧失中华人民共和国国籍，或者护照遗失、被盗等情形，由护照签发机关宣布该护照作废"
    [.art16p1CancelDeclaration]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .authority "护照签发机关"
    (decode := art16p1Mapping.decodeExact
      "宣布该护照作废"
      "护照持有人丧失中华人民共和国国籍，或者护照遗失、被盗等情形，由护照签发机关宣布该护照作废")
    (prerequisites := ["护照持有人丧失中华人民共和国国籍", "护照遗失", "护照被盗"])

@[legal_model] def art16p2Model : LegalModel (List IssuanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_048", "2006-04-29"⟩ (.ordinary 16) "2"
    "伪造、变造、骗取或者被签发机关宣布作废的护照无效。").literalModel
    "第16条第2款规定伪造、变造、骗取或被签发机关宣布作废的护照无效。"
    "仅核对第16条第2款护照无效法律效果。"
    [.art16p2InvalidPassport]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Model :=
  art16p2Model.mapSingleExplicit
    "伪造、变造、骗取或者被签发机关宣布作废的护照无效"
    [.art16p2InvalidPassport]

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Model :=
  art16p2Mapping.statement .effect "护照"
    (decode := art16p2Mapping.decodeExact
      "无效"
      "伪造、变造、骗取或者被签发机关宣布作废的护照无效")
    (prerequisites := ["伪造的护照", "变造的护照", "骗取的护照", "被签发机关宣布作废的护照"])

end CnLaw.Semantics.Passport.Issuance
