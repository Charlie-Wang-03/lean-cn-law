import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Administrative.PublicServices.Identity
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国居民身份证法》申领、换补、发放、查验及信息泄露责任
中华人民共和国居民身份证法，版别 2011-10-29（2011年10月29日修正，2012-01-01起施行）。
第2、7、11条核一般申领、换领、更正换发、交回原证、遗失补领与户口迁移住址机读记载，
第3条第3款与第12条核指纹登记、办证时限与临时居民身份证，第15条区分查验、拒查处置与扣押禁令，
第19条核工作人员与单位泄露信息责任及致害民事责任。每次核同一人、同一事件。
https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/203777/index.html
事实冲突在对应输入记未定。否定单项条件只表示该项不成立。
-/

namespace CnLaw.Semantics.IdentityCard.Procedures
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.Semantics.PublicServices.ResidentCard
open CnLaw.Semantics.FixedFine

@[legal_auxiliary "展开三值析取的确证条件，供各条证明共用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第一分量查一般申领义务，第二分量查自愿申领时的监护人代办要求。 -/
@[legal_model] def filing : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 2) "1" "居住在中华人民共和国境内的年满十六周岁的中国公民，应当依照本法的规定申请领取居民身份证；未满十六周岁的中国公民，可以依照本法的规定申请领取居民身份证。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 7) "2" "未满十六周岁的公民，由监护人代为申请领取居民身份证。", .relatedProvision, "自愿申领的办理人。"⟩]
     conclusion := "年满含本数。未满时可自愿申领，一旦选择申领由监护人代办。"
     scopeNote := "限境内居住中国公民的一般首次申领，不判断定居登记等特殊情形。"
     externalFacts := ["主体范围、已满周岁、自愿申领意愿。"] },
   fun resident age willing =>
     match resident, age with
     | .established, some a =>
       match application a with
       | .required => (.established, .negated)
       | .voluntaryByGuardian => (.negated, willing)
     | _, _ => (.undetermined, .undetermined)⟩

/-- 境内居民申领以十六周岁为界，未满时按意愿核监护人代办，范围或年龄未明则两项待核。 -/
theorem filing_status (r : FactStatus) (age : Option Nat) (w : FactStatus) :
    filing.expected r age w =
      if r = .established then
        match age with
        | none => (.undetermined, .undetermined)
        | some a => if 16 ≤ a then (.established, .negated) else (.negated, w)
      else (.undetermined, .undetermined) := by
  cases r <;> cases age <;> first | rfl | (simp [filing, application]; split <;> simp_all)

theorem filing_routes (r w : FactStatus) (age : Option Nat) :
    ( (filing.expected r age w).1 = .established ↔
      r = .established ∧ ∃ a, age = some a ∧ 16 ≤ a ) ∧
    ( (filing.expected r age w).2 = .established ↔
      r = .established ∧ w = .established ∧ ∃ a, age = some a ∧ a < 16 ) ∧
    ( (filing.expected r age w).1 = .undetermined ↔ r ≠ .established ∨ age = none ) := by
  cases r <;> cases age <;> simp [filing, application]
  split <;> simp_all <;> omega

/-- 起点为经核定的年满十六周岁之日。 -/
@[legal_model] def filingEnd : LegalModel (Ymd → Option Ymd) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 7) "1" "公民应当自年满十六周岁之日起三个月内，向常住户口所在地的公安机关申请领取居民身份证。"
     methods := [.literal]
     conclusion := "按三个公历月求最后一日，内含末日。"
     assumptions := ["采用不计起日的对应日算法，无对应日取月末。"]
     scopeNote := "只算一般申领的原始末日，不判受理地点或假日顺延。" },
   fun start => start.addMonthsClamped? 3⟩

theorem filing_end_spec (d : Ymd) :
    (filingEnd.expected d = none ↔ d.valid = false) ∧
    (∀ e, filingEnd.expected d = some e →
      e.valid = true ∧ d.toOrdinal < e.toOrdinal ∧ e.day = min d.day (daysInMonth e.year e.month)) := by
  constructor
  · simp [filingEnd, Ymd.addMonthsClamped?]
  intro e h
  change d.addMonthsClamped? 3 = some e at h
  refine ⟨(addMonthsClamped?_valid h).2, ?_, ?_⟩
  · exact addMonthsClamped?_strict_gt (by decide : 1 ≤ 3) h
  · unfold Ymd.addMonthsClamped? at h
    split at h <;> cases h <;> rfl

/-- 以实际申请日比较，生日当天申请也未超过期限。更早的申请不在这一义务期间内。 -/
@[legal_model] def inWindow : LegalModel (Ymd → Ymd → FactStatus) :=
  ⟨{ source := filingEnd.reading.source
     methods := [.literal]
     conclusion := "年满之日起可办，末日仍在三个月内。"
     scopeNote := "限第七条第一款一般申请期间。日期无效或事件早于年满日不判逾期。" },
   fun start filed =>
     match filingEnd.expected start with
     | none => .undetermined
     | some last =>
       if filed.valid && start.toOrdinal ≤ filed.toOrdinal then
         if filed.toOrdinal ≤ last.toOrdinal then .established else .negated
       else .undetermined⟩

theorem window_limits (s f : Ymd) :
    (inWindow.expected s f = .established ↔
      f.valid = true ∧ s.toOrdinal ≤ f.toOrdinal ∧
      ∃ e, filingEnd.expected s = some e ∧ f.toOrdinal ≤ e.toOrdinal) ∧
    (inWindow.expected s f = .undetermined ↔
      s.valid = false ∨ f.valid = false ∨ f.toOrdinal < s.toOrdinal) := by
  have hv := (filing_end_spec s).1
  cases he : filingEnd.expected s <;> simp [inWindow, he] at * <;> grind

example : filingEnd.expected ⟨2023, 11, 30⟩ = some ⟨2024, 2, 29⟩ := by decide
example : filingEnd.expected ⟨2025, 2, 29⟩ = none := by decide

/-- 第11条第1款公民应当换领新证的四类法定事由。 -/
@[legal_model, legal_non_action] inductive RenewalGround where
  | newGeneration
  | expired
  | nameChanged
  | severelyDamaged
  deriving DecidableEq, Repr

@[legal_model] def renewalGrounds : LegalModel (List RenewalGround) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
         "国家决定换发新一代居民身份证、居民身份证有效期满、公民姓名变更或者证件严重损坏不能辨认"
     methods := [.literal]
     conclusion := "四类换领事由各自独立触发换领要求。"
     scopeNote := "仅列第十一条第一款前段明列的四类换领事由，不含登记项目错误换发与丢失补领。" },
   [.newGeneration, .expired, .nameChanged, .severelyDamaged]⟩

@[legal_model] def renewalGroundsMapping : LegalModel.EnumerationMapping renewalGrounds :=
  renewalGrounds.mapAtoms [
    ("国家决定换发新一代居民身份证", .newGeneration),
    ("居民身份证有效期满", .expired),
    ("公民姓名变更", .nameChanged),
    ("证件严重损坏不能辨认", .severelyDamaged)]

/-- 针对已持证公民，分别核对应当换领新证（年满十六周岁）与可以申请换领（未满十六周岁）。 -/
@[legal_model] def renewalDuty : LegalModel
    (Nat → (RenewalGround → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
         "国家决定换发新一代居民身份证、居民身份证有效期满、公民姓名变更或者证件严重损坏不能辨认的，公民应当换领新证"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "2"
         "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。",
         .relatedProvision, "未满十六周岁的特别规定。"⟩]
     conclusion := "四类事由之一成立时，年满十六周岁公民应当换领，未满十六周岁公民可以申请换领。"
     scopeNote := "只核换领触发与年龄分流，不核交回原证或办证期限。"
     externalFacts := ["核定周岁、四类换领事由的查明状态。"] },
   fun age hasGround =>
     let triggered := renewalGrounds.expected.foldr (fun g rest => (hasGround g).or rest) .negated
     if age < 16 then (.negated, triggered) else (triggered, .negated)⟩

theorem renewal_duty_iff (a : Nat) (g : RenewalGround → FactStatus) :
    ((renewalDuty.expected a g).1 = .established ↔
      16 ≤ a ∧ (g .newGeneration = .established ∨ g .expired = .established ∨
        g .nameChanged = .established ∨ g .severelyDamaged = .established)) ∧
    ((renewalDuty.expected a g).2 = .established ↔
      a < 16 ∧ (g .newGeneration = .established ∨ g .expired = .established ∨
        g .nameChanged = .established ∨ g .severelyDamaged = .established)) := by
  unfold renewalDuty
  dsimp only [renewalGrounds, List.foldr]
  split <;> simp only [either, FactStatus.or_negated] <;> grind

/-- 居民身份证登记项目出现错误的，公安机关应当及时更正、换发新证；未满十六周岁公民可以申请换发。 -/
@[legal_model] def errorCorrectionDuty : LegalModel
    (Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
         "居民身份证登记项目出现错误的，公安机关应当及时更正，换发新证"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "2"
         "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。",
         .relatedProvision, "未满十六周岁公民可以申请换发。"⟩]
     conclusion := "登记项目出现错误触发公安机关及时更正并换发新证义务；第二分量区分未满十六周岁自愿申请换发。"
     scopeNote := "仅核登记项目错误触发的更正换发义务，不判错误成因或责任追究。"
     externalFacts := ["持证人周岁、登记项目是否出现错误。"] },
   fun age hasError =>
     (hasError, if age < 16 then hasError else .negated)⟩

theorem error_correction_iff (a : Nat) (e : FactStatus) :
    ((errorCorrectionDuty.expected a e).1 = .established ↔ e = .established) ∧
    ((errorCorrectionDuty.expected a e).2 = .established ↔ a < 16 ∧ e = .established) := by
  unfold errorCorrectionDuty
  dsimp
  split <;> grind

/-- 领取新证时，除原证已丢失补领外，必须交回原证。 -/
@[legal_model] def returnOldCardDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1" "领取新证时，必须交回原证。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
         "居民身份证丢失的，应当申请补领。", .relatedProvision, "原证丢失补领时不存在可交回的原证。"⟩]
     conclusion := "换领或更正换发领取新证且原证未丢失时，必须交回原证；未到领证环节或原证已丢失则不触发本项交回义务。"
     scopeNote := "适用于第十一条第一款领证环节，区分换领换发与遗失补领。"
     externalFacts := ["是否处于领取新证环节、原证是否已丢失。"] },
   fun collectingNewCard oldCardLost => collectingNewCard.and oldCardLost.not⟩

theorem return_old_card_iff (c lost : FactStatus) :
    (returnOldCardDuty.expected c lost = .established ↔
      c = .established ∧ lost = .negated) ∧
    (returnOldCardDuty.expected c lost = .negated ↔
      c = .negated ∨ lost = .established) := by
  cases c <;> cases lost <;> decide

/-- 针对已持证公民，分别核对应补领及未满十六周岁可申请补领。 -/
@[legal_model] def loss : LegalModel (Nat → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1" "居民身份证丢失的，应当申请补领。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "2" "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。", .relatedProvision, "未满十六周岁的特别规定。"⟩]
     conclusion := "丢失属于前款情形，未满十六周岁按可以补领处理。"
     scopeNote := "只查丢失，不推断其他换证事由或补领申请期限。"
     externalFacts := ["核定周岁、丢失事实。"] },
   fun a lost => if a < 16 then (.negated, lost) else (lost, .negated)⟩

theorem loss_routes (a : Nat) (l : FactStatus) :
    ((loss.expected a l).1 = .established ↔ 16 ≤ a ∧ l = .established) ∧
    ((loss.expected a l).2 = .established ↔ a < 16 ∧ l = .established) := by
  unfold loss
  dsimp
  split <;> grind

/-- 公民办理常住户口迁移手续时，公安机关须同时履行机读住址变动记载与告知本人两项义务。 -/
@[legal_model] def hukouMigrationRecord : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "3"
         "公民办理常住户口迁移手续时，公安机关应当在居民身份证的机读项目中记载公民常住户口所在地住址变动的情况，并告知本人。"
     methods := [.literal]
     conclusion := "办理常住户口迁移手续时，机读项目记载住址变动与告知本人均须履行，缺一即未完备履职。"
     scopeNote := "只核机读项目记载与告知两项义务，不要求因此强制换发新证。"
     externalFacts := ["是否办理常住户口迁移手续、机读住址变动是否已记载、是否已告知本人。"] },
   fun migrating recorded notified =>
     (migrating, if migrating = .established then recorded.and notified else .undetermined)⟩

theorem hukou_migration_record_iff (m r n : FactStatus) :
    ((hukouMigrationRecord.expected m r n).1 = .established ↔ m = .established) ∧
    ((hukouMigrationRecord.expected m r n).2 = .established ↔
      m = .established ∧ r = .established ∧ n = .established) ∧
    ((hukouMigrationRecord.expected m r n).2 = .negated ↔
      m = .established ∧ (r = .negated ∨ n = .negated)) := by
  cases m <;> cases r <;> cases n <;> decide

/-- 申请类别，分别为首次、换证、补证。 -/
@[legal_model, legal_non_action] inductive FileKind where
  | initial | renewal | replacement
  deriving DecidableEq

@[legal_model] def fingerprintFiles : LegalModel (List FileKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "3" "申请领取、换领、补领"
     methods := [.literal]
     conclusion := "三种申请各自进入指纹登记范围。"
     scopeNote := "只列本款明确的办证类别。" },
   [.initial, .renewal, .replacement]⟩

@[legal_model] def fingerprintFilesMapping : LegalModel.EnumerationMapping fingerprintFiles :=
  { entries := [("申请领取", [.initial]), ("换领", [.renewal]), ("补领", [.replacement])] }

@[legal_model] def temporaryFiles : LegalModel (List FileKind) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "2" "申请领取、换领、补领"
     methods := [.literal]
     conclusion := "三种申请各自进入临时证申请范围。"
     scopeNote := "只列本款明确的办证类别。" },
   [.initial, .renewal, .replacement]⟩

@[legal_model] def temporaryFilesMapping : LegalModel.EnumerationMapping temporaryFiles :=
  { entries := [("申请领取", [.initial]), ("换领", [.renewal]), ("补领", [.replacement])] }

/-- 核对公民本次办证是否存在应登记而未登记指纹的情形。 -/
@[legal_model] def missingPrint : LegalModel (FileKind → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "3" "公民申请领取、换领、补领居民身份证，应当登记指纹信息。"
     methods := [.literal]
     conclusion := "三类申请均有登记要求，以未登记识别欠缺。"
     scopeNote := "只查登记事实，不判断采集困难的处理或责任。" },
   fun k registered => (FactStatus.ofBool (fingerprintFiles.expected.contains k)).and registered.not⟩

/-- 公民申请领取、换领、补领居民身份证，公安机关应当按照规定及时予以办理。 -/
@[legal_model] def timelyHandling : LegalModel (FileKind → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "1"
         "公民申请领取、换领、补领居民身份证，公安机关应当按照规定及时予以办理。"
     methods := [.literal]
     conclusion := "三类申请一经提出，即触发公安机关依规及时办理的义务。"
     scopeNote := "仅核及时办理义务的触发，六十日发放上限见 timely。"
     externalFacts := ["申请类别、是否已提出申请。"] },
   fun k applied => (FactStatus.ofBool (temporaryFiles.expected.contains k)).and applied⟩

theorem timely_handling_iff (k : FileKind) (a : FactStatus) :
    (timelyHandling.expected k a = .established ↔ a = .established) ∧
    (timelyHandling.expected k a = .negated ↔ a = .negated) := by
  cases k <;> cases a <;> decide

@[legal_model] def temporary : LegalModel (FileKind → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "2" "公民在申请领取、换领、补领居民身份证期间，急需使用居民身份证的，可以申请领取临时居民身份证，公安机关应当按照规定及时予以办理。"
     methods := [.literal]
     conclusion := "在相应申请期间且急需使用才满足本款申请条件。"
     scopeNote := "限公民申请资格，不判发证或办理速度。" },
   fun k pending urgent => (FactStatus.ofBool (temporaryFiles.expected.contains k)).and
     (pending.and urgent)⟩

/-- 公民在三类办证期间急需使用并提出临时居民身份证申请时，公安机关负有按规定及时办理义务。 -/
@[legal_model] def temporaryHandling :
    LegalModel (FileKind → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "2"
         "公安机关应当按照规定及时予以办理。"
     methods := [.literal, .systematic]
     supporting := [⟨temporary.reading.source, .relatedProvision, "须先满足同款临时证申请条件。"⟩]
     conclusion := "须同时满足三类办证期间、急需使用且公民已提出临时证申请，方触发公安机关依规及时办理义务。"
     scopeNote := "具体办理办法由国务院公安部门规定，本函数不硬编码部门规章天数。"
     externalFacts := ["申请类别、是否处于办证期间、是否急需使用、公民是否已申请领取临时居民身份证。"] },
   fun k pending urgent applied => (temporary.expected k pending urgent).and applied⟩

theorem temporary_handling_iff (k : FileKind) (p u a : FactStatus) :
    (temporaryHandling.expected k p u a = .established ↔
      p = .established ∧ u = .established ∧ a = .established) ∧
    (temporaryHandling.expected k p u a = .negated ↔
      p = .negated ∨ u = .negated ∨ a = .negated) := by
  cases k <;> cases p <;> cases u <;> cases a <;> decide

/-- 三类办证期间均可因急需申请临时证，期间或急需明确不符即排除。 -/
theorem temporary_status (k : FileKind) (p u : FactStatus) :
    temporary.expected k p u =
      if p = .negated ∨ u = .negated then .negated
      else if p = .established ∧ u = .established then .established else .undetermined := by
  cases k <;> cases p <;> cases u <;> rfl

theorem fingerprint_omission (k : FileKind) (r : FactStatus) :
    (missingPrint.expected k r = .established ↔ r = .negated) ∧
    (missingPrint.expected k r = .undetermined ↔ r = .undetermined) := by
  cases k <;> cases r <;> decide

theorem temporary_iff (k : FileKind) (p u : FactStatus) :
    temporary.expected k p u = .established ↔ p = .established ∧ u = .established := by
  cases k <;> cases p <;> cases u <;> decide

/-- 单独检查延长天数的上限，零表示没有延长。 -/
@[legal_model] def withinCap : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "1" "但延长的时间不得超过三十日。"
     methods := [.literal]
     conclusion := "三十日恰在允许上限，超出即不合此项。"
     scopeNote := "只查日数，不判地区条件、适当性或超限的法律后果。" },
   fun extra => match extra with
     | none => .undetermined
     | some n => if 30 < n then .negated else .established⟩

theorem cap_limits (extra : Option Nat) :
    (withinCap.expected extra = .negated ↔ ∃ n, extra = some n ∧ 30 < n) ∧
    (withinCap.expected extra = .undetermined ↔ extra = none) := by
  cases extra <;> simp [withinCap]
  split <;> simp_all

/-- 第12条第1款规定的发放期限为六十日加延长不超过三十日，按日计。已核定自提交登记表起算的日数。延长量未知时，仍能判断普通期限内及绝对上限外的情形。 -/
@[legal_model] def timely : LegalModel
    (Nat → Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "1" "公安机关应当自公民提交《居民身份证申领登记表》之日起六十日内发放居民身份证；交通不便的地区，办理时间可以适当延长，但延长的时间不得超过三十日。"
     methods := [.literal]
     conclusion := "内和不得超过均含本数。超出普通期限还要核对地区、适当性与实际延长量。"
     scopeNote := "只查公安机关发放时限。超限延长不能整体作为依据，不推定其中部分有效。"
     externalFacts := ["发放日数、实际延长日数（零表示未延长）、交通不便、延长适当性。"] },
   fun days extra difficult proper =>
     if days ≤ 60 then .established
     else if 60 + 30 < days then .negated
     else (difficult.and proper).and (match extra with
       | none => .undetermined
       | some n => if withinCap.expected (some n) = .negated then .undetermined else if days ≤ 60 + n then .established else .negated)⟩

theorem timely_iff (d n : Nat) (t p : FactStatus) :
    timely.expected d (some n) t p = .established ↔
      d ≤ 60 ∨ t = .established ∧ p = .established ∧ n ≤ 30 ∧ d ≤ 60 + n := by
  simp only [timely, withinCap]
  split
  · simp_all
  split
  · grind
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  split <;> try split
  all_goals grind

@[legal_auxiliary "三值合取遇到未知证据时，区分否定和未定"]
private theorem withUnknown (a b : FactStatus) :
    (a.and b).and .undetermined =
      if a = .negated ∨ b = .negated then .negated else .undetermined := by
  cases a <;> cases b <;> decide

theorem unknown_extension (d : Nat) (t p : FactStatus) :
    (timely.expected d none t p = .established ↔ d ≤ 60) ∧
    (timely.expected d none t p = .undetermined ↔
      60 < d ∧ d ≤ 90 ∧ t ≠ .negated ∧ p ≠ .negated) := by
  simp only [timely, withUnknown]
  split <;> grind

theorem extension_limits (d : Nat) :
    (timely.expected d (some 30) .established .established = .established ↔ d ≤ 90) ∧
    (timely.expected d (some 31) .established .established = .undetermined ↔
      60 < d ∧ d ≤ 90) := by
  rw [timely_iff]
  simp [timely, withinCap, FactStatus.established_and]
  split <;> try split
  all_goals grind

example : timely.expected 61 (some 0) .established .established = .negated := by decide
example : timely.expected 90 (some 29) .established .established = .negated := by decide

/-- 第四项不以重大活动为条件的五类交通场所。 -/
@[legal_model, legal_non_action] inductive Hub where
  | rail | coach | port | wharf | airport
  deriving DecidableEq

@[legal_model] def hubs : LegalModel (List Hub) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.4" "火车站、长途汽车站、港口、码头、机场"
     methods := [.literal]
     conclusion := "或者之前五类地点各自成立。"
     scopeNote := "仅列交通场所，不含另行规定的场所。" },
   [.rail, .coach, .port, .wharf, .airport]⟩

@[legal_model] def hubMapping : LegalModel.EnumerationMapping hubs :=
  { entries := [("火车站", [.rail]), ("长途汽车站", [.coach]), ("港口", [.port]),
                ("码头", [.wharf]), ("机场", [.airport])] }

@[legal_model] def venue : LegalModel
    ((Hub → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.4" "（四）在火车站、长途汽车站、港口、码头、机场或者在重大活动期间设区的市级人民政府规定的场所，需要查明有关人员身份的；"
     methods := [.literal]
     conclusion := "交通场所以外的路径要求重大活动期间与有权机关规定场所同时成立。"
     scopeNote := "只查场所，查明有关人员身份的必要性另核。"
     externalFacts := ["是否位于各场所、是否处于重大活动期间、是否为设区的市级人民政府规定的场所。"] },
   fun atHub event designated =>
     hubs.expected.foldr (fun h rest => (atHub h).or rest) (event.and designated)⟩

theorem venue_iff (h : Hub → FactStatus) (e g : FactStatus) :
    venue.expected h e g = .established ↔
      h .rail = .established ∨ h .coach = .established ∨ h .port = .established ∨
      h .wharf = .established ∨ h .airport = .established ∨ e = .established ∧ g = .established := by
  simp only [venue, hubs, List.foldr, either, FactStatus.and_eq_established_iff]

/-- 针对同一被查人核实。各项需要查明身份的对象范围随情形确定。 -/
@[legal_model] structure Grounds where
  suspect : FactStatus -- 本人有违法犯罪嫌疑
  control : FactStatus -- 依法现场管制且本人系有关人员
  emergency : FactStatus -- 严重危害社会治安突发事件且本人系现场有关人员
  atHub : Hub → FactStatus
  event : FactStatus
  designated : FactStatus
  related : FactStatus -- 第四项有关人员
  otherLaw : FactStatus -- 其他法律规定需要查明身份
  need : FactStatus -- 前四项中对该人的查明必要性

@[legal_model] def grounds : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1" "遇有下列情形之一的"
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.1" "（一）对有违法犯罪嫌疑的人员，需要查明身份的；", .relatedProvision, "嫌疑人员。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.2" "（二）依法实施现场管制时，需要查明有关人员身份的；", .relatedProvision, "管制。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.3" "（三）发生严重危害社会治安突发事件时，需要查明现场有关人员身份的；", .relatedProvision, "现场人员。"⟩,
       ⟨venue.reading.source, .relatedProvision, "场所和有关人员。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.5" "（五）法律规定需要查明身份的其他情形。", .relatedProvision, "另有法律依据。"⟩]
     conclusion := "前四项均须查明身份的必要性，第五项由其他法律规定该需要。"
     scopeNote := "只核事由，不以一般工作需要代替其他法律规定。" },
   fun x => x.otherLaw.or (x.need.and (x.suspect.or (x.control.or (x.emergency.or
     (x.related.and (venue.expected x.atHub x.event x.designated))))))⟩

theorem grounds_iff (x : Grounds) :
    grounds.expected x = .established ↔ x.otherLaw = .established ∨
      x.need = .established ∧ (x.suspect = .established ∨ x.control = .established ∨
      x.emergency = .established ∨ x.related = .established ∧
      venue.expected x.atHub x.event x.designated = .established) := by
  simp only [grounds, either, FactStatus.and_eq_established_iff]

@[legal_model] def inspection : LegalModel
    (FactStatus → FactStatus → FactStatus → Grounds → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1" "人民警察依法执行职务，遇有下列情形之一的，经出示执法证件，可以查验居民身份证"
     methods := [.literal]
     supporting := [⟨grounds.reading.source, .relatedProvision, "查验事由。"⟩]
     conclusion := "人民警察须依法执行职务并先出示执法证件，且有法定事由。"
     scopeNote := "只查第一款许可，主体未确认不判其权限，不处理拒查。" },
   fun officer duty shownBefore x =>
     if officer = .established then duty.and (shownBefore.and (grounds.expected x))
     else .undetermined⟩

/-- 警察身份确认后须依法履职、事先出示证件且有法定情形才能查验。 -/
theorem inspection_status (o d s : FactStatus) (x : Grounds) :
    inspection.expected o d s x =
      if o ≠ .established then .undetermined else (d.and s).and (grounds.expected x) := by
  simp only [inspection]
  cases o <;> cases d <;> cases s <;> cases grounds.expected x <;> rfl

theorem inspection_iff (o d s : FactStatus) (x : Grounds) :
    inspection.expected o d s x = .established ↔
      o = .established ∧ d = .established ∧ s = .established ∧ grounds.expected x = .established := by
  cases o <;> simp [inspection, FactStatus.and_eq_established_iff]

/-- 第15条第2款：遇有第一款情形且拒绝人民警察查验的，依照有关法律规定分别不同情形采取措施予以处理。 -/
@[legal_model] def refusalMeasures : LegalModel (Grounds → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "2"
         "有前款所列情形之一，拒绝人民警察查验居民身份证的，依照有关法律规定，分别不同情形，采取措施予以处理。"
     methods := [.literal, .systematic]
     supporting := [⟨grounds.reading.source, .relatedProvision, "须先存在第一款所列情形之一。"⟩]
     conclusion := "拒查处置以存在第一款法定情形与拒绝查验同时成立为前提，无第一款情形不触发本款处理。"
     scopeNote := "只判是否进入依法分别处理路径，具体强制或处罚措施转致人民警察法、治安管理处罚法等。"
     externalFacts := ["第一款各情形事实、是否存在拒绝人民警察查验行为。"] },
   fun x refused => (grounds.expected x).and refused⟩

theorem refusal_measures_iff (x : Grounds) (r : FactStatus) :
    (refusalMeasures.expected x r = .established ↔
      grounds.expected x = .established ∧ r = .established) ∧
    (refusalMeasures.expected x r = .negated ↔
      grounds.expected x = .negated ∨ r = .negated) := by
  simp only [refusalMeasures, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem refusal_without_ground_negated (x : Grounds) (r : FactStatus)
    (hg : grounds.expected x = .negated) :
    refusalMeasures.expected x r = .negated := by
  exact (refusal_measures_iff x r).2.2 (.inl hg)

@[legal_model] def seizureBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "3" "任何组织或者个人不得扣押居民身份证。但是，公安机关依照《中华人民共和国刑事诉讼法》执行监视居住强制措施的情形除外。"
     methods := [.literal]
     conclusion := "例外须同时符合公安机关主体和依法执行监视居住措施。"
     scopeNote := "仅判本款禁令是否适用，例外本身不授予扣押权。" },
   fun security executing => (security.and executing).not⟩

theorem seizure_exception (a m : FactStatus) :
    (seizureBan.expected a m = .negated ↔ a = .established ∧ m = .established) ∧
    (seizureBan.expected a m = .established ↔ a = .negated ∨ m = .negated) := by
  cases a <;> cases m <;> decide

/-- 即便具备全部查验条件，未执行监视居住仍受扣押禁令约束。 -/
theorem inspection_without_seizure (a : FactStatus) (x : Grounds)
    (h : grounds.expected x = .established) :
    inspection.expected .established .established .established x = .established ∧
    seizureBan.expected a .negated = .established := by
  exact ⟨(inspection_iff ..).2 ⟨rfl, rfl, rfl, h⟩, (seizure_exception ..).2.2 (.inr rfl)⟩

/-- 第19条第1款工作人员路径。主体范围含开放的“等单位”，需外部核实。 -/
@[legal_model] structure Disclosure where
  coveredStaff : FactStatus
  onDuty : FactStatus -- 履职中获得
  inService : FactStatus -- 提供服务中获得
  cardData : FactStatus -- 居民身份证记载的公民个人信息
  leaked : FactStatus

@[legal_model] def breach : LegalModel (Disclosure → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "1" "国家机关或者金融、电信、交通、教育、医疗等单位的工作人员泄露在履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息"
     methods := [.literal]
     conclusion := "履职和服务为择一来源，还须属于证载个人信息且发生泄露。"
     scopeNote := "只判工作人员的行为要件，不判单位行为或犯罪。" },
   fun x => if x.coveredStaff = .established then
     (x.onDuty.or x.inService).and (x.cardData.and x.leaked) else .undetermined⟩

/-- 工作人员身份确认后须核履职或服务中取得、证载信息和泄露三项。 -/
theorem breach_status (x : Disclosure) :
    breach.expected x =
      if x.coveredStaff ≠ .established then .undetermined
      else if x.cardData = .negated ∨ x.leaked = .negated then .negated
      else if x.cardData = .established ∧ x.leaked = .established then x.onDuty.or x.inService
      else if x.onDuty = .negated ∧ x.inService = .negated then .negated else .undetermined := by
  simp only [breach]
  cases x.coveredStaff <;> first | rfl | (cases x.cardData <;> cases x.leaked <;>
    cases x.onDuty <;> cases x.inService <;> rfl)

theorem breach_iff (x : Disclosure) :
    breach.expected x = .established ↔ x.coveredStaff = .established ∧
      (x.onDuty = .established ∨ x.inService = .established) ∧
      x.cardData = .established ∧ x.leaked = .established := by
  simp only [breach]
  split <;> simp_all [either, FactStatus.and_eq_established_iff]

/-- 两分量分别表示追究刑责和适用本款非犯罪处罚的条件。 -/
@[legal_model] def liability : LegalModel (Disclosure → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "1" "构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处五千元罚款，有违法所得的，没收违法所得。"
     methods := [.literal]
     supporting := [⟨breach.reading.source, .relatedProvision, "同款行为前提。"⟩]
     conclusion := "构罪与尚不构罪分流，犯罪未核实不能径入行政处罚。"
     scopeNote := "只判责任路径，不计算处罚、没收或认定犯罪。" },
   fun x crime => if x.coveredStaff = .established then
     ((breach.expected x).and crime, (breach.expected x).and crime.not)
     else (.undetermined, .undetermined)⟩

theorem liability_routes (x : Disclosure) (c : FactStatus) :
    ((liability.expected x c).1 = .established ↔
      breach.expected x = .established ∧ c = .established) ∧
    ((liability.expected x c).2 = .established ↔
      breach.expected x = .established ∧ c = .negated) := by
  cases c <;> by_cases h : x.coveredStaff = .established <;>
    simp [liability, breach, h, FactStatus.and_eq_established_iff, FactStatus.not]

theorem missing_classification (x : Disclosure) (c : FactStatus)
    (h : x.coveredStaff ≠ .established ∨
      breach.expected x = .established ∧ c = .undetermined) :
    liability.expected x c = (.undetermined, .undetermined) := by
  by_cases hs : x.coveredStaff = .established
  · obtain ⟨hb, rfl⟩ := h.resolve_left (fun hn => hn hs)
    simp [liability, hs, hb, FactStatus.not, FactStatus.established_and]
  · simp [liability, hs]

/-- 第19条第2款单位泄露责任：四分量依次为刑事路径、尚不构罪行政处罚路径、拟处拘留日数合规性（10至15日）、拟处罚款金额合规性（10万至50万元，单位分）。 -/
@[legal_model] def unitLiability : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → Nat →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "2"
         "单位有前款行为，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关对其直接负责的主管人员和其他直接责任人员，处十日以上十五日以下拘留，并处十万元以上五十万元以下罚款，有违法所得的，没收违法所得。"
     methods := [.literal, .systematic]
     supporting := [⟨breach.reading.source, .relatedProvision, "引用第一款泄露行为要件。"⟩]
     conclusion := "单位实施前款行为时，构罪追刑责；尚不构罪对直接负责的主管人员和其他直接责任人员处10至15日拘留并处10万至50万元罚款，有违法所得则没收。"
     scopeNote := "罚款以整数分计量，以上以下均含本数；是否构罪与没收金额另核。"
     externalFacts := ["单位是否实施前款泄露行为、是否属直接负责主管人员或其他直接责任人员、是否构罪、拟处拘留日数与拟处罚款分值。"] },
   fun unitBreach responsiblePerson crime detentionDays fineFen =>
     let base := unitBreach.and responsiblePerson
     let crim := base.and crime
     let nonCrim := base.and crime.not
     let detOk := nonCrim.and (.ofBool (decide (10 ≤ detentionDays ∧ detentionDays ≤ 15)))
     let fineOk := nonCrim.and (.ofBool (accepts (.band false 100000 500000) fineFen))
     (crim, nonCrim, detOk, fineOk)⟩

theorem unit_liability_iff (u r c : FactStatus) (d f : Nat) :
    ((unitLiability.expected u r c d f).1 = .established ↔
      u = .established ∧ r = .established ∧ c = .established) ∧
    ((unitLiability.expected u r c d f).2.1 = .established ↔
      u = .established ∧ r = .established ∧ c = .negated) ∧
    ((unitLiability.expected u r c d f).2.2.1 = .established ↔
      u = .established ∧ r = .established ∧ c = .negated ∧ 10 ≤ d ∧ d ≤ 15) ∧
    ((unitLiability.expected u r c d f).2.2.2 = .established ↔
      u = .established ∧ r = .established ∧ c = .negated ∧ 10000000 ≤ f ∧ f ≤ 50000000) := by
  have hf : accepts (.band false 100000 500000) f = true ↔ 10000000 ≤ f ∧ f ≤ 50000000 := by
    simp [accepts_band]
  simp only [unitLiability, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.ofBool_eq_established_iff, decide_eq_true_eq, hf, and_assoc, iff_self, and_self]

/-- 个人款定额五千元罚款严格低于单位款十万至五十万元下限，二者不相交。 -/
theorem unit_fine_strictly_above_staff_fine (u r c : FactStatus) (d : Nat) :
    (unitLiability.expected u r c d 500000).2.2.2 ≠ .established := by
  intro h
  have h' := (unit_liability_iff u r c d 500000).2.2.2.mp h
  omega

@[legal_model] def civil : LegalModel (Disclosure → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "3" "有前两款行为，对他人造成损害的，依法承担民事责任。"
     methods := [.literal, .systematic]
     supporting := [⟨breach.reading.source, .relatedProvision, "限第一款行为。"⟩]
     conclusion := "对他人造成损害另生民事责任，不以构罪为前提。"
     scopeNote := "只查工作人员路径，损害及因果关系外部核定。" },
   fun x causedHarm => if x.coveredStaff = .established then
     (breach.expected x).and causedHarm else .undetermined⟩

/-- 第19条第3款完整路径：第一款工作人员泄露或第二款单位泄露任一成立，且对他人造成损害，即依法承担民事责任。 -/
@[legal_model] def unifiedCivil : LegalModel
    (Disclosure → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := civil.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨breach.reading.source, .relatedProvision, "第一款工作人员泄露。"⟩,
       ⟨unitLiability.reading.source, .relatedProvision, "第二款单位泄露。"⟩]
     conclusion := "前两款行为任一成立且对他人造成损害，即触发民事责任，不以构罪为前提。"
     scopeNote := "同时涵盖工作人员路径与单位路径，损害与因果关系外部核定。"
     externalFacts := ["第一款工作人员泄露要素、第二款单位泄露事实、是否对他人造成损害。"] },
   fun x unitBreach causedHarm => ((breach.expected x).or unitBreach).and causedHarm⟩

theorem unified_civil_iff (x : Disclosure) (u h : FactStatus) :
    (unifiedCivil.expected x u h = .established ↔
      (breach.expected x = .established ∨ u = .established) ∧ h = .established) ∧
    (unifiedCivil.expected x u h = .negated ↔
      (breach.expected x = .negated ∧ u = .negated) ∨ h = .negated) := by
  simp only [unifiedCivil, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 工作人员身份确认后泄露与致害须同时成立，身份未确认时民责待核。 -/
theorem civil_status (x : Disclosure) (h : FactStatus) :
    civil.expected x h =
      if x.coveredStaff ≠ .established then .undetermined
      else if h = .negated ∨ breach.expected x = .negated then .negated
      else if h = .established then breach.expected x else .undetermined := by
  simp only [civil]
  cases x.coveredStaff <;> cases h <;> cases breach.expected x <;> rfl

theorem civil_iff (x : Disclosure) (h : FactStatus) :
    civil.expected x h = .established ↔ breach.expected x = .established ∧ h = .established := by
  by_cases hs : x.coveredStaff = .established <;>
    simp [civil, breach, hs, FactStatus.and_eq_established_iff]

example : let x : Disclosure := ⟨.established, .negated, .established, .established, .established⟩
          liability.expected x .undetermined = (.undetermined, .undetermined) ∧
          civil.expected x .established = .established := by decide

-- 防止相同用语在申领、临时证、查验和责任条款之间错引，连同支持条款核对。
example :
    let readings := [filing.reading, filingEnd.reading, loss.reading,
      fingerprintFiles.reading, missingPrint.reading, temporaryFiles.reading,
      temporary.reading, withinCap.reading, timely.reading, hubs.reading, venue.reading, grounds.reading,
      inspection.reading, seizureBan.reading, breach.reading, liability.reading, civil.reading]
    (readings.flatMap fun r => r.source :: r.supporting.map (·.source)).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
      [(2,"1"), (7,"2"), (7,"1"), (11,"1"), (11,"2"),
       (3,"3"), (3,"3"), (12,"2"), (12,"2"), (12,"1"), (12,"1"),
       (15,"1.4"), (15,"1.4"), (15,"1"), (15,"1.1"), (15,"1.2"), (15,"1.3"),
       (15,"1.4"), (15,"1.5"), (15,"1"), (15,"1"), (15,"3"),
       (19,"1"), (19,"1"), (19,"1"), (19,"3"), (19,"1")] := by decide

/-! ## 逐条原文机器核验投影（第2、3(3)、7、11、12、15、19条） -/

@[legal_model, legal_non_action] inductive ProcedureNormClause where
  | art2p1Duty
  | art2p1Permission
  | art3p3Fingerprint
  | art7p1Deadline
  | art7p2Guardian
  | art11p1Renew
  | art11p1Correct
  | art11p1ReturnOld
  | art11p1Loss
  | art11p2Minor
  | art11p3Migration
  | art12p1Handle
  | art12p1IssueLimit
  | art12p2TempApply
  | art12p2TempHandle
  | art12p2MpsRules
  | art15p1Inspect
  | art15p1Item1
  | art15p1Item2
  | art15p1Item3
  | art15p1Item4
  | art15p1Item5
  | art15p2Refusal
  | art15p3SeizureBan
  | art19p1StaffLeak
  | art19p2UnitLeak
  | art19p3Civil
  deriving DecidableEq, Repr

@[legal_model] def nvArt2p1DutyModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 2) "1"
    "居住在中华人民共和国境内的年满十六周岁的中国公民，应当依照本法的规定申请领取居民身份证").literalModel
    "境内居住年满十六周岁中国公民负有依法申领居民身份证的法定义务。"
    "定位第2条第1款前段义务规范，事实条件见 filing。" [.art2p1Duty]

@[legal_model] def nvArt2p1DutyMap : LegalModel.EnumerationMapping nvArt2p1DutyModel :=
  nvArt2p1DutyModel.mapSingleExplicit
    "居住在中华人民共和国境内的年满十六周岁的中国公民，应当依照本法的规定申请领取居民身份证"
    [.art2p1Duty]

@[norm_projection] def nvArt2p1DutyProjection : LegalModel.EnumerationProjection nvArt2p1DutyModel :=
  nvArt2p1DutyMap.statement .duty "居住在中华人民共和国境内的年满十六周岁的中国公民"
    (decode := nvArt2p1DutyMap.decodeExact
      "应当依照本法的规定申请领取居民身份证"
      "居住在中华人民共和国境内的年满十六周岁的中国公民，应当依照本法的规定申请领取居民身份证")
    (prerequisites := ["年满十六周岁", "居住在中国境内", "中国公民"])

@[legal_model] def nvArt2p1PermModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 2) "1"
    "未满十六周岁的中国公民，可以依照本法的规定申请领取居民身份证。").literalModel
    "未满十六周岁中国公民可以自愿依法申领居民身份证。"
    "定位第2条第1款后段许可规范，事实条件见 filing。" [.art2p1Permission]

@[legal_model] def nvArt2p1PermMap : LegalModel.EnumerationMapping nvArt2p1PermModel :=
  nvArt2p1PermModel.mapSingleExplicit
    "未满十六周岁的中国公民，可以依照本法的规定申请领取居民身份证。"
    [.art2p1Permission]

@[norm_projection] def nvArt2p1PermProjection : LegalModel.EnumerationProjection nvArt2p1PermModel :=
  nvArt2p1PermMap.statement .permission "未满十六周岁的中国公民"
    (decode := nvArt2p1PermMap.decodeExact
      "可以依照本法的规定申请领取居民身份证"
      "未满十六周岁的中国公民，可以依照本法的规定申请领取居民身份证。")
    (prerequisites := ["未满十六周岁", "中国公民"])

@[legal_model] def nvArt3p3Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "3"
    "公民申请领取、换领、补领居民身份证，应当登记指纹信息。").literalModel
    "三类办证申请均须登记指纹信息。"
    "定位第3条第3款，类别映射见 fingerprintFiles，欠缺判断见 missingPrint。" [.art3p3Fingerprint]

@[legal_model] def nvArt3p3Map : LegalModel.EnumerationMapping nvArt3p3Model :=
  nvArt3p3Model.mapSingleExplicit
    "公民申请领取、换领、补领居民身份证，应当登记指纹信息。" [.art3p3Fingerprint]

@[norm_projection] def nvArt3p3Projection : LegalModel.EnumerationProjection nvArt3p3Model :=
  nvArt3p3Map.statement .duty "公民"
    (decode := nvArt3p3Map.decodeExact
      "申请领取、换领、补领居民身份证时应当登记指纹信息"
      "公民申请领取、换领、补领居民身份证，应当登记指纹信息。")
    (prerequisites := ["申请领取、换领、补领居民身份证"])

@[legal_model] def nvArt7p1Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 7) "1"
    "公民应当自年满十六周岁之日起三个月内，向常住户口所在地的公安机关申请领取居民身份证。").literalModel
    "年满十六周岁之日起三个月内向常住户口所在地公安机关申领。"
    "定位第7条第1款，期间计算见 filingEnd 与 inWindow。" [.art7p1Deadline]

@[legal_model] def nvArt7p1Map : LegalModel.EnumerationMapping nvArt7p1Model :=
  nvArt7p1Model.mapSingleExplicit
    "公民应当自年满十六周岁之日起三个月内，向常住户口所在地的公安机关申请领取居民身份证。"
    [.art7p1Deadline]

@[norm_projection] def nvArt7p1Projection : LegalModel.EnumerationProjection nvArt7p1Model :=
  nvArt7p1Map.statement .duty "公民"
    (decode := nvArt7p1Map.decodeExact
      "向常住户口所在地的公安机关申请领取居民身份证"
      "公民应当自年满十六周岁之日起三个月内，向常住户口所在地的公安机关申请领取居民身份证。")
    (prerequisites := ["年满十六周岁"])
    (proceduralTiming := some "自年满十六周岁之日起三个月内")

@[legal_model] def nvArt7p2Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 7) "2"
    "未满十六周岁的公民，由监护人代为申请领取居民身份证。").literalModel
    "未满十六周岁公民申领居民身份证须由监护人代办。"
    "定位第7条第2款，代办分流见 filing。" [.art7p2Guardian]

@[legal_model] def nvArt7p2Map : LegalModel.EnumerationMapping nvArt7p2Model :=
  nvArt7p2Model.mapSingleExplicit
    "未满十六周岁的公民，由监护人代为申请领取居民身份证。" [.art7p2Guardian]

@[norm_projection] def nvArt7p2Projection : LegalModel.EnumerationProjection nvArt7p2Model :=
  nvArt7p2Map.statement .procedure "监护人"
    (decode := nvArt7p2Map.decodeExact
      "代为申请领取居民身份证"
      "未满十六周岁的公民，由监护人代为申请领取居民身份证。")
    (prerequisites := ["未满十六周岁的公民"])

@[legal_model] def nvArt11p1RenewModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
    "国家决定换发新一代居民身份证、居民身份证有效期满、公民姓名变更或者证件严重损坏不能辨认的，公民应当换领新证").literalModel
    "四类法定换领事由触发公民换领新证义务。"
    "定位第11条第1款第1分句，事由枚举见 renewalGrounds 与 renewalDuty。" [.art11p1Renew]

@[legal_model] def nvArt11p1RenewMap : LegalModel.EnumerationMapping nvArt11p1RenewModel :=
  nvArt11p1RenewModel.mapSingleExplicit
    "国家决定换发新一代居民身份证、居民身份证有效期满、公民姓名变更或者证件严重损坏不能辨认的，公民应当换领新证"
    [.art11p1Renew]

@[norm_projection] def nvArt11p1RenewProjection : LegalModel.EnumerationProjection nvArt11p1RenewModel :=
  nvArt11p1RenewMap.statement .duty "公民"
    (decode := nvArt11p1RenewMap.decodeExact
      "换领新证"
      "国家决定换发新一代居民身份证、居民身份证有效期满、公民姓名变更或者证件严重损坏不能辨认的，公民应当换领新证")
    (prerequisites := ["国家决定换发新一代居民身份证、居民身份证有效期满、公民姓名变更或者证件严重损坏不能辨认"])

@[legal_model] def nvArt11p1CorrectModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
    "居民身份证登记项目出现错误的，公安机关应当及时更正，换发新证").literalModel
    "登记项目出现错误时公安机关负有及时更正并换发新证义务。"
    "定位第11条第1款第2分句，规则见 errorCorrectionDuty。" [.art11p1Correct]

@[legal_model] def nvArt11p1CorrectMap : LegalModel.EnumerationMapping nvArt11p1CorrectModel :=
  nvArt11p1CorrectModel.mapSingleExplicit
    "居民身份证登记项目出现错误的，公安机关应当及时更正，换发新证" [.art11p1Correct]

@[norm_projection] def nvArt11p1CorrectProjection : LegalModel.EnumerationProjection nvArt11p1CorrectModel :=
  nvArt11p1CorrectMap.statement .duty "公安机关"
    (decode := nvArt11p1CorrectMap.decodeExact
      "及时更正，换发新证"
      "居民身份证登记项目出现错误的，公安机关应当及时更正，换发新证")
    (prerequisites := ["居民身份证登记项目出现错误"])

@[legal_model] def nvArt11p1ReturnModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
    "领取新证时，必须交回原证。").literalModel
    "领取新证时必须交回原证。"
    "定位第11条第1款第3分句，规则见 returnOldCardDuty。" [.art11p1ReturnOld]

@[legal_model] def nvArt11p1ReturnMap : LegalModel.EnumerationMapping nvArt11p1ReturnModel :=
  nvArt11p1ReturnModel.mapSingleExplicit "领取新证时，必须交回原证。" [.art11p1ReturnOld]

@[norm_projection] def nvArt11p1ReturnProjection : LegalModel.EnumerationProjection nvArt11p1ReturnModel :=
  nvArt11p1ReturnMap.statement .duty "公民"
    (decode := nvArt11p1ReturnMap.decodeExact "交回原证" "领取新证时，必须交回原证。")
    (prerequisites := ["领取新证"])

@[legal_model] def nvArt11p1LossModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "1"
    "居民身份证丢失的，应当申请补领。").literalModel
    "居民身份证丢失触发公民申请补领义务。"
    "定位第11条第1款第4分句，规则见 loss。" [.art11p1Loss]

@[legal_model] def nvArt11p1LossMap : LegalModel.EnumerationMapping nvArt11p1LossModel :=
  nvArt11p1LossModel.mapSingleExplicit "居民身份证丢失的，应当申请补领。" [.art11p1Loss]

@[norm_projection] def nvArt11p1LossProjection : LegalModel.EnumerationProjection nvArt11p1LossModel :=
  nvArt11p1LossMap.statement .duty "公民"
    (decode := nvArt11p1LossMap.decodeExact "申请补领" "居民身份证丢失的，应当申请补领。")
    (prerequisites := ["居民身份证丢失"])

@[legal_model] def nvArt11p2Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "2"
    "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。").literalModel
    "未满十六周岁公民出现第一款情形时适用自愿申请规则。"
    "定位第11条第2款，分流见 renewalDuty、errorCorrectionDuty 与 loss。" [.art11p2Minor]

@[legal_model] def nvArt11p2Map : LegalModel.EnumerationMapping nvArt11p2Model :=
  nvArt11p2Model.mapSingleExplicit
    "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。" [.art11p2Minor]

@[norm_projection] def nvArt11p2Projection : LegalModel.EnumerationProjection nvArt11p2Model :=
  nvArt11p2Map.statement .permission "未满十六周岁公民"
    (decode := nvArt11p2Map.decodeExact
      "可以申请换领、换发或者补领新证"
      "未满十六周岁公民的居民身份证有前款情形的，可以申请换领、换发或者补领新证。")
    (prerequisites := ["居民身份证有前款情形"])

@[legal_model] def nvArt11p3Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 11) "3"
    "公民办理常住户口迁移手续时，公安机关应当在居民身份证的机读项目中记载公民常住户口所在地住址变动的情况，并告知本人。").literalModel
    "办理常住户口迁移时公安机关须机读记载住址变动并告知本人。"
    "定位第11条第3款，规则见 hukouMigrationRecord。" [.art11p3Migration]

@[legal_model] def nvArt11p3Map : LegalModel.EnumerationMapping nvArt11p3Model :=
  nvArt11p3Model.mapSingleExplicit
    "公民办理常住户口迁移手续时，公安机关应当在居民身份证的机读项目中记载公民常住户口所在地住址变动的情况，并告知本人。"
    [.art11p3Migration]

@[norm_projection] def nvArt11p3Projection : LegalModel.EnumerationProjection nvArt11p3Model :=
  nvArt11p3Map.statement .duty "公安机关"
    (decode := nvArt11p3Map.decodeExact
      "在居民身份证的机读项目中记载公民常住户口所在地住址变动的情况，并告知本人"
      "公民办理常住户口迁移手续时，公安机关应当在居民身份证的机读项目中记载公民常住户口所在地住址变动的情况，并告知本人。")
    (prerequisites := ["公民办理常住户口迁移手续"])

@[legal_model] def nvArt12p1HandleModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "1"
    "公民申请领取、换领、补领居民身份证，公安机关应当按照规定及时予以办理。").literalModel
    "三类申请均触发公安机关按规定及时办理义务。"
    "定位第12条第1款前句，规则见 timelyHandling。" [.art12p1Handle]

@[legal_model] def nvArt12p1HandleMap : LegalModel.EnumerationMapping nvArt12p1HandleModel :=
  nvArt12p1HandleModel.mapSingleExplicit
    "公民申请领取、换领、补领居民身份证，公安机关应当按照规定及时予以办理。" [.art12p1Handle]

@[norm_projection] def nvArt12p1HandleProjection : LegalModel.EnumerationProjection nvArt12p1HandleModel :=
  nvArt12p1HandleMap.statement .duty "公安机关"
    (decode := nvArt12p1HandleMap.decodeExact
      "按照规定及时予以办理"
      "公民申请领取、换领、补领居民身份证，公安机关应当按照规定及时予以办理。")
    (prerequisites := ["公民申请领取、换领、补领居民身份证"])

@[legal_model] def nvArt12p1LimitModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "1"
    "公安机关应当自公民提交《居民身份证申领登记表》之日起六十日内发放居民身份证；交通不便的地区，办理时间可以适当延长，但延长的时间不得超过三十日。").literalModel
    "一般发放时限六十日，交通不便地区可适当延长且不超过三十日。"
    "定位第12条第1款后句，边界计算见 timely 与 withinCap。" [.art12p1IssueLimit]

@[legal_model] def nvArt12p1LimitMap : LegalModel.EnumerationMapping nvArt12p1LimitModel :=
  nvArt12p1LimitModel.mapSingleExplicit
    "公安机关应当自公民提交《居民身份证申领登记表》之日起六十日内发放居民身份证；交通不便的地区，办理时间可以适当延长，但延长的时间不得超过三十日。"
    [.art12p1IssueLimit]

@[norm_projection] def nvArt12p1LimitProjection : LegalModel.EnumerationProjection nvArt12p1LimitModel :=
  nvArt12p1LimitMap.statement .duty "公安机关"
    (decode := nvArt12p1LimitMap.decodeExact
      "发放居民身份证"
      "公安机关应当自公民提交《居民身份证申领登记表》之日起六十日内发放居民身份证；交通不便的地区，办理时间可以适当延长，但延长的时间不得超过三十日。")
    (prerequisites := ["公民提交《居民身份证申领登记表》"])
    (exceptions := ["交通不便的地区，办理时间可以适当延长，但延长的时间不得超过三十日"])
    (proceduralTiming := some "自公民提交《居民身份证申领登记表》之日起六十日内")
    (quantityConstraint := some "六十日内；延长不超过三十日")

@[legal_model] def nvArt12p2ApplyModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "2"
    "公民在申请领取、换领、补领居民身份证期间，急需使用居民身份证的，可以申请领取临时居民身份证").literalModel
    "三类办证期间且急需使用时公民可以申请临时居民身份证。"
    "定位第12条第2款第1分句，规则见 temporary。" [.art12p2TempApply]

@[legal_model] def nvArt12p2ApplyMap : LegalModel.EnumerationMapping nvArt12p2ApplyModel :=
  nvArt12p2ApplyModel.mapSingleExplicit
    "公民在申请领取、换领、补领居民身份证期间，急需使用居民身份证的，可以申请领取临时居民身份证"
    [.art12p2TempApply]

@[norm_projection] def nvArt12p2ApplyProjection : LegalModel.EnumerationProjection nvArt12p2ApplyModel :=
  nvArt12p2ApplyMap.statement .permission "公民"
    (decode := nvArt12p2ApplyMap.decodeExact
      "可以申请领取临时居民身份证"
      "公民在申请领取、换领、补领居民身份证期间，急需使用居民身份证的，可以申请领取临时居民身份证")
    (prerequisites := ["在申请领取、换领、补领居民身份证期间", "急需使用居民身份证"])

@[legal_model] def nvArt12p2HandleModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "2"
    "公安机关应当按照规定及时予以办理。").literalModel
    "公安机关对临时居民身份证申请应当按规定及时办理。"
    "定位第12条第2款第2分句，规则见 temporaryHandling。" [.art12p2TempHandle]

@[legal_model] def nvArt12p2HandleMap : LegalModel.EnumerationMapping nvArt12p2HandleModel :=
  nvArt12p2HandleModel.mapSingleExplicit "公安机关应当按照规定及时予以办理。" [.art12p2TempHandle]

@[norm_projection] def nvArt12p2HandleProjection : LegalModel.EnumerationProjection nvArt12p2HandleModel :=
  nvArt12p2HandleMap.statement .duty "公安机关"
    (decode := nvArt12p2HandleMap.decodeExact
      "按照规定及时予以办理" "公安机关应当按照规定及时予以办理。")
    (prerequisites := ["公民申请领取临时居民身份证"])

@[legal_model] def nvArt12p2RulesModel : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 12) "2"
    "具体办法由国务院公安部门规定。").literalModel
    "临时居民身份证具体办理办法授权国务院公安部门规定。"
    "定位第12条第2款授权句。" [.art12p2MpsRules]

@[legal_model] def nvArt12p2RulesMap : LegalModel.EnumerationMapping nvArt12p2RulesModel :=
  nvArt12p2RulesModel.mapSingleExplicit "具体办法由国务院公安部门规定。" [.art12p2MpsRules]

@[norm_projection] def nvArt12p2RulesProjection : LegalModel.EnumerationProjection nvArt12p2RulesModel :=
  nvArt12p2RulesMap.statement .authority "国务院公安部门"
    (decode := nvArt12p2RulesMap.decodeExact "规定具体办法" "具体办法由国务院公安部门规定。")

@[legal_model] def nvArt15p1Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1"
    "人民警察依法执行职务，遇有下列情形之一的，经出示执法证件，可以查验居民身份证：").literalModel
    "人民警察依法履职、具备法定情形并出示执法证件后可以查验居民身份证。"
    "定位第15条第1款引导句，完整要件见 grounds 与 inspection。" [.art15p1Inspect]

@[legal_model] def nvArt15p1Map : LegalModel.EnumerationMapping nvArt15p1Model :=
  nvArt15p1Model.mapSingleExplicit
    "人民警察依法执行职务，遇有下列情形之一的，经出示执法证件，可以查验居民身份证："
    [.art15p1Inspect]

@[norm_projection] def nvArt15p1Projection : LegalModel.EnumerationProjection nvArt15p1Model :=
  nvArt15p1Map.statement .authority "人民警察"
    (decode := nvArt15p1Map.decodeExact
      "查验居民身份证"
      "人民警察依法执行职务，遇有下列情形之一的，经出示执法证件，可以查验居民身份证：")
    (prerequisites := ["依法执行职务",
      "遇有下列情形之一：对有违法犯罪嫌疑的人员需要查明身份、依法实施现场管制时需要查明有关人员身份、发生严重危害社会治安突发事件时需要查明现场有关人员身份、在火车站长途汽车站港口码头机场或者在重大活动期间设区的市级人民政府规定的场所需要查明有关人员身份、法律规定需要查明身份的其他情形",
      "经出示执法证件"])

-- 第15条第1款第（一）至（五）项原文词义覆盖（上游 N 抽取未单列各子项引文，保持逐项原文映射不遗漏）
@[legal_model] def nvArt15p1Item1Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.1"
    "（一）对有违法犯罪嫌疑的人员，需要查明身份的；").literalModel
    "对应 grounds.suspect 与 grounds.need。"
    "定位第15条第1款第（一）项原文。" [.art15p1Item1]

@[legal_model] def nvArt15p1Item1Map : LegalModel.EnumerationMapping nvArt15p1Item1Model :=
  nvArt15p1Item1Model.mapSingleExplicit
    "（一）对有违法犯罪嫌疑的人员，需要查明身份的；" [.art15p1Item1]

@[legal_model] def nvArt15p1Item2Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.2"
    "（二）依法实施现场管制时，需要查明有关人员身份的；").literalModel
    "对应 grounds.control 与 grounds.need。"
    "定位第15条第1款第（二）项原文。" [.art15p1Item2]

@[legal_model] def nvArt15p1Item2Map : LegalModel.EnumerationMapping nvArt15p1Item2Model :=
  nvArt15p1Item2Model.mapSingleExplicit
    "（二）依法实施现场管制时，需要查明有关人员身份的；" [.art15p1Item2]

@[legal_model] def nvArt15p1Item3Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.3"
    "（三）发生严重危害社会治安突发事件时，需要查明现场有关人员身份的；").literalModel
    "对应 grounds.emergency 与 grounds.need。"
    "定位第15条第1款第（三）项原文。" [.art15p1Item3]

@[legal_model] def nvArt15p1Item3Map : LegalModel.EnumerationMapping nvArt15p1Item3Model :=
  nvArt15p1Item3Model.mapSingleExplicit
    "（三）发生严重危害社会治安突发事件时，需要查明现场有关人员身份的；" [.art15p1Item3]

@[legal_model] def nvArt15p1Item4Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.4"
    "（四）在火车站、长途汽车站、港口、码头、机场或者在重大活动期间设区的市级人民政府规定的场所，需要查明有关人员身份的；").literalModel
    "对应 venue、grounds.related 与 grounds.need。"
    "定位第15条第1款第（四）项原文。" [.art15p1Item4]

@[legal_model] def nvArt15p1Item4Map : LegalModel.EnumerationMapping nvArt15p1Item4Model :=
  nvArt15p1Item4Model.mapSingleExplicit
    "（四）在火车站、长途汽车站、港口、码头、机场或者在重大活动期间设区的市级人民政府规定的场所，需要查明有关人员身份的；"
    [.art15p1Item4]

@[legal_model] def nvArt15p1Item5Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "1.5"
    "（五）法律规定需要查明身份的其他情形。").literalModel
    "对应 grounds.otherLaw。"
    "定位第15条第1款第（五）项原文。" [.art15p1Item5]

@[legal_model] def nvArt15p1Item5Map : LegalModel.EnumerationMapping nvArt15p1Item5Model :=
  nvArt15p1Item5Model.mapSingleExplicit
    "（五）法律规定需要查明身份的其他情形。" [.art15p1Item5]

@[legal_model] def nvArt15p2Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "2"
    "有前款所列情形之一，拒绝人民警察查验居民身份证的，依照有关法律规定，分别不同情形，采取措施予以处理。").literalModel
    "存在第一款法定情形且拒绝查验时依法分别处理。"
    "定位第15条第2款，条件见 refusalMeasures。" [.art15p2Refusal]

@[legal_model] def nvArt15p2Map : LegalModel.EnumerationMapping nvArt15p2Model :=
  nvArt15p2Model.mapSingleExplicit
    "有前款所列情形之一，拒绝人民警察查验居民身份证的，依照有关法律规定，分别不同情形，采取措施予以处理。"
    [.art15p2Refusal]

@[norm_projection] def nvArt15p2Projection : LegalModel.EnumerationProjection nvArt15p2Model :=
  nvArt15p2Map.statement .procedure "人民警察"
    (decode := nvArt15p2Map.decodeExact
      "依照有关法律规定，分别不同情形，采取措施予以处理"
      "有前款所列情形之一，拒绝人民警察查验居民身份证的，依照有关法律规定，分别不同情形，采取措施予以处理。")
    (prerequisites := ["有前款所列情形之一", "拒绝人民警察查验居民身份证"])

@[legal_model] def nvArt15p3Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 15) "3"
    "任何组织或者个人不得扣押居民身份证。但是，公安机关依照《中华人民共和国刑事诉讼法》执行监视居住强制措施的情形除外。").literalModel
    "普遍禁止扣押居民身份证，仅限公安机关依法执行监视居住例外。"
    "定位第15条第3款，规则见 seizureBan。" [.art15p3SeizureBan]

@[legal_model] def nvArt15p3Map : LegalModel.EnumerationMapping nvArt15p3Model :=
  nvArt15p3Model.mapSingleExplicit
    "任何组织或者个人不得扣押居民身份证。但是，公安机关依照《中华人民共和国刑事诉讼法》执行监视居住强制措施的情形除外。"
    [.art15p3SeizureBan]

@[norm_projection] def nvArt15p3Projection : LegalModel.EnumerationProjection nvArt15p3Model :=
  nvArt15p3Map.statement .prohibition "任何组织或者个人"
    (decode := nvArt15p3Map.decodeExact
      "不得扣押居民身份证"
      "任何组织或者个人不得扣押居民身份证。但是，公安机关依照《中华人民共和国刑事诉讼法》执行监视居住强制措施的情形除外。")
    (exceptions := ["公安机关依照《中华人民共和国刑事诉讼法》执行监视居住强制措施的情形除外"])

@[legal_model] def nvArt19p1Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "1"
    "国家机关或者金融、电信、交通、教育、医疗等单位的工作人员泄露在履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处五千元罚款，有违法所得的，没收违法所得。").literalModel
    "工作人员泄露证载个人信息按是否构罪分流刑事责任与拘留罚款。"
    "定位第19条第1款，规则见 breach 与 liability。" [.art19p1StaffLeak]

@[legal_model] def nvArt19p1Map : LegalModel.EnumerationMapping nvArt19p1Model :=
  nvArt19p1Model.mapSingleExplicit
    "国家机关或者金融、电信、交通、教育、医疗等单位的工作人员泄露在履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处五千元罚款，有违法所得的，没收违法所得。"
    [.art19p1StaffLeak]

@[norm_projection] def nvArt19p1Projection : LegalModel.EnumerationProjection nvArt19p1Model :=
  nvArt19p1Map.statement .penalty "国家机关或者金融、电信、交通、教育、医疗等单位的工作人员"
    (decode := nvArt19p1Map.decodeExact
      "构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处五千元罚款，有违法所得的，没收违法所得"
      "国家机关或者金融、电信、交通、教育、医疗等单位的工作人员泄露在履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处五千元罚款，有违法所得的，没收违法所得。")
    (prerequisites := ["泄露在履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息"])
    (quantityConstraint := some "十日以上十五日以下拘留；五千元罚款")

@[legal_model] def nvArt19p2Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "2"
    "单位有前款行为，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关对其直接负责的主管人员和其他直接责任人员，处十日以上十五日以下拘留，并处十万元以上五十万元以下罚款，有违法所得的，没收违法所得。").literalModel
    "单位泄露证载个人信息按是否构罪分流刑事责任与对责任人员的拘留及十万至五十万元罚款。"
    "定位第19条第2款，规则见 unitLiability。" [.art19p2UnitLeak]

@[legal_model] def nvArt19p2Map : LegalModel.EnumerationMapping nvArt19p2Model :=
  nvArt19p2Model.mapSingleExplicit
    "单位有前款行为，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关对其直接负责的主管人员和其他直接责任人员，处十日以上十五日以下拘留，并处十万元以上五十万元以下罚款，有违法所得的，没收违法所得。"
    [.art19p2UnitLeak]

@[norm_projection] def nvArt19p2Projection : LegalModel.EnumerationProjection nvArt19p2Model :=
  nvArt19p2Map.statement .penalty "单位直接负责的主管人员和其他直接责任人员"
    (decode := nvArt19p2Map.decodeExact
      "构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关处十日以上十五日以下拘留，并处十万元以上五十万元以下罚款，有违法所得的，没收违法所得"
      "单位有前款行为，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关对其直接负责的主管人员和其他直接责任人员，处十日以上十五日以下拘留，并处十万元以上五十万元以下罚款，有违法所得的，没收违法所得。")
    (prerequisites := ["单位有前款行为"])
    (quantityConstraint := some "十日以上十五日以下拘留；十万元以上五十万元以下罚款")

@[legal_model] def nvArt19p3Model : LegalModel (List ProcedureNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 19) "3"
    "有前两款行为，对他人造成损害的，依法承担民事责任。").literalModel
    "实施前两款泄露行为并对他人造成损害的依法承担民事责任。"
    "定位第19条第3款，规则见 civil 与 unifiedCivil。" [.art19p3Civil]

@[legal_model] def nvArt19p3Map : LegalModel.EnumerationMapping nvArt19p3Model :=
  nvArt19p3Model.mapSingleExplicit
    "有前两款行为，对他人造成损害的，依法承担民事责任。" [.art19p3Civil]

@[norm_projection] def nvArt19p3Projection : LegalModel.EnumerationProjection nvArt19p3Model :=
  nvArt19p3Map.statement .penalty "有前两款行为的行为人"
    (decode := nvArt19p3Map.decodeExact
      "依法承担民事责任" "有前两款行为，对他人造成损害的，依法承担民事责任。")
    (prerequisites := ["对他人造成损害"])

end CnLaw.Semantics.IdentityCard.Procedures
