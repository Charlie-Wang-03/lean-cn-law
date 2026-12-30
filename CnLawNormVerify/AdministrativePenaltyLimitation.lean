import CnLawNormVerify.Adapter
import CnLaw.Semantics.Administrative.AdministrativePenalty.LimitationExact

/-! 《行政处罚法》第 36 条精确期限入口的 Norm–Semantics 投影。

抽取边界披露：全国 Norm 快照把第 36 条拆成两条已抽取记录——第一款仅抽取
“二年内未被发现／不再给予行政处罚”句及其例外但书“法律另有规定的除外”；
第二款抽取发生日与连续/继续状态终了日起算句。第一款后半段的五年档要件
（公民生命健康安全、金融安全、有危害后果、延长至五年）未进入结构化抽取字段；
本投影不宣称快照已覆盖五年档要件，精确规则与三态事实由 `LimitationExact`
模型及其定理独立核验。 -/

namespace CnLawNormVerify.AdministrativePenaltyLimitation

open CnLaw CnLawNormVerify CnLaw.LawSource

private def locate (article : Nat) (paragraph : String) : Provision :=
  ⟨.registered "cn_04_026", "2021-01-22", ArticleId.ordinary article, paragraph⟩

/-- 第 36 条快照投影：核对两款抽取句、版本回退、模型引句与快照记录逐句一致，
并核对第一款记录的例外但书字段。返回项均为布尔核验结果。 -/
def art36Checks (snapshot : Snapshot) : List Bool :=
  let p1 := locate 36 "1"
  let p2 := locate 36 "2"
  let source :=
    CnLaw.Semantics.AdministrativePenaltyLimitationExact.administrativePenaltyLimitationExactModel.reading.source
  let p1Source :=
    CnLaw.Semantics.AdministrativePenaltyLimitationExact.art36Record1Model.reading.source
  let p2Source :=
    CnLaw.Semantics.AdministrativePenaltyLimitationExact.art36Record2Model.reading.source
  [ source.provision == locate 36 "1-2",
    (lookup p1 snapshot).decode (fun rs => some (rs.map (·.quote))) ==
      some ["违法行为在二年内未被发现的，不再给予行政处罚；"],
    (lookup p2 snapshot).decode (fun rs => some (rs.map (·.quote))) ==
      some ["前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。"],
    -- 模型第一款/第二款引句与快照记录逐句一致：改模型引句年限（二年→三年）即失败。
    p1Source.quotation == "违法行为在二年内未被发现的，不再给予行政处罚；",
    p2Source.quotation == "前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。",
    -- 例外字段：第一款记录但书与模型登记的“法律另有规定的除外”一致。
    (lookup p1 snapshot).decode (fun rs =>
      some (rs.all fun r => r.exc == ["法律另有规定的除外"])) == some true,
    lookup p1 { snapshot with edition := "2021-07-15" } == .unavailableEdition,
    -- 模型全条引句逐字相等：引句年限字面（二年/五年）被改错即失败，不仅查后缀。
    source.quotation == "违法行为在二年内未被发现的，不再给予行政处罚；涉及公民生命健康安全、金融安全且有危害后果的，上述期限延长至五年。法律另有规定的除外。前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。" ]

end CnLawNormVerify.AdministrativePenaltyLimitation
