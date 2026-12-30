import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Generated.CivilCommercial.CompanyLaw.Part001
import CnLaw.Generated.CivilCommercial.CompanyLaw.Part002

/-!
# 最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）

2020 修正，法释〔2020〕18 号，2020-12-29 公布，2021-01-01 施行，共 27 条，现行有效。
固定公开镜像（公有领域官方文本）：
https://github.com/lexifina/china-law/blob/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）/

本模块只核验该司法解释自身规则结构，不重复既有《公司法》条文模块的证明：
1. 第1—6条：决议瑕疵诉讼的原告、当事人、轻微瑕疵例外、决议不成立五项事由与善意相对人保护；
2. 第7—12条：股东知情权的起诉资格、不正当目的四项、实质剥夺抗辩、判决执行辅助与赔偿责任；
3. 第13—15条：利润分配诉讼的当事人、具体分配方案执行与无方案驳回的例外；
4. 第16—26条：继承不触发优先购买权、对外转让通知/同意/同等条件/行使期间、转让股东放弃及赔偿、
   拍卖与产权交易规则、代表诉讼的主体、胜诉利益与合理费用；
5. 第27条：时间适用范围。

条文仍援引 2018 年修正《公司法》旧条号。模型仅依据 2023 年修订《公司法》
（2024-07-01 施行）的生成骨架核验被引条/款编号是否存在；结构存在与否不等于实质规则延续，
也不因此认定本司法解释整体失效。旧条号衔接与实质对应留待法学复核，不虚构新的正式条号映射。
所有未核定事实以 `FactStatus` 保留；定理仅作规则结构核验与边界对照，防误报、不作为缺陷入库。
-/

namespace CnLaw.Semantics.CompanyLaw.InterpretationIV

open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Generated.CompanyLaw

/-! ## 法源原文（固定公开镜像，第1—27条） -/

@[legal_source] def art1 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 1, "1"⟩
  quotation := "公司股东、董事、监事等请求确认股东会或者股东大会、董事会决议无效或者不成立的，人民法院应当依法予以受理。"

@[legal_source] def art2 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 2, "1"⟩
  quotation := "依据民法典第八十五条、公司法第二十二条第二款请求撤销股东会或者股东大会、董事会决议的原告，应当在起诉时具有公司股东资格。"

@[legal_source] def art3 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 3, "1"⟩
  quotation := "原告请求确认股东会或者股东大会、董事会决议不成立、无效或者撤销决议的案件，应当列公司为被告。对决议涉及的其他利害关系人，可以依法列为第三人。一审法庭辩论终结前，其他有原告资格的人以相同的诉讼请求申请参加前款规定诉讼的，可以列为共同原告。"

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 4, "1"⟩
  quotation := "股东请求撤销股东会或者股东大会、董事会决议，符合民法典第八十五条、公司法第二十二条第二款规定的，人民法院应当予以支持，但会议召集程序或者表决方式仅有轻微瑕疵，且对决议未产生实质影响的，人民法院不予支持。"

@[legal_source] def art5 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 5, "1"⟩
  quotation := "股东会或者股东大会、董事会决议存在下列情形之一，当事人主张决议不成立的，人民法院应当予以支持：（一）公司未召开会议的，但依据公司法第三十七条第二款或者公司章程规定可以不召开股东会或者股东大会而直接作出决定，并由全体股东在决定文件上签名、盖章的除外；（二）会议未对决议事项进行表决的；（三）出席会议的人数或者股东所持表决权不符合公司法或者公司章程规定的；（四）会议的表决结果未达到公司法或者公司章程规定的通过比例的；（五）导致决议不成立的其他情形。"

@[legal_source] def art6 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 6, "1"⟩
  quotation := "股东会或者股东大会、董事会决议被人民法院判决确认无效或者撤销的，公司依据该决议与善意相对人形成的民事法律关系不受影响。"

@[legal_source] def art7 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 7, "1"⟩
  quotation := "股东依据公司法第三十三条、第九十七条或者公司章程的规定，起诉请求查阅或者复制公司特定文件材料的，人民法院应当依法予以受理。公司有证据证明前款规定的原告在起诉时不具有公司股东资格的，人民法院应当驳回起诉，但原告有初步证据证明在持股期间其合法权益受到损害，请求依法查阅或者复制其持股期间的公司特定文件材料的除外。"

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 8, "1"⟩
  quotation := "有限责任公司有证据证明股东存在下列情形之一的，人民法院应当认定股东有公司法第三十三条第二款规定的“不正当目的”：（一）股东自营或者为他人经营与公司主营业务有实质性竞争关系业务的，但公司章程另有规定或者全体股东另有约定的除外；（二）股东为了向他人通报有关信息查阅公司会计账簿，可能损害公司合法利益的；（三）股东在向公司提出查阅请求之日前的三年内，曾通过查阅公司会计账簿，向他人通报有关信息损害公司合法利益的；（四）股东有不正当目的的其他情形。"

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 9, "1"⟩
  quotation := "公司章程、股东之间的协议等实质性剥夺股东依据公司法第三十三条、第九十七条规定查阅或者复制公司文件材料的权利，公司以此为由拒绝股东查阅或者复制的，人民法院不予支持。"

@[legal_source] def art10 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 10, "1"⟩
  quotation := "人民法院审理股东请求查阅或者复制公司特定文件材料的案件，对原告诉讼请求予以支持的，应当在判决中明确查阅或者复制公司特定文件材料的时间、地点和特定文件材料的名录。股东依据人民法院生效判决查阅公司文件材料的，在该股东在场的情况下，可以由会计师、律师等依法或者依据执业行为规范负有保密义务的中介机构执业人员辅助进行。"

@[legal_source] def art11 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 11, "1"⟩
  quotation := "股东行使知情权后泄露公司商业秘密导致公司合法利益受到损害，公司请求该股东赔偿相关损失的，人民法院应当予以支持。根据本规定第十条辅助股东查阅公司文件材料的会计师、律师等泄露公司商业秘密导致公司合法利益受到损害，公司请求其赔偿相关损失的，人民法院应当予以支持。"

@[legal_source] def art12 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 12, "1"⟩
  quotation := "公司董事、高级管理人员等未依法履行职责，导致公司未依法制作或者保存公司法第三十三条、第九十七条规定的公司文件材料，给股东造成损失，股东依法请求负有相应责任的公司董事、高级管理人员承担民事赔偿责任的，人民法院应当予以支持。"

@[legal_source] def art13 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 13, "1"⟩
  quotation := "股东请求公司分配利润案件，应当列公司为被告。一审法庭辩论终结前，其他股东基于同一分配方案请求分配利润并申请参加诉讼的，应当列为共同原告。"

@[legal_source] def art14 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 14, "1"⟩
  quotation := "股东提交载明具体分配方案的股东会或者股东大会的有效决议，请求公司分配利润，公司拒绝分配利润且其关于无法执行决议的抗辩理由不成立的，人民法院应当判决公司按照决议载明的具体分配方案向股东分配利润。"

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 15, "1"⟩
  quotation := "股东未提交载明具体分配方案的股东会或者股东大会决议，请求公司分配利润的，人民法院应当驳回其诉讼请求，但违反法律规定滥用股东权利导致公司不分配利润，给其他股东造成损失的除外。"

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 16, "1"⟩
  quotation := "有限责任公司的自然人股东因继承发生变化时，其他股东主张依据公司法第七十一条第三款规定行使优先购买权的，人民法院不予支持，但公司章程另有规定或者全体股东另有约定的除外。"

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 17, "1"⟩
  quotation := "有限责任公司的股东向股东以外的人转让股权，应就其股权转让事项以书面或者其他能够确认收悉的合理方式通知其他股东征求同意。其他股东半数以上不同意转让，不同意的股东不购买的，人民法院应当认定视为同意转让。经股东同意转让的股权，其他股东主张转让股东应当向其以书面或者其他能够确认收悉的合理方式通知转让股权的同等条件的，人民法院应当予以支持。经股东同意转让的股权，在同等条件下，转让股东以外的其他股东主张优先购买的，人民法院应当予以支持，但转让股东依据本规定第二十条放弃转让的除外。"

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 18, "1"⟩
  quotation := "人民法院在判断是否符合公司法第七十一条第三款及本规定所称的“同等条件”时，应当考虑转让股权的数量、价格、支付方式及期限等因素。"

@[legal_source] def art19 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 19, "1"⟩
  quotation := "有限责任公司的股东主张优先购买转让股权的，应当在收到通知后，在公司章程规定的行使期间内提出购买请求。公司章程没有规定行使期间或者规定不明确的，以通知确定的期间为准，通知确定的期间短于三十日或者未明确行使期间的，行使期间为三十日。"

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 20, "1"⟩
  quotation := "有限责任公司的转让股东，在其他股东主张优先购买后又不同意转让股权的，对其他股东优先购买的主张，人民法院不予支持，但公司章程另有规定或者全体股东另有约定的除外。其他股东主张转让股东赔偿其损失合理的，人民法院应当予以支持。"

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 21, "1"⟩
  quotation := "有限责任公司的股东向股东以外的人转让股权，未就其股权转让事项征求其他股东意见，或者以欺诈、恶意串通等手段，损害其他股东优先购买权，其他股东主张按照同等条件购买该转让股权的，人民法院应当予以支持，但其他股东自知道或者应当知道行使优先购买权的同等条件之日起三十日内没有主张，或者自股权变更登记之日起超过一年的除外。前款规定的其他股东仅提出确认股权转让合同及股权变动效力等请求，未同时主张按照同等条件购买转让股权的，人民法院不予支持，但其他股东非因自身原因导致无法行使优先购买权，请求损害赔偿的除外。股东以外的股权受让人，因股东行使优先购买权而不能实现合同目的的，可以依法请求转让股东承担相应民事责任。"

@[legal_source] def art22 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 22, "1"⟩
  quotation := "通过拍卖向股东以外的人转让有限责任公司股权的，适用公司法第七十一条第二款、第三款或者第七十二条规定的“书面通知”“通知”“同等条件”时，根据相关法律、司法解释确定。在依法设立的产权交易场所转让有限责任公司国有股权的，适用公司法第七十一条第二款、第三款或者第七十二条规定的“书面通知”“通知”“同等条件”时，可以参照产权交易场所的交易规则。"

@[legal_source] def art23 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 23, "1"⟩
  quotation := "监事会或者不设监事会的有限责任公司的监事依据公司法第一百五十一条第一款规定对董事、高级管理人员提起诉讼的，应当列公司为原告，依法由监事会主席或者不设监事会的有限责任公司的监事代表公司进行诉讼。董事会或者不设董事会的有限责任公司的执行董事依据公司法第一百五十一条第一款规定对监事提起诉讼的，或者依据公司法第一百五十一条第三款规定对他人提起诉讼的，应当列公司为原告，依法由董事长或者执行董事代表公司进行诉讼。"

@[legal_source] def art24 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 24, "1"⟩
  quotation := "符合公司法第一百五十一条第一款规定条件的股东，依据公司法第一百五十一条第二款、第三款规定，直接对董事、监事、高级管理人员或者他人提起诉讼的，应当列公司为第三人参加诉讼。一审法庭辩论终结前，符合公司法第一百五十一条第一款规定条件的其他股东，以相同的诉讼请求申请参加诉讼的，应当列为共同原告。"

@[legal_source] def art25 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 25, "1"⟩
  quotation := "股东依据公司法第一百五十一条第二款、第三款规定直接提起诉讼的案件，胜诉利益归属于公司。股东请求被告直接向其承担民事责任的，人民法院不予支持。"

@[legal_source] def art26 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 26, "1"⟩
  quotation := "股东依据公司法第一百五十一条第二款、第三款规定直接提起诉讼的案件，其诉讼请求部分或者全部得到人民法院支持的，公司应当承担股东因参加诉讼支付的合理费用。"

@[legal_source] def art27 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 27, "1"⟩
  quotation := "本规定自2017年9月1日起施行。本规定施行后尚未终审的案件，适用本规定；本规定施行前已经终审的案件，或者适用审判监督程序再审的案件，不适用本规定。"

/-! ## 三值判断的纯逻辑辅助引理 -/

/-- 纯逻辑辅助；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值析取达到成立状态的纯逻辑等价"]
theorem fact_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 纯逻辑辅助；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值否定达到成立状态的纯逻辑等价"]
theorem fact_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 纯逻辑辅助；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值布尔转换达到成立状态的纯逻辑等价"]
theorem ofBool_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

/-! ## 第1—6条：决议瑕疵诉讼 -/

@[legal_model] structure ResolutionRequest where
  eligibleRequester : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def acceptsResolutionAction (r : ResolutionRequest) : FactStatus :=
  r.eligibleRequester

@[legal_model] def resolutionActionBinding : LegalModel (ResolutionRequest → FactStatus) :=
  ⟨{ source := art1, methods := [.literal]
     conclusion := "股东、董事、监事等请求确认股东会或者股东大会、董事会决议无效或者不成立的，法院应依法受理。"
     scopeNote := "仅核验受理层面的请求人范围，不判断实体决议是否无效或不成立。"
     externalFacts := ["请求人是否属于股东、董事、监事等法定主体。"] }, acceptsResolutionAction⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem resolution_action_iff (r : ResolutionRequest) :
    acceptsResolutionAction r = .established ↔ r.eligibleRequester = .established := Iff.rfl

@[legal_model] def revocationStanding (shareholderAtFiling : FactStatus) : FactStatus :=
  shareholderAtFiling

@[legal_model] def revocationStandingBinding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art2, methods := [.literal]
     conclusion := "依据民法典第八十五条、公司法第二十二条第二款请求撤销决议的原告，须在起诉时具有公司股东资格。"
     scopeNote := "仅核验撤销决议之诉的起诉时股东资格，不判断起诉后资格变化。"
     externalFacts := ["起诉时是否具有公司股东资格。"] }, revocationStanding⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem revocation_standing_iff (s : FactStatus) :
    revocationStanding s = .established ↔ s = .established := Iff.rfl

@[legal_model] structure ResolutionPartyFacts where
  companyAsDefendant : FactStatus
  otherInterestedParty : FactStatus
  sameClaim : FactStatus
  applicantQualified : FactStatus
  beforeDebateEnd : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ResolutionPartyRoles where
  defendantRole : FactStatus
  thirdPartyRole : FactStatus
  coPlaintiffRole : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def resolutionPartyRoles (f : ResolutionPartyFacts) : ResolutionPartyRoles :=
  { defendantRole := f.companyAsDefendant
    thirdPartyRole := f.otherInterestedParty
    coPlaintiffRole := FactStatus.all [f.sameClaim, f.applicantQualified, f.beforeDebateEnd] }

@[legal_model] def resolutionPartyBinding : LegalModel (ResolutionPartyFacts → ResolutionPartyRoles) :=
  ⟨{ source := art3, methods := [.literal]
     conclusion := "决议瑕疵案件应列公司为被告；其他利害关系人可列为第三人；辩论终结前其他有资格者以相同请求申请参加可列为共同原告。"
     scopeNote := "仅核验诉讼主体角色，不判断其他利害关系人是否实际参加。"
     externalFacts := ["公司被列为被告、其他利害关系人、相同诉讼请求、原告资格及一审法庭辩论终结前时点。"] }, resolutionPartyRoles⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem resolution_party_iff (f : ResolutionPartyFacts) :
    (resolutionPartyRoles f).defendantRole = .established ↔ f.companyAsDefendant = .established := Iff.rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem resolution_co_plaintiff_iff (f : ResolutionPartyFacts) :
    (resolutionPartyRoles f).coPlaintiffRole = .established ↔
      f.sameClaim = .established ∧ f.applicantQualified = .established ∧
      f.beforeDebateEnd = .established := by
  simp [resolutionPartyRoles, FactStatus.all_eq_established_iff]

@[legal_model] structure RevocationGrounds where
  conformsGrounds : FactStatus
  minorProcedureOnly : FactStatus
  noSubstantialEffect : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def revocationSupported (g : RevocationGrounds) : FactStatus :=
  g.conformsGrounds.and (g.minorProcedureOnly.and g.noSubstantialEffect).not

@[legal_model] def revocationModel : LegalModel (RevocationGrounds → FactStatus) :=
  ⟨{ source := art4, methods := [.literal]
     conclusion := "符合撤销要件时原则支持，但仅有轻微程序瑕疵且未产生实质影响的除外。"
     scopeNote := "不判断轻微瑕疵与实质影响的个案认定，也不处理其他撤销事由。"
     externalFacts := ["是否符合民法典第八十五条、公司法第二十二条第二款、瑕疵是否轻微且无实质影响。"] }, revocationSupported⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem revocation_supported_iff (g : RevocationGrounds) :
    revocationSupported g = .established ↔
      g.conformsGrounds = .established ∧
        (g.minorProcedureOnly = .negated ∨ g.noSubstantialEffect = .negated) := by
  rcases g with ⟨c, m, n⟩
  cases c <;> cases m <;> cases n <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem revocation_minor_exception (g : RevocationGrounds)
    (hc : g.conformsGrounds = .established)
    (hm : g.minorProcedureOnly = .established)
    (hn : g.noSubstantialEffect = .established) :
    revocationSupported g = .negated := by
  simp [revocationSupported, hc, hm, hn, FactStatus.and, FactStatus.not]

@[legal_model, legal_non_action] inductive FormationGround where
  | noMeeting
  | noVote
  | attendanceOrVotes
  | approvalRatio
  | other
  deriving DecidableEq, Repr

@[legal_model] def formationGroundScope : List FormationGround :=
  [.noMeeting, .noVote, .attendanceOrVotes, .approvalRatio, .other]

@[legal_model] def formationGroundScopeBinding : LegalModel (List FormationGround) :=
  ⟨{ source := art5, methods := [.literal]
     conclusion := "第5条第1款列明决议不成立的三项具体程序事由、人数或表决权事由、通过比例事由及其他兜底情形。"
     scopeNote := "仅列明本条第（一）至（五）项的事由类型，不判断具体案件是否成立。"
     externalFacts := ["会议召开、表决、出席人数或表决权、通过比例及兜底情形。"] }, formationGroundScope⟩

@[legal_model] def formationGroundMapping : LegalModel.EnumerationMapping formationGroundScopeBinding :=
  { entries := [("公司未召开会议", [.noMeeting]),
      ("会议未对决议事项进行表决", [.noVote]),
      ("出席会议的人数或者股东所持表决权不符合", [.attendanceOrVotes]),
      ("会议的表决结果未达到", [.approvalRatio]),
      ("导致决议不成立的其他情形", [.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure FormationDefects where
  meetingHeld : FactStatus
  unanimousWrittenException : FactStatus
  voted : FactStatus
  attendanceConform : FactStatus
  approvalMet : FactStatus
  otherGround : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def formationGroundStatus (d : FormationDefects) : FormationGround → FactStatus
  | .noMeeting => d.meetingHeld.not.and d.unanimousWrittenException.not
  | .noVote => d.voted.not
  | .attendanceOrVotes => d.attendanceConform.not
  | .approvalRatio => d.approvalMet.not
  | .other => d.otherGround

@[legal_model] def formationGroundStatusBinding :
    LegalModel (FormationDefects → FormationGround → FactStatus) :=
  ⟨{ source := art5, methods := [.literal]
     conclusion := "未召开会议以全体股东书面决定例外为阻断；未表决、人数或表决权不符、未达通过比例及其他情形分别核验。"
     scopeNote := "例外仅列公司法第三十七条第二款或章程规定且全体股东签名盖章；旧条号衔接待法学复核。"
     externalFacts := ["是否召开会议、是否属于全体股东书面决定例外、是否表决、人数或表决权、通过比例及兜底事实。"] },
    formationGroundStatus⟩

@[legal_model] def formationUnformed (d : FormationDefects) : FactStatus :=
  FactStatus.or (formationGroundStatus d .noMeeting)
    (FactStatus.or (formationGroundStatus d .noVote)
      (FactStatus.or (formationGroundStatus d .attendanceOrVotes)
        (FactStatus.or (formationGroundStatus d .approvalRatio)
          (formationGroundStatus d .other))))

@[legal_model] def formationUnformedBinding : LegalModel (FormationDefects → FactStatus) :=
  ⟨{ source := art5, methods := [.literal, .systematic]
     conclusion := "五项事由任一成立即支持决议不成立主张；各项均需满足法定要件。"
     scopeNote := "仅核验五项法定事由，不把未列入事项自动归入兜底。"
     supporting := [⟨art4, .relatedProvision, "轻微程序瑕疵规则与不成立事由分别适用。"⟩]
     externalFacts := ["各事由的构成事实与全体股东书面决定例外。"] }, formationUnformed⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem formation_ground_status_iff (d : FormationDefects) (g : FormationGround) :
    formationGroundStatus d g = .established ↔
      match g with
      | .noMeeting => d.meetingHeld = .negated ∧ d.unanimousWrittenException = .negated
      | .noVote => d.voted = .negated
      | .attendanceOrVotes => d.attendanceConform = .negated
      | .approvalRatio => d.approvalMet = .negated
      | .other => d.otherGround = .established := by
  cases g <;> simp [formationGroundStatus, FactStatus.and_eq_established_iff, fact_not_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem formation_unformed_iff (d : FormationDefects) :
    formationUnformed d = .established ↔
      (d.meetingHeld = .negated ∧ d.unanimousWrittenException = .negated) ∨
      d.voted = .negated ∨ d.attendanceConform = .negated ∨
      d.approvalMet = .negated ∨ d.otherGround = .established := by
  simp [formationUnformed, formationGroundStatus, fact_or_established_iff,
    FactStatus.and_eq_established_iff, fact_not_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem written_unanimous_exception_blocks (d : FormationDefects)
    (he : d.unanimousWrittenException = .established) :
    formationGroundStatus d .noMeeting ≠ .established := by
  intro h
  cases hm : d.meetingHeld <;>
    simp [formationGroundStatus, he, hm, FactStatus.not, FactStatus.and] at h

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem formation_examples :
    let base : FormationDefects :=
      ⟨.established, .negated, .established, .established, .established, .negated⟩
    formationUnformed base = .negated ∧
    formationUnformed { base with voted := .negated } = .established ∧
    formationUnformed { base with voted := .undetermined } = .undetermined ∧
    formationGroundStatus { base with meetingHeld := .negated } .noMeeting = .established ∧
    formationGroundStatus
      (⟨.negated, .established, .established, .established, .established, .negated⟩ :
        FormationDefects) .noMeeting = .negated := by decide

@[legal_model] structure CounterpartyProtection where
  resolutionInvalidated : FactStatus
  relationBasedOnResolution : FactStatus
  counterpartyGoodFaith : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def counterpartyRelationshipUnaffected (f : CounterpartyProtection) : FactStatus :=
  FactStatus.all [f.resolutionInvalidated, f.relationBasedOnResolution, f.counterpartyGoodFaith]

@[legal_model] def counterpartyProtectionBinding : LegalModel (CounterpartyProtection → FactStatus) :=
  ⟨{ source := art6, methods := [.literal]
     conclusion := "决议被判决确认无效或撤销时，公司依据该决议与善意相对人形成的民事法律关系不受影响。"
     scopeNote := "仅核验善意相对人保护要件，不判断相对人是否善意或关系是否已成立。"
     externalFacts := ["决议被确认无效或撤销的生效判决、关系基于该决议形成、相对人善意。"] },
    counterpartyRelationshipUnaffected⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem counterparty_protection_iff (f : CounterpartyProtection) :
    counterpartyRelationshipUnaffected f = .established ↔
      f.resolutionInvalidated = .established ∧
      f.relationBasedOnResolution = .established ∧
      f.counterpartyGoodFaith = .established := by
  simp [counterpartyRelationshipUnaffected, FactStatus.all_eq_established_iff]

/-! ## 第7—12条：股东知情权 -/

@[legal_model] structure InspectionStandingFacts where
  shareholderAtFiling : FactStatus
  preliminaryEvidenceOfHarm : FactStatus
  requestsHoldingPeriodMaterials : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def inspectionStanding (f : InspectionStandingFacts) : FactStatus :=
  f.shareholderAtFiling.or (f.preliminaryEvidenceOfHarm.and f.requestsHoldingPeriodMaterials)

@[legal_model] def inspectionStandingBinding : LegalModel (InspectionStandingFacts → FactStatus) :=
  ⟨{ source := art7, methods := [.literal]
     conclusion := "股东依公司法第三十三条、第九十七条或章程起诉查阅复制材料应受理；起诉时无股东资格原则驳回，但持股期间权益受损并请求持股期间材料的例外。"
     scopeNote := "仅核验起诉资格与持股期间例外，不判断材料范围或查阅目的是否正当。"
     externalFacts := ["起诉时股东资格、初步证据、持股期间权益受损及请求材料所属期间。"] },
    inspectionStanding⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_standing_iff (f : InspectionStandingFacts) :
    inspectionStanding f = .established ↔
      f.shareholderAtFiling = .established ∨
        (f.preliminaryEvidenceOfHarm = .established ∧
          f.requestsHoldingPeriodMaterials = .established) := by
  simp [inspectionStanding, fact_or_established_iff, FactStatus.and_eq_established_iff]

@[legal_model, legal_non_action] inductive ImproperPurposeGround where
  | selfCompeting
  | tipOff
  | priorTipOff
  | other
  deriving DecidableEq, Repr

@[legal_model] def improperPurposeScope : List ImproperPurposeGround :=
  [.selfCompeting, .tipOff, .priorTipOff, .other]

@[legal_model] def improperPurposeScopeBinding : LegalModel (List ImproperPurposeGround) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "第8条列明认定有限责任公司股东不正当目的的四项情形。"
     scopeNote := "仅列明第（一）至（四）项，不判断个案证据是否充分。"
     externalFacts := ["自营或为他人经营竞争业务、通报信息、三年内先例及其他不正当目的。"] },
    improperPurposeScope⟩

@[legal_model] def improperPurposeMapping : LegalModel.EnumerationMapping improperPurposeScopeBinding :=
  { entries := [("实质性竞争关系", [.selfCompeting]),
      ("向他人通报有关信息", [.tipOff]),
      ("三年内", [.priorTipOff]),
      ("其他情形", [.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第8条“提出查阅请求之日前的三年内”：以公历日期与 `addYearsClamped? 3`
计算三年窗口末日；无效日期、未来先例或缺失日期 fail-closed 为未定。 -/
@[legal_model] def withinThreeYears (requestDate priorDisclosureDate : Ymd) : FactStatus :=
  if !requestDate.valid || !priorDisclosureDate.valid then .undetermined
  else
    match priorDisclosureDate.addYearsClamped? 3 with
    | none => .undetermined
    | some deadline =>
        if requestDate.lt priorDisclosureDate then .undetermined
        else if requestDate.le deadline then .established
        else .negated

@[legal_model] def withinThreeYearsBinding : LegalModel (Ymd → Ymd → FactStatus) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "提出查阅请求之日前三年内以公历年计算：以先例披露日加三年（遇无可对应日按月末日）为窗口末日，请求日不晚于该末日且在先例日之后或当日为期内；超过三年为越界。"
     scopeNote := "以 `CnLaw.TimePeriod.Ymd` 与 `addYearsClamped? 3` 精确计算公历年窗口；无效日期、先例日晚于请求日或缺失日期 fail-closed 保留未定。"
     assumptions := ["三年按公历年计算，末日计入；2月29日加年遇平年按2月28日处理。"]
     externalFacts := ["请求查阅日、先例披露日及两日期是否有效。"] }, withinThreeYears⟩

@[legal_model] def priorPeriodStatus
    (requestDate priorDisclosureDate : Option Ymd) : FactStatus :=
  match requestDate, priorDisclosureDate with
  | some r, some p => withinThreeYears r p
  | _, _ => .undetermined

@[legal_model] def priorPeriodStatusBinding : LegalModel (Option Ymd → Option Ymd → FactStatus) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "三年内时间边界按公历日期精确判定，任一日期缺失时保留未定。"
     scopeNote := "不将缺失或无效日期当作未发生先例；只核验时间门槛输入状态。"
     assumptions := ["三年按公历自然年计算，采用 `Ymd.addYearsClamped? 3`。"]
     externalFacts := ["先例披露日与本次请求日的公历日期。"] }, priorPeriodStatus⟩

@[legal_model] structure ImproperPurposeFacts where
  selfOrForOtherCompeting : FactStatus
  charterOrUnanimousException : FactStatus
  toTipOffOthers : FactStatus
  possibleHarmToCompany : FactStatus
  priorDisclosure : FactStatus
  priorDisclosureDate : Option Ymd
  inspectionRequestDate : Option Ymd
  otherImproperPurpose : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def improperGroundStatus (f : ImproperPurposeFacts) :
    ImproperPurposeGround → FactStatus
  | .selfCompeting =>
      f.selfOrForOtherCompeting.and f.charterOrUnanimousException.not
  | .tipOff => f.toTipOffOthers.and f.possibleHarmToCompany
  | .priorTipOff =>
      f.priorDisclosure.and
        (priorPeriodStatus f.inspectionRequestDate f.priorDisclosureDate)
  | .other => f.otherImproperPurpose

@[legal_model] def improperGroundStatusBinding :
    LegalModel (ImproperPurposeFacts → ImproperPurposeGround → FactStatus) :=
  ⟨{ source := art8, methods := [.literal]
     conclusion := "竞争业务以章程或全体股东约定除外；通报信息须可能损害公司合法利益；三年内先例须曾披露并损害公司利益；兜底另列。"
     scopeNote := "不判断竞争关系、可能损害或证据证明力的个案认定。"
     externalFacts := ["主营业务与竞争关系、章程或全体股东约定、通报目的、可能损害、先例披露及日期、其他目的。"] },
    improperGroundStatus⟩

@[legal_model] def improperPurposeEstablished (f : ImproperPurposeFacts) : FactStatus :=
  FactStatus.or (improperGroundStatus f .selfCompeting)
    (FactStatus.or (improperGroundStatus f .tipOff)
      (FactStatus.or (improperGroundStatus f .priorTipOff)
        (improperGroundStatus f .other)))

@[legal_model] def improperPurposeBinding : LegalModel (ImproperPurposeFacts → FactStatus) :=
  ⟨{ source := art8, methods := [.literal, .systematic]
     conclusion := "四项不正当目的情形任一成立即认定存在公司法第三十三条第二款规定的不正当目的。"
     scopeNote := "仅核验四项情形，不处理公司举证责任分配。"
     supporting := [⟨art9, .relatedProvision, "章程或协议不得实质性剥夺知情权。"⟩]
     externalFacts := ["第（一）至（四）项各项构成事实及时间日期。"] }, improperPurposeEstablished⟩

/-- 全称失序保护：任一日期无效时三年窗口保留未定。 -/
theorem withinThreeYears_invalid_fail_closed (r p : Ymd)
    (h : r.valid = false ∨ p.valid = false) :
    withinThreeYears r p = .undetermined := by
  rcases h with h | h <;> simp [withinThreeYears, h]

/-- 全称失序保护：先例披露日晚于查阅请求日时，三年窗口保留未定。 -/
theorem withinThreeYears_before_prior_undetermined (r p : Ymd)
    (hr : r.valid = true) (hp : p.valid = true) (hlt : r.lt p = true) :
    withinThreeYears r p = .undetermined := by
  unfold withinThreeYears
  rw [if_neg (by simp [hr, hp])]
  split
  · rfl
  · simp [hlt]

/-- 全称临界点定理：请求日不早于先例日且不晚于三年窗口末日的，属于期内。 -/
theorem withinThreeYears_within_deadline_established (r p deadline : Ymd)
    (hr : r.valid = true) (hp : p.valid = true)
    (hd : p.addYearsClamped? 3 = some deadline)
    (hbefore : r.lt p = false) (hwithin : r.le deadline = true) :
    withinThreeYears r p = .established := by
  unfold withinThreeYears
  rw [if_neg (by simp [hr, hp]), hd]
  simp [hbefore, hwithin]

/-- 全称临界点定理：请求日晚于三年窗口末日的，属于越界。 -/
theorem withinThreeYears_after_deadline_negated (r p deadline : Ymd)
    (hr : r.valid = true) (hp : p.valid = true)
    (hd : p.addYearsClamped? 3 = some deadline)
    (hbefore : r.lt p = false) (hafter : r.le deadline = false) :
    withinThreeYears r p = .negated := by
  unfold withinThreeYears
  rw [if_neg (by simp [hr, hp]), hd]
  simp [hbefore, hafter]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem prior_period_status_iff
    (requestDate priorDisclosureDate : Option Ymd) :
    priorPeriodStatus requestDate priorDisclosureDate = .established ↔
      ∃ r p, requestDate = some r ∧ priorDisclosureDate = some p ∧
        withinThreeYears r p = .established := by
  cases requestDate <;> cases priorDisclosureDate <;> simp [priorPeriodStatus]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem improper_purpose_iff (f : ImproperPurposeFacts) :
    improperPurposeEstablished f = .established ↔
      (f.selfOrForOtherCompeting = .established ∧
        f.charterOrUnanimousException = .negated) ∨
      (f.toTipOffOthers = .established ∧ f.possibleHarmToCompany = .established) ∨
      (f.priorDisclosure = .established ∧
        priorPeriodStatus f.inspectionRequestDate f.priorDisclosureDate = .established) ∨
      f.otherImproperPurpose = .established := by
  simp [improperPurposeEstablished, improperGroundStatus, fact_or_established_iff,
    FactStatus.and_eq_established_iff, fact_not_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。跨闰年三年窗口以公历计算：
先例日 2020-01-01 加三年为 2023-01-01（实际相隔 1096 日），请求日 2023-01-01
仍在期内，2023-01-02 越界；无效日期与缺失日期保留未定。 -/
theorem three_year_boundary :
    withinThreeYears ⟨2023, 1, 1⟩ ⟨2020, 1, 1⟩ = .established ∧
    withinThreeYears ⟨2023, 1, 2⟩ ⟨2020, 1, 1⟩ = .negated ∧
    withinThreeYears ⟨2023, 2, 30⟩ ⟨2020, 1, 1⟩ = .undetermined ∧
    priorPeriodStatus (some ⟨2023, 1, 1⟩) (some ⟨2020, 1, 1⟩) = .established ∧
    priorPeriodStatus none (some ⟨2020, 1, 1⟩) = .undetermined := by decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem improper_purpose_examples :
    let base : ImproperPurposeFacts :=
      ⟨.established, .negated, .negated, .negated, .negated, none, none, .negated⟩
    improperPurposeEstablished base = .established ∧
    improperPurposeEstablished { base with charterOrUnanimousException := .established } = .negated ∧
    improperPurposeEstablished
      (⟨.negated, .negated, .established, .established, .negated, none, none, .negated⟩ :
        ImproperPurposeFacts) = .established ∧
    improperPurposeEstablished
      (⟨.negated, .negated, .established, .undetermined, .negated, none, none, .negated⟩ :
        ImproperPurposeFacts) = .undetermined := by decide

@[legal_model] structure DeprivationDefense where
  substantivelyDeprives : FactStatus
  companyReliesOnDeprivation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def deprivationDefenseRejected (f : DeprivationDefense) : FactStatus :=
  f.substantivelyDeprives.and f.companyReliesOnDeprivation

@[legal_model] def deprivationDefenseBinding : LegalModel (DeprivationDefense → FactStatus) :=
  ⟨{ source := art9, methods := [.literal]
     conclusion := "章程、股东协议等实质性剥夺知情权，公司以此为由拒绝查阅或复制的，法院不予支持。"
     scopeNote := "仅核验以实质性剥夺为由拒绝的情形，不判断其他拒绝理由。"
     externalFacts := ["是否实质性剥夺知情权、公司是否以该剥夺为拒绝理由。"] },
    deprivationDefenseRejected⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem deprivation_defense_iff (f : DeprivationDefense) :
    deprivationDefenseRejected f = .established ↔
      f.substantivelyDeprives = .established ∧
      f.companyReliesOnDeprivation = .established := by
  simp [deprivationDefenseRejected, FactStatus.and_eq_established_iff]

@[legal_model] structure InspectionAssistance where
  judgmentSupport : FactStatus
  specifiesTimePlaceList : FactStatus
  shareholderPresent : FactStatus
  assistantQualified : FactStatus
  assistantConfidentialityDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure InspectionExecution where
  judgmentSpecificationCompliant : FactStatus
  assistantPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def inspectionExecution (f : InspectionAssistance) : InspectionExecution :=
  { judgmentSpecificationCompliant := f.judgmentSupport.not.or f.specifiesTimePlaceList
    assistantPermitted := FactStatus.all
      [f.judgmentSupport, f.shareholderPresent, f.assistantQualified,
        f.assistantConfidentialityDuty] }

@[legal_model] def inspectionExecutionBinding : LegalModel (InspectionAssistance → InspectionExecution) :=
  ⟨{ source := art10, methods := [.literal]
     conclusion := "法院支持查阅复制请求的，判决应明确时间、地点和材料名录；依生效判决查阅时在股东在场下可由负有保密义务的会计师、律师等辅助。"
     scopeNote := "仅核验判决内容要求与辅助人员要件，不判断判决是否生效或辅助行为实际发生。"
     externalFacts := ["法院是否支持请求、判决是否明确三项内容、股东是否在场、辅助人员资格及保密义务。"] },
    inspectionExecution⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_execution_iff (f : InspectionAssistance) :
    (inspectionExecution f).judgmentSpecificationCompliant = .established ↔
      f.judgmentSupport = .negated ∨ f.specifiesTimePlaceList = .established := by
  simp [inspectionExecution, fact_or_established_iff, fact_not_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_assistant_iff (f : InspectionAssistance) :
    (inspectionExecution f).assistantPermitted = .established ↔
      f.judgmentSupport = .established ∧ f.shareholderPresent = .established ∧
      f.assistantQualified = .established ∧ f.assistantConfidentialityDuty = .established := by
  simp [inspectionExecution, FactStatus.all_eq_established_iff]

@[legal_model] structure TradeSecretDisclosure where
  disclosedTradeSecret : FactStatus
  causedCompanyLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def tradeSecretLiability (f : TradeSecretDisclosure) : FactStatus :=
  f.disclosedTradeSecret.and f.causedCompanyLoss

@[legal_model] def tradeSecretLiabilityBinding :
    LegalModel (TradeSecretDisclosure → FactStatus) :=
  ⟨{ source := art11, methods := [.literal]
     conclusion := "股东或依第10条辅助查阅的会计师、律师等泄露商业秘密致公司合法利益受损的，应承担赔偿责任。"
     scopeNote := "两类主体共用泄露与损害的构成核验，不判断赔偿数额或第三人责任。"
     externalFacts := ["是否泄露商业秘密、是否导致公司合法利益受损；主体为股东或辅助人员。"] },
    tradeSecretLiability⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem trade_secret_liability_iff (f : TradeSecretDisclosure) :
    tradeSecretLiability f = .established ↔
      f.disclosedTradeSecret = .established ∧ f.causedCompanyLoss = .established := by
  simp [tradeSecretLiability, FactStatus.and_eq_established_iff]

@[legal_model] structure DocumentDutyBreach where
  directorSeniorManagerBreach : FactStatus
  failedToPrepareOrKeep : FactStatus
  shareholderLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def documentDutyLiability (f : DocumentDutyBreach) : FactStatus :=
  FactStatus.all [f.directorSeniorManagerBreach, f.failedToPrepareOrKeep, f.shareholderLoss]

@[legal_model] def documentDutyLiabilityBinding :
    LegalModel (DocumentDutyBreach → FactStatus) :=
  ⟨{ source := art12, methods := [.literal]
     conclusion := "董事、高级管理人员等未依法履职导致公司未依法制作或保存公司法第三十三条、第九十七条材料并致股东损失的，承担民事赔偿责任。"
     scopeNote := "仅核验民事赔偿责任构成，不判断内部追偿或行政处罚；旧条号衔接待法学复核。"
     externalFacts := ["董事或高级管理人员是否未依法履职、公司是否未制作或保存材料、股东是否受损及因果关系。"] },
    documentDutyLiability⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem document_duty_liability_iff (f : DocumentDutyBreach) :
    documentDutyLiability f = .established ↔
      f.directorSeniorManagerBreach = .established ∧
      f.failedToPrepareOrKeep = .established ∧
      f.shareholderLoss = .established := by
  simp [documentDutyLiability, FactStatus.all_eq_established_iff]

/-! ## 第13—15条：利润分配诉讼 -/

@[legal_model] structure DistributionPartyFacts where
  companyAsDefendant : FactStatus
  sameDistributionPlan : FactStatus
  otherShareholderApplies : FactStatus
  beforeDebateEnd : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure DistributionPartyRoles where
  defendantRole : FactStatus
  coPlaintiffRole : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def distributionPartyRoles (f : DistributionPartyFacts) : DistributionPartyRoles :=
  { defendantRole := f.companyAsDefendant
    coPlaintiffRole := FactStatus.all
      [f.sameDistributionPlan, f.otherShareholderApplies, f.beforeDebateEnd] }

@[legal_model] def distributionPartyBinding : LegalModel (DistributionPartyFacts → DistributionPartyRoles) :=
  ⟨{ source := art13, methods := [.literal]
     conclusion := "利润分配案件应列公司为被告；辩论终结前其他股东基于同一分配方案请求分配并申请参加的，应列为共同原告。"
     scopeNote := "仅核验当事人角色，不判断利润分配请求是否成立。"
     externalFacts := ["公司被告地位、同一分配方案、其他股东申请参加及辩论终结前时点。"] },
    distributionPartyRoles⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distribution_party_iff (f : DistributionPartyFacts) :
    (distributionPartyRoles f).coPlaintiffRole = .established ↔
      f.sameDistributionPlan = .established ∧ f.otherShareholderApplies = .established ∧
      f.beforeDebateEnd = .established := by
  simp [distributionPartyRoles, FactStatus.all_eq_established_iff]

@[legal_model] structure DistributionResolution where
  validResolution : FactStatus
  concretePlanStated : FactStatus
  companyRefuses : FactStatus
  inabilityDefenseEstablished : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def distributionSupported (f : DistributionResolution) : FactStatus :=
  FactStatus.all [f.validResolution, f.concretePlanStated, f.companyRefuses,
    f.inabilityDefenseEstablished.not]

@[legal_model] def distributionSupportedBinding :
    LegalModel (DistributionResolution → FactStatus) :=
  ⟨{ source := art14, methods := [.literal]
     conclusion := "存在载明具体分配方案的有效决议、公司拒绝分配且无法执行决议的抗辩不成立时，法院应判决按方案分配。"
     scopeNote := "仅核验请求支持条件，不判断抗辩理由的实体成立或执行方式。"
     externalFacts := ["有效决议、具体分配方案、公司拒绝分配及无法执行抗辩是否成立。"] },
    distributionSupported⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distribution_supported_iff (f : DistributionResolution) :
    distributionSupported f = .established ↔
      f.validResolution = .established ∧ f.concretePlanStated = .established ∧
      f.companyRefuses = .established ∧ f.inabilityDefenseEstablished = .negated := by
  simp [distributionSupported, FactStatus.all_eq_established_iff,
    fact_not_established_iff]

@[legal_model] structure DistributionWithoutPlan where
  concretePlanResolution : FactStatus
  abuseShareholderRights : FactStatus
  causedNonDistribution : FactStatus
  otherShareholderLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def abuseDistributionException (f : DistributionWithoutPlan) : FactStatus :=
  FactStatus.all [f.abuseShareholderRights, f.causedNonDistribution, f.otherShareholderLoss]

@[legal_model] def abuseDistributionExceptionBinding :
    LegalModel (DistributionWithoutPlan → FactStatus) :=
  ⟨{ source := art15, methods := [.literal]
     conclusion := "违反法律规定滥用股东权利导致公司不分配利润并给其他股东造成损失的，构成无具体方案请求的例外。"
     scopeNote := "仅核验例外要件，不判断滥用权利或因果关系。"
     externalFacts := ["是否违反法律规定滥用股东权利、是否导致不分配利润、其他股东是否受损。"] },
    abuseDistributionException⟩

@[legal_model] def distributionDismissalRequired (f : DistributionWithoutPlan) : FactStatus :=
  f.concretePlanResolution.not.and (abuseDistributionException f).not

@[legal_model] def distributionDismissalBinding :
    LegalModel (DistributionWithoutPlan → FactStatus) :=
  ⟨{ source := art15, methods := [.literal, .systematic]
     conclusion := "未提交载明具体分配方案决议的，原则驳回诉讼请求，但滥用股东权利例外成立时不驳回。"
     scopeNote := "仅核验驳回条件及例外，不判断其他可支持分配的情形。"
     supporting := [⟨art14, .relatedProvision, "有具体分配方案决议时按第14条处理。"⟩]
     externalFacts := ["是否存在具体分配方案决议、滥用权利例外是否成立。"] },
    distributionDismissalRequired⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem abuse_distribution_exception_iff (f : DistributionWithoutPlan) :
    abuseDistributionException f = .established ↔
      f.abuseShareholderRights = .established ∧ f.causedNonDistribution = .established ∧
      f.otherShareholderLoss = .established := by
  simp [abuseDistributionException, FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distribution_dismissal_iff (f : DistributionWithoutPlan) :
    distributionDismissalRequired f = .established ↔
      f.concretePlanResolution = .negated ∧
      abuseDistributionException f = .negated := by
  simp [distributionDismissalRequired, FactStatus.and_eq_established_iff,
    fact_not_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem distribution_exception_blocks_dismissal (f : DistributionWithoutPlan)
    (h : abuseDistributionException f = .established) :
    distributionDismissalRequired f ≠ .established := by
  intro hd
  cases hc : f.concretePlanResolution <;>
    simp [distributionDismissalRequired, h, hc, FactStatus.not, FactStatus.and] at hd

/-! ## 第16—22条：优先购买权 -/

@[legal_model] structure InheritancePreemptionFacts where
  naturalPersonInheritanceChange : FactStatus
  charterOrUnanimousAgreement : FactStatus
  otherShareholderClaimsPreemption : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def inheritancePreemptionRejected (f : InheritancePreemptionFacts) : FactStatus :=
  FactStatus.all [f.naturalPersonInheritanceChange, f.otherShareholderClaimsPreemption,
    f.charterOrUnanimousAgreement.not]

@[legal_model] def inheritancePreemptionBinding :
    LegalModel (InheritancePreemptionFacts → FactStatus) :=
  ⟨{ source := art16, methods := [.literal]
     conclusion := "有限责任公司自然人股东因继承变化时，其他股东依公司法第七十一条第三款主张优先购买权不予支持，章程或全体股东另有约定除外。"
     scopeNote := "仅核验继承情形的优先购买权排除及约定例外，不判断继承份额或股东资格取得；旧条号衔接待法学复核。"
     externalFacts := ["是否自然人股东因继承发生变化、是否存在章程或全体股东约定、其他股东是否主张优先购买。"] },
    inheritancePreemptionRejected⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem inheritance_preemption_iff (f : InheritancePreemptionFacts) :
    inheritancePreemptionRejected f = .established ↔
      f.naturalPersonInheritanceChange = .established ∧
      f.otherShareholderClaimsPreemption = .established ∧
      f.charterOrUnanimousAgreement = .negated := by
  simp [inheritancePreemptionRejected, FactStatus.all_eq_established_iff,
    fact_not_established_iff]

@[legal_model] def halfOrMore (disagree total : Nat) : Bool :=
  decide (0 < total ∧ disagree ≤ total ∧ total ≤ 2 * disagree)

@[legal_model] def halfOrMoreBinding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art17, methods := [.literal]
     conclusion := "“其他股东半数以上不同意”按精确整数交叉乘法建模：0 < 总人数、不同意人数不超过总人数且总人数 ≤ 2×不同意人数。"
     scopeNote := "只核验人数门槛，不判断不同意是否有效作出或是否购买；零人数或不同意人数超过总人数均不算达标。"
     assumptions := ["半数以上包含恰好半数，按总人数 ≤ 2×不同意人数；不同意人数不得多于其他股东总人数。" ]
     externalFacts := ["其他股东总人数与不同意转让的人数。"] }, halfOrMore⟩

@[legal_model] structure OutsiderTransferFacts where
  outsiderTransfer : FactStatus
  writtenOrConfirmableNotice : FactStatus
  disagreeCount : Nat
  otherShareholderCount : Nat
  disagreeingShareholdersPurchase : FactStatus
  consentObtained : FactStatus
  equalTermsNotificationDemanded : FactStatus
  equalConditionsClaim : FactStatus
  transferorAbandons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure OutsiderTransferOutcomes where
  noticeRequired : FactStatus
  equalityNoticeClaimSupported : FactStatus
  deemedConsent : FactStatus
  preemptionSupported : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def outsiderTransferOutcomes (f : OutsiderTransferFacts) : OutsiderTransferOutcomes :=
  { noticeRequired := f.outsiderTransfer
    equalityNoticeClaimSupported := FactStatus.all
      [f.outsiderTransfer, f.consentObtained, f.equalTermsNotificationDemanded]
    deemedConsent :=
      match f.outsiderTransfer with
      | .negated => .negated
      | .undetermined => .undetermined
      | .established =>
          if f.writtenOrConfirmableNotice = .negated then .negated
          else if f.writtenOrConfirmableNotice = .undetermined then .undetermined
          else if f.otherShareholderCount = 0 ∨ f.disagreeCount > f.otherShareholderCount then
            .undetermined
          else if halfOrMore f.disagreeCount f.otherShareholderCount then
            f.disagreeingShareholdersPurchase.not
          else .negated
    preemptionSupported := FactStatus.all
      [f.outsiderTransfer, f.consentObtained, f.equalConditionsClaim, f.transferorAbandons.not] }

@[legal_model] def outsiderTransferBinding :
    LegalModel (OutsiderTransferFacts → OutsiderTransferOutcomes) :=
  ⟨{ source := art17, methods := [.literal]
     conclusion := "对外转让应书面或合理可确认方式通知征求同意；半数以上不同意且不购买视为同意；同意后其他股东可要求通知同等条件并在同等条件下主张优先购买，但转让股东依第20条放弃的除外。"
     scopeNote := "仅核验通知、视为同意、通知同等条件请求及优先购买支持要件，不判断通知实际收悉或同等条件实体内容。"
     assumptions := ["“半数以上”包含恰好半数，按整数交叉乘法核验。" ]
     externalFacts := ["转让对象、通知方式与收悉、其他股东人数及不同意人数、是否购买、是否同意、是否请求通知同等条件、是否主张优先购买及是否放弃转让。"] },
    outsiderTransferOutcomes⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem half_or_more_boundaries :
    halfOrMore 1 2 = true ∧ halfOrMore 0 2 = false ∧
    halfOrMore 2 3 = true ∧ halfOrMore 1 3 = false ∧
    halfOrMore 0 0 = false ∧ halfOrMore 5 2 = false := by decide

/-- 全称门槛定理：仅当其他股东人数为正、不同意人数不超过总人数且总人数不超过
不同意人数的两倍时，才达到“半数以上不同意”；越界票数一律不达标。 -/
theorem halfOrMore_iff (disagree total : Nat) :
    halfOrMore disagree total = true ↔
      0 < total ∧ disagree ≤ total ∧ total ≤ 2 * disagree := by
  simp only [halfOrMore, decide_eq_true_eq]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem outsider_transfer_outcomes_iff (f : OutsiderTransferFacts) :
    ((outsiderTransferOutcomes f).noticeRequired = .established ↔
      f.outsiderTransfer = .established) ∧
    ((outsiderTransferOutcomes f).equalityNoticeClaimSupported = .established ↔
      f.outsiderTransfer = .established ∧ f.consentObtained = .established ∧
        f.equalTermsNotificationDemanded = .established) ∧
    ((outsiderTransferOutcomes f).deemedConsent = .established ↔
      f.outsiderTransfer = .established ∧
        f.writtenOrConfirmableNotice = .established ∧
        ¬ (f.otherShareholderCount = 0 ∨ f.disagreeCount > f.otherShareholderCount) ∧
        halfOrMore f.disagreeCount f.otherShareholderCount = true ∧
        f.disagreeingShareholdersPurchase = .negated) ∧
    ((outsiderTransferOutcomes f).preemptionSupported = .established ↔
      f.outsiderTransfer = .established ∧ f.consentObtained = .established ∧
        f.equalConditionsClaim = .established ∧ f.transferorAbandons = .negated) := by
  have hEq : (outsiderTransferOutcomes f).equalityNoticeClaimSupported = .established ↔
      f.outsiderTransfer = .established ∧ f.consentObtained = .established ∧
        f.equalTermsNotificationDemanded = .established := by
    simp [outsiderTransferOutcomes, FactStatus.all_eq_established_iff]
  have hPre : (outsiderTransferOutcomes f).preemptionSupported = .established ↔
      f.outsiderTransfer = .established ∧ f.consentObtained = .established ∧
        f.equalConditionsClaim = .established ∧ f.transferorAbandons = .negated := by
    simp [outsiderTransferOutcomes, FactStatus.all_eq_established_iff,
      fact_not_established_iff]
  have hDeem : (outsiderTransferOutcomes f).deemedConsent = .established ↔
      f.outsiderTransfer = .established ∧
        f.writtenOrConfirmableNotice = .established ∧
        ¬ (f.otherShareholderCount = 0 ∨ f.disagreeCount > f.otherShareholderCount) ∧
        halfOrMore f.disagreeCount f.otherShareholderCount = true ∧
        f.disagreeingShareholdersPurchase = .negated := by
    unfold outsiderTransferOutcomes
    cases ho : f.outsiderTransfer <;>
      cases hn : f.writtenOrConfirmableNotice <;>
      by_cases hcnt : f.otherShareholderCount = 0 ∨ f.disagreeCount > f.otherShareholderCount <;>
      cases hh : halfOrMore f.disagreeCount f.otherShareholderCount <;>
      cases hp : f.disagreeingShareholdersPurchase <;>
      simp [ho, hn, hcnt, hh, hp, FactStatus.not]
  have hReq : (outsiderTransferOutcomes f).noticeRequired = .established ↔
      f.outsiderTransfer = .established := Iff.rfl
  exact ⟨hReq, hEq, hDeem, hPre⟩

@[legal_model] structure EqualConditionsFactors where
  quantity : FactStatus
  price : FactStatus
  paymentMethod : FactStatus
  period : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def equalConditionsConsidered (f : EqualConditionsFactors) : FactStatus :=
  FactStatus.all [f.quantity, f.price, f.paymentMethod, f.period]

@[legal_model] def equalConditionsBinding : LegalModel (EqualConditionsFactors → FactStatus) :=
  ⟨{ source := art18, methods := [.literal]
     conclusion := "判断公司法第七十一条第三款及本规定所称同等条件时，应考虑数量、价格、支付方式及期限等因素。"
     scopeNote := "仅核验四类明列因素是否纳入考虑，不判断综合权衡后的实体同等性；旧条号衔接待法学复核。"
     externalFacts := ["数量、价格、支付方式、期限等因素是否已考虑及其具体内容。"] },
    equalConditionsConsidered⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem equal_conditions_iff (f : EqualConditionsFactors) :
    equalConditionsConsidered f = .established ↔
      f.quantity = .established ∧ f.price = .established ∧
      f.paymentMethod = .established ∧ f.period = .established := by
  simp [equalConditionsConsidered, FactStatus.all_eq_established_iff]

@[legal_model] structure ExercisePeriodFacts where
  charterClear : Bool
  charterDays : Nat
  noticeClear : Bool
  noticeDays : Nat
  deriving DecidableEq, Repr

@[legal_model] def exerciseWindowDays (f : ExercisePeriodFacts) : Nat :=
  if f.charterClear then f.charterDays
  else if f.noticeClear then max 30 f.noticeDays
  else 30

@[legal_model] def exerciseWindowBinding : LegalModel (ExercisePeriodFacts → Nat) :=
  ⟨{ source := art19, methods := [.literal]
     conclusion := "收到通知后在章程规定期间内提出；章程未规定或不明确的以通知期间为准；通知期间短于30日或未明确的为30日。"
     scopeNote := "仅计算提出购买请求的期间天数上限，不判断收到通知的实际日期、期间起算或节假日顺延；章程期间即使短于30日仍优先。"
     externalFacts := ["章程是否明确规定期间及天数、通知是否明确期间及天数、收到通知日期。"] },
    exerciseWindowDays⟩

@[legal_model] def exerciseTimely (f : ExercisePeriodFacts) (requestDay : Nat) : Bool :=
  decide (requestDay ≤ exerciseWindowDays f)

@[legal_model] def exerciseTimelyBinding :
    LegalModel (ExercisePeriodFacts → Nat → Bool) :=
  ⟨{ source := art19, methods := [.literal]
     conclusion := "以收到通知后的第 requestDay 日比较，未超过法定/约定期间上限为期内。"
     scopeNote := "日数按收到通知后的整日数输入，0 表示收到当日；不处理具体日历算法。"
     assumptions := ["期间末日计入，requestDay ≤ 期间上限视为期内。" ]
     externalFacts := ["收到通知后的实际日数。"] }, exerciseTimely⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem exercise_window_spec (f : ExercisePeriodFacts) :
    exerciseWindowDays f =
      if f.charterClear then f.charterDays
      else if f.noticeClear then max 30 f.noticeDays
      else 30 := rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem exercise_timely_iff (f : ExercisePeriodFacts) (d : Nat) :
    exerciseTimely f d = true ↔ d ≤ exerciseWindowDays f := by
  simp [exerciseTimely]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem exercise_period_boundaries :
    exerciseWindowDays ⟨false, 0, true, 29⟩ = 30 ∧
    exerciseWindowDays ⟨false, 0, true, 45⟩ = 45 ∧
    exerciseWindowDays ⟨false, 0, false, 0⟩ = 30 ∧
    exerciseWindowDays ⟨true, 10, true, 45⟩ = 10 ∧
    exerciseTimely ⟨false, 0, true, 29⟩ 30 = true ∧
    exerciseTimely ⟨false, 0, true, 29⟩ 31 = false ∧
    exerciseTimely ⟨true, 10, true, 45⟩ 10 = true ∧
    exerciseTimely ⟨true, 10, true, 45⟩ 11 = false := by decide

@[legal_model] structure WithdrawalFacts where
  claimedPreemption : FactStatus
  transferorWithdraws : FactStatus
  charterOrUnanimousAgreement : FactStatus
  damagesReasonablyClaimed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure WithdrawalOutcomes where
  preemptionRejected : FactStatus
  damagesSupported : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def withdrawalOutcomes (f : WithdrawalFacts) : WithdrawalOutcomes :=
  { preemptionRejected := FactStatus.all
      [f.claimedPreemption, f.transferorWithdraws, f.charterOrUnanimousAgreement.not]
    damagesSupported := FactStatus.all
      [f.claimedPreemption, f.transferorWithdraws, f.damagesReasonablyClaimed] }

@[legal_model] def withdrawalBinding : LegalModel (WithdrawalFacts → WithdrawalOutcomes) :=
  ⟨{ source := art20, methods := [.literal]
     conclusion := "其他股东主张优先购买后转让股东不同意转让的，优先购买主张不予支持，章程或全体股东另有约定除外；其他股东合理损失赔偿请求应予支持。"
     scopeNote := "仅核验转让股东放弃后的优先购买拒绝及合理赔偿请求，不判断损失数额。"
     externalFacts := ["是否已主张优先购买、转让股东是否撤回转让、章程或全体股东约定、损失赔偿是否合理。"] },
    withdrawalOutcomes⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem withdrawal_outcomes_iff (f : WithdrawalFacts) :
    ((withdrawalOutcomes f).preemptionRejected = .established ↔
      f.claimedPreemption = .established ∧ f.transferorWithdraws = .established ∧
      f.charterOrUnanimousAgreement = .negated) ∧
    ((withdrawalOutcomes f).damagesSupported = .established ↔
      f.claimedPreemption = .established ∧ f.transferorWithdraws = .established ∧
      f.damagesReasonablyClaimed = .established) := by
  constructor <;> simp [withdrawalOutcomes, FactStatus.all_eq_established_iff,
    fact_not_established_iff]

@[legal_model] def within30Days (days : Option Nat) : FactStatus :=
  match days with
  | none => .undetermined
  | some d => .ofBool (decide (d ≤ 30))

@[legal_model] def within30DaysBinding : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art21, methods := [.literal]
     conclusion := "知道或应当知道同等条件之日起三十日内主张的期限按 0..30 日整日区间建模；超30日阻断，日期缺失保留未定。"
     scopeNote := "仅核验30日整数边界，不处理真正知道日认定、起算或中止。"
     assumptions := ["期间末日计入，0..30 日为期内。" ]
     externalFacts := ["知道或应当知道同等条件之日距主张日的实际日数。"] }, within30Days⟩

/-- 全称定理：三十日窗口仅覆盖 0..30 日整日区间；缺失日数保留未定，越界为逾期。 -/
theorem within30Days_iff (days : Option Nat) :
    within30Days days = .established ↔ ∃ d, days = some d ∧ d ≤ 30 := by
  cases days with
  | none => simp [within30Days]
  | some d => simp [within30Days, ofBool_established_iff, decide_eq_true_eq]

/-- 全称定理：超过三十日的输入一律判为逾期。 -/
theorem within30Days_out_of_range (d : Nat) (h : 30 < d) :
    within30Days (some d) = .negated := by
  have hfalse : decide (d ≤ 30) = false := by
    rw [decide_eq_false_iff_not]
    omega
  simp [within30Days, hfalse, FactStatus.ofBool]

/-- 第21条“自股权变更登记之日起超过一年”是登记后的最长除斥上限，不是主张优先
购买权的前置条件：尚未办理变更登记的，一年期间尚未起算，不因此阻断主张；登记前
已主张的，按未超过一年处理。以登记日加一年（公历 `addYearsClamped? 1`）为截止日，
主张日不晚于该截止日为未超过，晚于截止日为已超过；无效日期或登记日期不明
fail-closed 为未定。 -/
@[legal_model] def withinOneYear
    (claimDate registrationChangeDate : Option Ymd)
    (registrationStatus : FactStatus) : FactStatus :=
  match registrationStatus with
  | .negated =>
      if registrationChangeDate = none then .established else .undetermined
  | .undetermined => .undetermined
  | .established =>
      match claimDate, registrationChangeDate with
      | some c, some r =>
          if !c.valid || !r.valid then .undetermined
          else
            match r.addYearsClamped? 1 with
            | none => .undetermined
            | some deadline =>
                if c.le deadline then .established
                else .negated
      | _, _ => .undetermined

@[legal_model] def withinOneYearBinding :
    LegalModel (Option Ymd → Option Ymd → FactStatus → FactStatus) :=
  ⟨{ source := art21, methods := [.literal]
     conclusion := "自股权变更登记之日起一年期限以公历年计算：登记日加一年为截止日（遇无可对应日按月末日），主张日不晚于截止日为未超过一年，晚于截止日为已超过；尚未办理变更登记的，一年期间尚未起算，不阻断主张；登记前已主张的按未超过一年处理。"
     scopeNote := "以 `CnLaw.TimePeriod.Ymd` 与 `addYearsClamped? 1` 精确计算一年；无效日期或登记日期不明 fail-closed 保留未定；登记状态明确为尚未登记且无登记日期时视为未超过一年。"
     assumptions := ["一年按公历年计算，截止日计入；2月29日加年遇平年按2月28日处理。登记状态与登记日期须一致，状态为尚未登记但给出日期时保留未定。"]
     externalFacts := ["股权变更登记是否已经发生、登记日、主张日及日期是否有效。"] }, withinOneYear⟩

@[legal_model] structure InfringingTransferFacts where
  infringement : FactStatus
  equalConditionsClaim : FactStatus
  daysSinceKnowEqualTerms : Option Nat
  /-- 股权变更登记是否已经发生：成立为已登记，否定为尚未登记，未定为登记状态不明。 -/
  registrationStatus : FactStatus
  registrationChangeDate : Option Ymd
  claimDate : Option Ymd
  onlyConfirmationClaim : FactStatus
  simultaneousPurchaseClaim : FactStatus
  nonSelfReasonUnableToExercise : FactStatus
  damagesClaim : FactStatus
  preemptionExercised : FactStatus
  transfereePurposeFrustrated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def periodEligible (f : InfringingTransferFacts) : FactStatus :=
  (within30Days f.daysSinceKnowEqualTerms).and
    (withinOneYear f.claimDate f.registrationChangeDate f.registrationStatus)

@[legal_model] def nonSelfDamagesException (f : InfringingTransferFacts) : FactStatus :=
  f.nonSelfReasonUnableToExercise.and f.damagesClaim

@[legal_model] structure InfringingTransferOutcomes where
  equalConditionsPurchaseSupported : FactStatus
  statusOnlyClaimRejected : FactStatus
  transfereeCivilLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def infringingTransferOutcomes (f : InfringingTransferFacts) :
    InfringingTransferOutcomes :=
  { equalConditionsPurchaseSupported := FactStatus.all
      [f.infringement, f.equalConditionsClaim, periodEligible f]
    statusOnlyClaimRejected := FactStatus.all
      [f.infringement, f.onlyConfirmationClaim, f.simultaneousPurchaseClaim.not,
        (nonSelfDamagesException f).not]
    transfereeCivilLiability := FactStatus.all
      [f.preemptionExercised, f.transfereePurposeFrustrated] }

@[legal_model] def infringingTransferBinding :
    LegalModel (InfringingTransferFacts → InfringingTransferOutcomes) :=
  ⟨{ source := art21, methods := [.literal, .systematic]
     conclusion := "未征求同意或欺诈恶意串通损害优先购买权的，其他股东在30日及一年期限内按同等条件购买请求应支持；仅确认合同或股权变动效力而未同时主张购买的驳回，非因自身原因无法行使并请求赔偿的除外；受让人因优先购买无法实现合同目的可请求转让股东承担民事责任。"
     scopeNote := "仅核验三项规则要件与30日整日及一年公历边界，不判断欺诈恶意串通、同等条件实体内容或受让人损失范围。"
     assumptions := ["三十日按整日区间末日计入；一年按公历年以登记日加一年（addYearsClamped? 1）计算，末日计入。" ]
     externalFacts := ["是否未征求意见或欺诈恶意串通、是否主张同等条件购买、知悉日、股权变更登记是否发生及登记日、主张日、是否仅请求确认、是否非因自身原因无法行使及请求赔偿、是否行使优先购买权及受让人合同目的受挫。"] },
    infringingTransferOutcomes⟩

/-- 全称失序保护：尚未办理变更登记且无登记日期的，一年除斥期间尚未起算，
主张视为未超过一年。 -/
theorem withinOneYear_not_registered (c : Option Ymd) :
    withinOneYear c none .negated = .established := by
  simp [withinOneYear]

/-- 全称失序保护：登记状态不明时保留未定。 -/
theorem withinOneYear_status_unknown (c r : Option Ymd) :
    withinOneYear c r .undetermined = .undetermined := by
  simp [withinOneYear]

/-- 全称失序保护：声称已登记但登记日期缺失的，保留未定而非阻断主张。 -/
theorem withinOneYear_missing_registration (c : Option Ymd) :
    withinOneYear c none .established = .undetermined := by
  cases c <;> simp [withinOneYear]

/-- 全称失序保护：任一日期无效时一年窗口保留未定。 -/
theorem withinOneYear_invalid_fail_closed (c r : Ymd)
    (h : c.valid = false ∨ r.valid = false) :
    withinOneYear (some c) (some r) .established = .undetermined := by
  rcases h with h | h <;> simp [withinOneYear, h]

/-- 全称临界点定理：主张日不晚于登记日加一年的截止日，属于未超过一年。 -/
theorem withinOneYear_within_deadline_established (c r deadline : Ymd)
    (hc : c.valid = true) (hr : r.valid = true)
    (hd : r.addYearsClamped? 1 = some deadline)
    (hwithin : c.le deadline = true) :
    withinOneYear (some c) (some r) .established = .established := by
  simp [withinOneYear, hc, hr, hd, hwithin]

/-- 全称临界点定理：主张日晚于登记日加一年的截止日，属于超过一年。 -/
theorem withinOneYear_after_deadline_negated (c r deadline : Ymd)
    (hc : c.valid = true) (hr : r.valid = true)
    (hd : r.addYearsClamped? 1 = some deadline)
    (hafter : c.le deadline = false) :
    withinOneYear (some c) (some r) .established = .negated := by
  simp [withinOneYear, hc, hr, hd, hafter]

/-- 防误报；不作为缺陷入库；待法学复核。三十日保持精确 30 日区间；
一年按公历年：2020-01-01 登记（闰年）加一年为 2021-01-01（实际 366 日），
2021-01-01 主张未超过一年、2021-01-02 已超过；2月29日登记遇平年按2月28日；
无效日期及缺失日期留待未定。 -/
theorem period_boundaries :
    within30Days (some 30) = .established ∧
    within30Days (some 31) = .negated ∧
    within30Days none = .undetermined ∧
    withinOneYear (some ⟨2021, 1, 1⟩) (some ⟨2020, 1, 1⟩) .established = .established ∧
    withinOneYear (some ⟨2021, 1, 2⟩) (some ⟨2020, 1, 1⟩) .established = .negated ∧
    withinOneYear (some ⟨2021, 2, 28⟩) (some ⟨2020, 2, 29⟩) .established = .established ∧
    withinOneYear (some ⟨2021, 3, 1⟩) (some ⟨2020, 2, 29⟩) .established = .negated ∧
    withinOneYear (some ⟨2021, 2, 30⟩) (some ⟨2020, 1, 1⟩) .established = .undetermined ∧
    withinOneYear none (some ⟨2020, 1, 1⟩) .established = .undetermined ∧
    withinOneYear (some ⟨2024, 5, 1⟩) (some ⟨2024, 6, 1⟩) .established = .established ∧
    withinOneYear (some ⟨2024, 5, 1⟩) none .negated = .established ∧
    withinOneYear (some ⟨2024, 5, 1⟩) (some ⟨2024, 5, 1⟩) .negated = .undetermined ∧
    withinOneYear (some ⟨2024, 5, 1⟩) none .undetermined = .undetermined := by decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem infringing_transfer_outcomes_iff (f : InfringingTransferFacts) :
    ((infringingTransferOutcomes f).equalConditionsPurchaseSupported = .established ↔
      f.infringement = .established ∧ f.equalConditionsClaim = .established ∧
      periodEligible f = .established) ∧
    ((infringingTransferOutcomes f).statusOnlyClaimRejected = .established ↔
      f.infringement = .established ∧
      f.onlyConfirmationClaim = .established ∧
      f.simultaneousPurchaseClaim = .negated ∧
      nonSelfDamagesException f = .negated) ∧
    ((infringingTransferOutcomes f).transfereeCivilLiability = .established ↔
      f.preemptionExercised = .established ∧
      f.transfereePurposeFrustrated = .established) := by
  constructor
  · simp [infringingTransferOutcomes, FactStatus.all_eq_established_iff]
  constructor
  · simp [infringingTransferOutcomes, nonSelfDamagesException,
      FactStatus.all_eq_established_iff, fact_not_established_iff]
  · simp [infringingTransferOutcomes, FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。直接将第 21 条第 1 款同等条件购买支持结论的
三态连接到 `within30Days` 与 `withinOneYear` 两条独立期限判定（不遮蔽一年上限）。 -/
theorem infringing_transfer_purchase_three_valued (f : InfringingTransferFacts) :
    ((infringingTransferOutcomes f).equalConditionsPurchaseSupported = .established ↔
      f.infringement = .established ∧ f.equalConditionsClaim = .established ∧
      within30Days f.daysSinceKnowEqualTerms = .established ∧
      withinOneYear f.claimDate f.registrationChangeDate f.registrationStatus = .established) ∧
    ((infringingTransferOutcomes f).equalConditionsPurchaseSupported = .negated ↔
      f.infringement = .negated ∨ f.equalConditionsClaim = .negated ∨
      within30Days f.daysSinceKnowEqualTerms = .negated ∨
      withinOneYear f.claimDate f.registrationChangeDate f.registrationStatus = .negated) ∧
    ((infringingTransferOutcomes f).equalConditionsPurchaseSupported = .undetermined ↔
      f.infringement ≠ .negated ∧ f.equalConditionsClaim ≠ .negated ∧
      within30Days f.daysSinceKnowEqualTerms ≠ .negated ∧
      withinOneYear f.claimDate f.registrationChangeDate f.registrationStatus ≠ .negated ∧
      (f.infringement = .undetermined ∨ f.equalConditionsClaim = .undetermined ∨
        within30Days f.daysSinceKnowEqualTerms = .undetermined ∨
        withinOneYear f.claimDate f.registrationChangeDate f.registrationStatus = .undetermined)) := by
  dsimp only [infringingTransferOutcomes, periodEligible, FactStatus.all]
  cases f.infringement <;> cases f.equalConditionsClaim <;>
    cases within30Days f.daysSinceKnowEqualTerms <;>
    cases withinOneYear f.claimDate f.registrationChangeDate f.registrationStatus <;>
    decide

/-- 防误报；不作为缺陷入库；待法学复核。直接将第 21 条第 2 款驳回结论展开至
非自身原因不能行使与请求赔偿两项例外条件。 -/
theorem infringing_transfer_status_only_expanded_iff (f : InfringingTransferFacts) :
    (infringingTransferOutcomes f).statusOnlyClaimRejected = .established ↔
      f.infringement = .established ∧
      f.onlyConfirmationClaim = .established ∧
      f.simultaneousPurchaseClaim = .negated ∧
      (f.nonSelfReasonUnableToExercise = .negated ∨ f.damagesClaim = .negated) := by
  dsimp only [infringingTransferOutcomes, nonSelfDamagesException, FactStatus.all]
  cases f.infringement <;> cases f.onlyConfirmationClaim <;>
    cases f.simultaneousPurchaseClaim <;> cases f.nonSelfReasonUnableToExercise <;>
    cases f.damagesClaim <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。第 21 条双期限与驳回例外的回归对照：
（1）2022-03-01 登记、2023-02-28 主张（知悉后 8 日）两期限均通过；
（2）推至 2023-03-03 仍在 30 日内但已逾登记满一年上限，返回否定；
（3）已登记但登记日期缺失且知悉后 8 日主张，一年上限待核返回未定；
（4）仅请求确认效力时，非自身原因不能行使并请求赔偿才阻断驳回。 -/
theorem infringing_transfer_art21_review_examples :
    let base : InfringingTransferFacts :=
      { infringement := .established
        equalConditionsClaim := .established
        daysSinceKnowEqualTerms := some 8
        registrationStatus := .established
        registrationChangeDate := some ⟨2022, 3, 1⟩
        claimDate := some ⟨2023, 2, 28⟩
        onlyConfirmationClaim := .established
        simultaneousPurchaseClaim := .negated
        nonSelfReasonUnableToExercise := .negated
        damagesClaim := .established
        preemptionExercised := .negated
        transfereePurposeFrustrated := .negated }
    (infringingTransferOutcomes base).equalConditionsPurchaseSupported = .established ∧
    (infringingTransferOutcomes
      { base with daysSinceKnowEqualTerms := some 11, claimDate := some ⟨2023, 3, 3⟩ }).equalConditionsPurchaseSupported = .negated ∧
    (infringingTransferOutcomes
      { base with registrationChangeDate := none }).equalConditionsPurchaseSupported = .undetermined ∧
    (infringingTransferOutcomes base).statusOnlyClaimRejected = .established ∧
    (infringingTransferOutcomes
      { base with nonSelfReasonUnableToExercise := .established }).statusOnlyClaimRejected = .negated := by
  decide

@[legal_model] structure SpecialTransferBasis where
  statutoryOrInterpretiveBasis : FactStatus
  exchangeRulesAvailable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure SpecialTransferOutcomes where
  auctionOrStatuteBasisRequired : FactStatus
  exchangeRulesMayBeReferenced : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def specialTransferOutcomes (f : SpecialTransferBasis) : SpecialTransferOutcomes :=
  { auctionOrStatuteBasisRequired := f.statutoryOrInterpretiveBasis
    exchangeRulesMayBeReferenced := f.exchangeRulesAvailable }

@[legal_model] def specialTransferBinding :
    LegalModel (SpecialTransferBasis → SpecialTransferOutcomes) :=
  ⟨{ source := art22, methods := [.literal]
     conclusion := "拍卖对外转让股权适用旧公司法第七十一条第二、三款或第七十二条书面通知、通知、同等条件时，依相关法律、司法解释确定；依法设立产权交易场所转让国有股权时，可参照交易规则。"
     scopeNote := "仅核验两项外部依据路径，不判断具体拍卖法、司法解释或产权交易规则内容；旧条号衔接待法学复核。"
     externalFacts := ["是否通过拍卖对外转让、是否在依法设立产权交易场所转让国有股权、相关法律司法解释及交易规则。"] },
    specialTransferOutcomes⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem special_transfer_iff (f : SpecialTransferBasis) :
    ((specialTransferOutcomes f).auctionOrStatuteBasisRequired = .established ↔
      f.statutoryOrInterpretiveBasis = .established) ∧
    ((specialTransferOutcomes f).exchangeRulesMayBeReferenced = .established ↔
      f.exchangeRulesAvailable = .established) := by
  constructor <;> rfl

/-! ## 第23—26条：代表诉讼 -/

@[legal_model] def supervisoryActionRole (companyAsPlaintiff representativeAvailable : FactStatus) :
    FactStatus :=
  FactStatus.all [companyAsPlaintiff, representativeAvailable]

@[legal_model] def supervisoryActionBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art23, methods := [.literal]
     conclusion := "监事会或不设监事会的监事依公司法第一百五十一条第一款对董事、高级管理人员起诉，应列公司为原告，由监事会主席或该监事代表公司诉讼。"
     scopeNote := "仅核验第一段主体与代表安排，不判断起诉条件是否成就；旧条号衔接待法学复核。"
     externalFacts := ["是否监事会或监事起诉、是否列公司为原告、是否由监事会主席或该监事代表。"] },
    supervisoryActionRole⟩

@[legal_model] def boardActionRole (companyAsPlaintiff representativeAvailable : FactStatus) :
    FactStatus :=
  FactStatus.all [companyAsPlaintiff, representativeAvailable]

@[legal_model] def boardActionBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art23, methods := [.literal]
     conclusion := "董事会或不设董事会的执行董事依公司法第一百五十一条第一款对监事起诉或依第三款对他人起诉，应列公司为原告，由董事长或执行董事代表公司诉讼。"
     scopeNote := "仅核验第二段主体与代表安排，不判断起诉条件是否成就；旧条号衔接待法学复核。"
     externalFacts := ["是否董事会或执行董事起诉、是否列为公司原告、是否由董事长或执行董事代表。"] },
    boardActionRole⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem supervisory_action_role_iff (c r : FactStatus) :
    supervisoryActionRole c r = .established ↔ c = .established ∧ r = .established := by
  simp [supervisoryActionRole, FactStatus.all_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem board_action_role_iff (c r : FactStatus) :
    boardActionRole c r = .established ↔ c = .established ∧ r = .established := by
  simp [boardActionRole, FactStatus.all_eq_established_iff]

@[legal_model] structure DerivativeDirectSuitFacts where
  qualifiedShareholder : FactStatus
  companyAsThirdParty : FactStatus
  sameClaim : FactStatus
  otherShareholderQualified : FactStatus
  beforeDebateEnd : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure DerivativePartyRoles where
  companyThirdPartyRole : FactStatus
  coPlaintiffRole : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def derivativePartyRoles (f : DerivativeDirectSuitFacts) : DerivativePartyRoles :=
  { companyThirdPartyRole := FactStatus.all [f.qualifiedShareholder, f.companyAsThirdParty]
    coPlaintiffRole := FactStatus.all
      [f.sameClaim, f.otherShareholderQualified, f.beforeDebateEnd] }

@[legal_model] def derivativePartyBinding :
    LegalModel (DerivativeDirectSuitFacts → DerivativePartyRoles) :=
  ⟨{ source := art24, methods := [.literal]
     conclusion := "符合公司法第一百五十一条第一款条件的股东依第二、三款直接起诉的，应列公司为第三人；辩论终结前其他符合条件股东以相同请求申请参加的，应列为共同原告。"
     scopeNote := "仅核验代表诉讼直接起诉时的公司第三人与其他股东共同原告角色；旧条号衔接待法学复核。"
     externalFacts := ["股东是否符合公司法第一百五十一条第一款条件、公司是否列为第三人、相同请求、其他股东资格及辩论终结前时点。"] },
    derivativePartyRoles⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem derivative_party_iff (f : DerivativeDirectSuitFacts) :
    ((derivativePartyRoles f).companyThirdPartyRole = .established ↔
      f.qualifiedShareholder = .established ∧ f.companyAsThirdParty = .established) ∧
    ((derivativePartyRoles f).coPlaintiffRole = .established ↔
      f.sameClaim = .established ∧ f.otherShareholderQualified = .established ∧
      f.beforeDebateEnd = .established) := by
  constructor <;> simp [derivativePartyRoles, FactStatus.all_eq_established_iff]

@[legal_model] structure DerivativeProceedsFacts where
  directSuit : FactStatus
  winningBenefitExists : FactStatus
  shareholderSeeksDirectPayment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure DerivativeProceedsOutcomes where
  benefitBelongsToCompany : FactStatus
  directPaymentUnsupported : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def derivativeProceedsOutcomes (f : DerivativeProceedsFacts) :
    DerivativeProceedsOutcomes :=
  { benefitBelongsToCompany := FactStatus.all [f.directSuit, f.winningBenefitExists]
    directPaymentUnsupported :=
      FactStatus.all [f.directSuit, f.shareholderSeeksDirectPayment] }

@[legal_model] def derivativeProceedsBinding :
    LegalModel (DerivativeProceedsFacts → DerivativeProceedsOutcomes) :=
  ⟨{ source := art25, methods := [.literal]
     conclusion := "股东依公司法第一百五十一条第二、三款直接起诉案件的胜诉利益归公司；股东请求被告直接向其承担责任的，不予支持。"
     scopeNote := "仅核验直接起诉的胜诉利益归属及股东直接受偿请求，不判断胜诉条件或利益执行；旧条号衔接待法学复核。"
     externalFacts := ["是否属直接起诉案件、是否形成胜诉利益、股东是否请求被告直接向其承担责任。"] },
    derivativeProceedsOutcomes⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem derivative_proceeds_iff (f : DerivativeProceedsFacts) :
    ((derivativeProceedsOutcomes f).benefitBelongsToCompany = .established ↔
      f.directSuit = .established ∧ f.winningBenefitExists = .established) ∧
    ((derivativeProceedsOutcomes f).directPaymentUnsupported = .established ↔
      f.directSuit = .established ∧ f.shareholderSeeksDirectPayment = .established) := by
  constructor <;> simp [derivativeProceedsOutcomes, FactStatus.all_eq_established_iff]

@[legal_model] structure DerivativeCostFacts where
  directSuit : FactStatus
  claimSupportedPartOrAll : FactStatus
  expensesReasonable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def companyBearsDerivativeCosts (f : DerivativeCostFacts) : FactStatus :=
  FactStatus.all [f.directSuit, f.claimSupportedPartOrAll, f.expensesReasonable]

@[legal_model] def derivativeCostBinding : LegalModel (DerivativeCostFacts → FactStatus) :=
  ⟨{ source := art26, methods := [.literal]
     conclusion := "股东依公司法第一百五十一条第二、三款直接起诉，诉讼请求部分或全部获支持的，公司应承担股东参加诉讼支付的合理费用。"
     scopeNote := "仅核验合理费用承担条件，不判断费用金额是否属于必要支出或证据；旧条号衔接待法学复核。"
     externalFacts := ["是否直接起诉、诉讼请求是否部分或全部获支持、费用是否合理且因参加诉讼支付。"] },
    companyBearsDerivativeCosts⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem derivative_cost_iff (f : DerivativeCostFacts) :
    companyBearsDerivativeCosts f = .established ↔
      f.directSuit = .established ∧ f.claimSupportedPartOrAll = .established ∧
      f.expensesReasonable = .established := by
  simp [companyBearsDerivativeCosts, FactStatus.all_eq_established_iff]

/-! ## 第27条：时间适用范围 -/

@[legal_model] structure TemporalApplicationFacts where
  finalBeforeEffective : FactStatus
  retrialUnderSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def appliesUnderArticle27 (f : TemporalApplicationFacts) : FactStatus :=
  (f.finalBeforeEffective.or f.retrialUnderSupervision).not

@[legal_model] def temporalApplicationBinding :
    LegalModel (TemporalApplicationFacts → FactStatus) :=
  ⟨{ source := art27, methods := [.literal]
     conclusion := "本规定自2017年9月1日起施行；施行后尚未终审案件适用，施行前已终审或适用审判监督程序再审的案件不适用。"
     scopeNote := "仅核验文本所列时间适用例外，不判断具体案件终审或再审程序；2020年修正版自2021-01-01施行与原文施行日的关系待法学复核。"
     externalFacts := ["案件是否在本规定施行前已终审、是否适用审判监督程序再审。"] },
    appliesUnderArticle27⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem temporal_application_iff (f : TemporalApplicationFacts) :
    appliesUnderArticle27 f = .established ↔
      f.finalBeforeEffective = .negated ∧ f.retrialUnderSupervision = .negated := by
  simp [appliesUnderArticle27, fact_not_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 旧条号援引与2023年修订《公司法》生成骨架的衔接筛查 -/

/-- 本规定涉及的全部旧《公司法》条/款援引类别。 -/
@[legal_model, legal_non_action] inductive OldCompanyCitation where
  | art22p2
  | art33
  | art33p2
  | art37p2
  | art71p2
  | art71p3
  | art72
  | art97
  | art151p1
  | art151p2
  | art151p3
  deriving DecidableEq, Repr

@[legal_model] def oldCompanyCitationScope : List OldCompanyCitation :=
  [.art22p2, .art33, .art33p2, .art37p2, .art71p2, .art71p3, .art72,
    .art97, .art151p1, .art151p2, .art151p3]

@[legal_model] def oldCompanyCitationScopeBinding : LegalModel (List OldCompanyCitation) :=
  ⟨{ source := art5, methods := [.literal, .systematic]
     conclusion := "汇集本规定援引的2018年修正《公司法》旧条/款类别，供与2023年修订本的结构存在性对照。"
     scopeNote := "仅建立旧条号援引清单，不把清单当作新法正式条号映射。"
     supporting := [⟨art2, .relatedProvision, "第2条援引旧公司法第二十二条第二款。"⟩,
       ⟨art4, .relatedProvision, "第4条援引旧公司法第二十二条第二款。"⟩,
       ⟨art7, .relatedProvision, "第7条援引旧公司法第三十三条、第九十七条。"⟩,
       ⟨art8, .relatedProvision, "第8条援引旧公司法第三十三条第二款。"⟩,
       ⟨art16, .relatedProvision, "第16条援引旧公司法第七十一条第三款。"⟩,
       ⟨art18, .relatedProvision, "第18条援引旧公司法第七十一条第三款。"⟩,
       ⟨art22, .relatedProvision, "第22条援引旧公司法第七十一条第二款、第三款及第七十二条。"⟩,
       ⟨art23, .relatedProvision, "第23条援引旧公司法第一百五十一条第一款、第三款。"⟩,
       ⟨art24, .relatedProvision, "第24条援引旧公司法第一百五十一条第一款、第二款、第三款。"⟩] },
    oldCompanyCitationScope⟩

@[legal_model] def oldCompanyCitationMapping :
    LegalModel.EnumerationMapping oldCompanyCitationScopeBinding :=
  { entries := [("公司法第二十二条第二款", [.art22p2]),
      ("公司法第三十三条", [.art33]),
      ("公司法第三十三条第二款", [.art33p2]),
      ("公司法第三十七条第二款", [.art37p2]),
      ("公司法第七十一条第二款", [.art71p2]),
      ("公司法第七十一条第三款", [.art71p3]),
      ("第七十二条", [.art72]),
      ("第九十七条", [.art97]),
      ("公司法第一百五十一条第一款", [.art151p1]),
      ("公司法第一百五十一条第二款", [.art151p2]),
      ("公司法第一百五十一条第三款", [.art151p3])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 仅核对2023年修订《公司法》生成骨架中是否存在对应的条/款位置。 -/
@[legal_model] def oldClauseStructurallyPresent : OldCompanyCitation → Bool
  | .art22p2 => sec_22.has "2"
  | .art33 => sec_33.has "1"
  | .art33p2 => sec_33.has "2"
  | .art37p2 => sec_37.has "2"
  | .art71p2 => sec_71.has "2"
  | .art71p3 => sec_71.has "3"
  | .art72 => sec_72.has "1"
  | .art97 => sec_97.has "1"
  | .art151p1 => sec_151.has "1"
  | .art151p2 => sec_151.has "2"
  | .art151p3 => sec_151.has "3"

/-- 输出两项：结构上是否存在；是否仍需实质衔接法学复核（恒为真，不擅自认定延续或失效）。 -/
@[legal_model] def screenOldCitation (c : OldCompanyCitation) : Bool × Bool :=
  (oldClauseStructurallyPresent c, true)

@[legal_model] def oldCitationScreenBinding : LegalModel (OldCompanyCitation → Bool × Bool) :=
  ⟨{ source := art5, methods := [.literal, .systematic]
     conclusion := "按2023年修订《公司法》生成骨架，仅核对旧条/款编号位置是否存在；结构存在不证明实质规则延续，结构缺失也不推出本解释整体失效，实质对应均待法学复核。"
     scopeNote := "只检查条/款位置存在性，不判断内容对应、时间效力或新法条号替代关系；不得把本筛查当作正式条号映射。"
     supporting := [⟨art16, .relatedProvision, "第16条援引旧公司法第七十一条第三款。"⟩,
       ⟨art18, .relatedProvision, "第18条援引旧公司法第七十一条第三款。"⟩,
       ⟨art23, .relatedProvision, "第23条援引旧公司法第一百五十一条第三款。"⟩] },
    screenOldCitation⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem old_37p2_absent_2023 :
    oldClauseStructurallyPresent .art37p2 = false := by decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem old_71p3_absent_2023 :
    oldClauseStructurallyPresent .art71p3 = false := by decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem old_151p3_absent_2023 :
    oldClauseStructurallyPresent .art151p3 = false := by decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem old_structurally_present_2023 :
    oldClauseStructurallyPresent .art22p2 = true ∧
    oldClauseStructurallyPresent .art33 = true ∧
    oldClauseStructurallyPresent .art33p2 = true ∧
    oldClauseStructurallyPresent .art71p2 = true ∧
    oldClauseStructurallyPresent .art72 = true ∧
    oldClauseStructurallyPresent .art97 = true ∧
    oldClauseStructurallyPresent .art151p1 = true ∧
    oldClauseStructurallyPresent .art151p2 = true := by decide

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem old_citation_requires_review (c : OldCompanyCitation) :
    (screenOldCitation c).2 = true := by cases c <;> rfl

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem old_citation_screen_examples :
    screenOldCitation .art37p2 = (false, true) ∧
    screenOldCitation .art71p3 = (false, true) ∧
    screenOldCitation .art151p3 = (false, true) ∧
    screenOldCitation .art22p2 = (true, true) ∧
    screenOldCitation .art71p2 = (true, true) := by decide

end CnLaw.Semantics.CompanyLaw.InterpretationIV
