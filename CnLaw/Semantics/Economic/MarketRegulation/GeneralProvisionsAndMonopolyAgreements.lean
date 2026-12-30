import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反垄断法》第1—21条 · 总则与垄断协议
2007-08-30 通过，2022-06-24 修正（《全国人民代表大会常务委员会关于修改〈中华人民共和国反垄断法〉的决定》），2022-08-01 施行，共8章70条。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S041（i_0—i_29 对应 s_1—s_21）
及 corpus/national/cn_05_041/articles 逐条双向核对；国家市场监督管理总局公布的2022年修正全文为第二重官方核对。
本区间在2022年修正中条号经调整后重新公布，本模块一律使用现行条号，不沿用2007年旧版条号。

本模块落入既有权威目录 CnLaw/Semantics/Economic/MarketRegulation，覆盖第一章总则第1—15条
的域外适用、垄断行为类型、公平竞争审查、集中授权、市场支配地位禁止、专营专卖行业保护与监管、
数字化手段禁止、行政权力禁止、反垄断委员会职责与授权转致、统一执法与省级授权、行业协会自律、
经营者与相关市场定义，以及第二章垄断协议第16—21条的垄断协议定义、横向与纵向协议禁止、
两项不予禁止豁免、组织或实质性帮助禁止、七类法定豁免情形与附加证明义务、行业协会组织禁止。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范与豁免后果作恒等映射不以 .not 倒置，授权、批准、认定与证明
作必要条失败关闭，开放列举与兜底由外部事实核定，范围外保持未定。
第1、4、5条第1款、第11条等立法目的、党的领导、制度建立与政策宣示条款不立语义模型，
已在双语映射中逐条披露；第18条第3款市场份额标准与「其他条件」、第20条七类情形、
第12条第2款组成与工作规则均为授权转致或外部核定，本模块不硬编码金额、比例、
市场份额阈值或公历月年天数近似；第22条起滥用市场支配地位、经营者集中、行政性垄断、
调查程序、法律责任与附则不在本专题范围。
-/

namespace CnLaw.Semantics.Economic.MarketRegulation.GeneralProvisionsAndMonopolyAgreements
open CnLaw CnLaw.Organization

/-- 境内经济活动中的垄断行为适用本法；境外的垄断行为对境内市场竞争产生排除、限制影响的，亦适用本法。 -/
@[legal_model] def art2ScopeDomesticAndExtraterritorial : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 2) "1"
       "中华人民共和国境内经济活动中的垄断行为，适用本法；中华人民共和国境外的垄断行为，对境内市场竞争产生排除、限制影响的，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "境内经济活动中的垄断行为适用本法；境外的垄断行为对境内市场竞争产生排除、限制影响的，亦适用本法。"
     scopeNote := "两分量逐分量锁死：境内适用与境外适用按连接点术语相对性分列，不合并为单一全局谓词；境外分支以「对境内市场竞争产生排除、限制影响」为必要条失败关闭，影响未核实时不编码适用也不编码不适用；境内分支不以境外影响为条件。"
     externalFacts := ["是否属中华人民共和国境内经济活动中的垄断行为", "该境内垄断行为是否适用本法", "是否属中华人民共和国境外的垄断行为", "该境外垄断行为是否对境内市场竞争产生排除、限制影响"] },
   fun domesticEconomicActivity domesticMonopolyConduct overseasMonopolyConduct domesticMarketEffect => (if domesticEconomicActivity = .established then domesticMonopolyConduct else .undetermined, if overseasMonopolyConduct = .established then domesticMarketEffect else .undetermined)⟩

/-- 本法规定的垄断行为包括经营者达成垄断协议、滥用市场支配地位、具有或者可能具有排除限制竞争效果的经营者集中三类。 -/
@[legal_model] def art3ThreeMonopolyConductTypes : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 3) "1"
       "本法规定的垄断行为包括："
     methods := [.literal, .systematic]
     conclusion := "本法规定的垄断行为包括经营者达成垄断协议、滥用市场支配地位、具有或者可能具有排除限制竞争效果的经营者集中三类。"
     scopeNote := "三类法定类型择一 or 主导（established 主导），不收窄为封闭必选合取；第三项「具有或者可能具有」两种效果由外部核定，不臆断门槛数值；定义性列举不推导责任或罚则，范围外保持未定。"
     externalFacts := ["是否在本法规定的垄断行为范围内", "是否属经营者达成垄断协议", "是否属经营者滥用市场支配地位", "是否属具有或者可能具有排除、限制竞争效果的经营者集中"] },
   fun statuteScope agreement dominanceAbuse concentrationEffect => if statuteScope = .established then ((agreement).or (dominanceAbuse)).or (concentrationEffect) else .undetermined⟩

/-- 行政机关和法律、法规授权的具有管理公共事务职能的组织在制定涉及市场主体经济活动的规定时，应当进行公平竞争审查。 -/
@[legal_model] def art5FairCompetitionReview : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 5) "2"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织在制定涉及市场主体经济活动的规定时，应当进行公平竞争审查。"
     methods := [.literal, .systematic]
     conclusion := "行政机关和法律、法规授权的具有管理公共事务职能的组织在制定涉及市场主体经济活动的规定时，应当进行公平竞争审查。"
     scopeNote := "羁束义务（应当）以「制定涉及市场主体经济活动的规定」与「属本款所列组织」两项合取为必要条失败关闭；必要条未获确证（未定或明确否定）时返回未定，不编码为义务亦不编码为豁免；第1款「国家建立健全公平竞争审查制度」为制度性宣示，本模型不把制度建立当作审查义务的前置条件。"
     externalFacts := ["是否在制定涉及市场主体经济活动的规定", "是否属行政机关或法律、法规授权的具有管理公共事务职能的组织", "是否进行公平竞争审查"] },
   fun ruleMaking subjectQualified reviewPerformed => if (ruleMaking).and (subjectQualified) = .established then reviewPerformed else .undetermined⟩

/-- 经营者可以通过公平竞争、自愿联合，依法实施集中，扩大经营规模，提高市场竞争能力。 -/
@[legal_model] def art6ConcentrationPermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 6) "1"
       "经营者可以通过公平竞争、自愿联合，依法实施集中，扩大经营规模，提高市场竞争能力。"
     methods := [.literal, .systematic]
     conclusion := "经营者可以通过公平竞争、自愿联合，依法实施集中，扩大经营规模，提高市场竞争能力。"
     scopeNote := "「可以」为裁量授权恒等映射不倒置，不推导必须实施集中的羁束义务，也不把授权当作经营者集中申报（第四章）的许可；「通过公平竞争、自愿联合」「依法实施」为授权行使方式由外部核定，范围外保持未定。"
     externalFacts := ["是否属经营者依法实施集中情形", "是否通过公平竞争、自愿联合实施集中"] },
   fun lawfulConcentrationScope concentrationByFairCompetition => if lawfulConcentrationScope = .established then concentrationByFairCompetition else .undetermined⟩

/-- 具有市场支配地位的经营者不得滥用市场支配地位，排除、限制竞争。 -/
@[legal_model] def art7DominanceAbuseProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 7) "1"
       "具有市场支配地位的经营者，不得滥用市场支配地位，排除、限制竞争。"
     methods := [.literal, .systematic]
     conclusion := "具有市场支配地位的经营者不得滥用市场支配地位，排除、限制竞争。"
     scopeNote := "禁止规范作恒等映射，以「滥用市场支配地位」与「排除、限制竞争」合取为构成要件，不以 .not 倒置（无滥用事实不会反向产生禁止成立）；主体限于具有市场支配地位的经营者，与第22条具体滥用行为类型按作用域分列，市场支配地位认定（第23、24条）由外部核定。"
     externalFacts := ["是否属具有市场支配地位的经营者", "是否滥用市场支配地位", "是否排除、限制竞争"] },
   fun dominantOperatorScope abuseOfDominance exclusionOrRestriction => if dominantOperatorScope = .established then (abuseOfDominance).and (exclusionOrRestriction) else .undetermined⟩

/-- 对国有经济占控制地位的关系国民经济命脉和国家安全的行业以及依法实行专营专卖的行业，国家保护其经营者合法经营活动，并对经营行为及商品和服务价格依法实施监管和调控。 -/
@[legal_model] def art8ProtectionAndRegulation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 8) "1"
       "国有经济占控制地位的关系国民经济命脉和国家安全的行业以及依法实行专营专卖的行业，国家对其经营者的合法经营活动予以保护，并对经营者的经营行为及其商品和服务的价格依法实施监管和调控，维护消费者利益，促进技术进步。"
     methods := [.literal, .systematic]
     conclusion := "对国有经济占控制地位的关系国民经济命脉和国家安全的行业以及依法实行专营专卖的行业，国家保护其经营者合法经营活动，并对经营行为及商品和服务价格依法实施监管和调控。"
     scopeNote := "两分量逐分量锁死：合法经营活动受保护与经营行为、价格的监管调控按客体相对性分列，不互推、不合并为单一谓词；行业范围（关系国民经济命脉和国家安全、依法实行专营专卖）由外部核定，不臆造行业清单或价格标准。"
     externalFacts := ["是否属国有经济占控制地位的关系国民经济命脉和国家安全的行业或依法实行专营专卖的行业", "国家是否对其经营者的合法经营活动予以保护", "是否属该行业经营行为及其商品和服务的价格", "国家是否依法实施监管和调控"] },
   fun protectedIndustryScope lawfulOperationProtected priceRegulationScope supervisionAndControl => (if protectedIndustryScope = .established then lawfulOperationProtected else .undetermined, if priceRegulationScope = .established then supervisionAndControl else .undetermined)⟩

/-- 前款规定行业的经营者应当依法经营、诚实守信、严格自律、接受社会公众监督，不得利用其控制地位或者专营专卖地位损害消费者利益。 -/
@[legal_model] def art8OperatorDutiesAndHarmProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 8) "2"
       "前款规定行业的经营者应当依法经营，诚实守信，严格自律，接受社会公众的监督，不得利用其控制地位或者专营专卖地位损害消费者利益。"
     methods := [.literal, .systematic]
     conclusion := "前款规定行业的经营者应当依法经营、诚实守信、严格自律、接受社会公众监督，不得利用其控制地位或者专营专卖地位损害消费者利益。"
     scopeNote := "两分量逐分量锁死：第一分量为羁束义务合取（negated 主导），第二分量为「不得利用控制地位或者专营专卖地位损害消费者利益」禁止规范恒等映射不倒置；羁束义务与禁止规范分列不互推，开放标准（诚实守信、严格自律）由外部核定。"
     externalFacts := ["是否属前款规定行业的经营者", "是否依法经营", "是否诚实守信、严格自律", "是否接受社会公众的监督", "是否利用其控制地位或者专营专卖地位损害消费者利益"] },
   fun operatorScope lawfulOperation selfDiscipline publicSupervision abuseOfStatusHarm => (if operatorScope = .established then (lawfulOperation).and ((selfDiscipline).and (publicSupervision)) else .undetermined, if operatorScope = .established then abuseOfStatusHarm else .undetermined)⟩

/-- 经营者不得利用数据和算法、技术、资本优势以及平台规则等从事本法禁止的垄断行为。 -/
@[legal_model] def art9DigitalMeansProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 9) "1"
       "经营者不得利用数据和算法、技术、资本优势以及平台规则等从事本法禁止的垄断行为。"
     methods := [.literal, .systematic]
     conclusion := "经营者不得利用数据和算法、技术、资本优势以及平台规则等从事本法禁止的垄断行为。"
     scopeNote := "禁止规范恒等映射不倒置；「数据和算法、技术、资本优势以及平台规则等」为开放列举，不收窄为封闭穷尽集；「本法禁止的垄断行为」为跨条转致必要条失败关闭，具体构成要件由外部核定，本模型不臆造其他条款内容。"
     externalFacts := ["是否属经营者", "是否属本法禁止的垄断行为", "是否利用数据和算法、技术、资本优势以及平台规则等手段实施"] },
   fun operatorScope statuteProhibitedConduct digitalOrPlatformMeans => if (operatorScope).and (statuteProhibitedConduct) = .established then digitalOrPlatformMeans else .undetermined⟩

/-- 行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，排除、限制竞争。 -/
@[legal_model] def art10AdministrativePowerProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 10) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，排除、限制竞争。"
     methods := [.literal, .systematic]
     conclusion := "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，排除、限制竞争。"
     scopeNote := "禁止规范恒等映射不倒置；主体限于行政机关与法律法规授权组织，与第7条经营者、第9条经营者按主体相对性分列；本条为总则层抽象禁止，第五章第39—45条具体行为类型属不同规范，不在本模型内推定。"
     externalFacts := ["是否属行政机关或法律、法规授权的具有管理公共事务职能的组织", "是否滥用行政权力", "是否排除、限制竞争"] },
   fun adminOrgScope administrativePowerAbuse exclusionOrRestriction => if adminOrgScope = .established then (administrativePowerAbuse).and (exclusionOrRestriction) else .undetermined⟩

/-- 国务院设立反垄断委员会，负责组织、协调、指导反垄断工作，履行研究拟订竞争政策、组织调查评估市场总体竞争状况、制定发布反垄断指南、协调反垄断行政执法工作及国务院规定的其他职责。 -/
@[legal_model] def art12CommitteeFunctions : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 12) "1"
       "国务院设立反垄断委员会，负责组织、协调、指导反垄断工作，履行下列职责："
     methods := [.literal, .systematic]
     conclusion := "国务院设立反垄断委员会，负责组织、协调、指导反垄断工作，履行研究拟订竞争政策、组织调查评估市场总体竞争状况、制定发布反垄断指南、协调反垄断行政执法工作及国务院规定的其他职责。"
     scopeNote := "镜像仅存引导句记录，五项职责按官方逐条全文核对并由外部事实核定；第（五）项「国务院规定的其他职责」为开放兜底，五项择一 or 主导不收窄为封闭必选合取；委员会设立与职责按职权恒等映射，不推导经营者的义务。"
     externalFacts := ["是否属国务院反垄断委员会组织、协调、指导反垄断工作范围", "是否履行第12条五项职责之一（含国务院规定的其他职责）"] },
   fun committeeScope oneOfFiveFunctions => if committeeScope = .established then oneOfFiveFunctions else .undetermined⟩

/-- 国务院反垄断委员会的组成和工作规则由国务院规定。 -/
@[legal_model] def art12CompositionDelegation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 12) "2"
       "国务院反垄断委员会的组成和工作规则由国务院规定。"
     methods := [.literal, .systematic]
     conclusion := "国务院反垄断委员会的组成和工作规则由国务院规定。"
     scopeNote := "授权转致条款：组成与工作规则内容由国务院规定，属外部核定事实，本模型不臆造组织名录、表决比例或议事程序；授权转致恒等映射与第1款委员会职责分列，范围外保持未定。"
     externalFacts := ["是否属国务院反垄断委员会的组成和工作规则事项", "是否已由国务院规定该组成和工作规则"] },
   fun committeeScope delegatedCompositionRules => if committeeScope = .established then delegatedCompositionRules else .undetermined⟩

/-- 国务院反垄断执法机构负责反垄断统一执法工作。 -/
@[legal_model] def art13UnifiedEnforcement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 13) "1"
       "国务院反垄断执法机构负责反垄断统一执法工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院反垄断执法机构负责反垄断统一执法工作。"
     scopeNote := "职权恒等映射不倒置；与第2款省级机构授权按层级相对性分列，本模型不把授权执法推导为统一执法主体变更；统一执法的具体案件范围由外部核定。"
     externalFacts := ["是否属国务院反垄断执法机构反垄断统一执法工作范围", "是否负责反垄断统一执法工作"] },
   fun unifiedEnforcementScope unifiedEnforcement => if unifiedEnforcementScope = .established then unifiedEnforcement else .undetermined⟩

/-- 国务院反垄断执法机构根据工作需要，可以授权省、自治区、直辖市人民政府相应的机构，依照本法规定负责有关反垄断执法工作。 -/
@[legal_model] def art13DelegatedEnforcement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 13) "2"
       "国务院反垄断执法机构根据工作需要，可以授权省、自治区、直辖市人民政府相应的机构，依照本法规定负责有关反垄断执法工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院反垄断执法机构根据工作需要，可以授权省、自治区、直辖市人民政府相应的机构，依照本法规定负责有关反垄断执法工作。"
     scopeNote := "「可以」为裁量授权非羁束义务；「根据工作需要」与授权主体资格两项合取为必要条失败关闭，必要条未获确证（未定或明确否定）时返回未定，不编码为准予授权亦不编码为禁止授权；「依照本法规定负责有关反垄断执法工作」为授权范围由外部核定，不臆造案件类型。"
     externalFacts := ["是否根据工作需要", "是否属国务院反垄断执法机构的授权职权", "省、自治区、直辖市人民政府相应机构是否依照本法规定负责有关反垄断执法工作"] },
   fun workNeed delegationAuthority provincialEnforcement => if (workNeed).and (delegationAuthority) = .established then provincialEnforcement else .undetermined⟩

/-- 行业协会应当加强行业自律，引导本行业的经营者依法竞争、合规经营，维护市场竞争秩序。 -/
@[legal_model] def art14AssociationSelfRegulation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 14) "1"
       "行业协会应当加强行业自律，引导本行业的经营者依法竞争，合规经营，维护市场竞争秩序。"
     methods := [.literal, .systematic]
     conclusion := "行业协会应当加强行业自律，引导本行业的经营者依法竞争、合规经营，维护市场竞争秩序。"
     scopeNote := "「应当」为羁束义务，四项内容合取失败关闭（negated 主导）；与第21条「行业协会不得组织本行业的经营者从事本章禁止的垄断行为」按规范类型分列，义务不推导为禁止、禁止不推导为义务；「依法竞争、合规经营」开放标准由外部核定。"
     externalFacts := ["是否属行业协会", "是否加强行业自律", "是否引导本行业的经营者", "是否引导依法竞争、合规经营", "是否维护市场竞争秩序"] },
   fun associationScope selfRegulation guidance compliantCompetition marketOrder => if associationScope = .established then (selfRegulation).and ((guidance).and ((compliantCompetition).and (marketOrder))) else .undetermined⟩

/-- 本法所称经营者，是指从事商品生产、经营或者提供服务的自然人、法人和非法人组织。 -/
@[legal_model] def art15OperatorDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 15) "1"
       "本法所称经营者，是指从事商品生产、经营或者提供服务的自然人、法人和非法人组织。"
     methods := [.literal, .systematic]
     conclusion := "本法所称经营者，是指从事商品生产、经营或者提供服务的自然人、法人和非法人组织。"
     scopeNote := "定义性恒等映射：仅在本法术语作用域内核定经营者身份，不跨法合并为全局主体类型；「从事商品生产、经营或者提供服务」三类择一范围由外部核定，不推导本法其他条款的构成要件或责任。"
     externalFacts := ["是否在本法所称经营者的术语作用域内", "是否为从事商品生产、经营或者提供服务的自然人、法人和非法人组织"] },
   fun definitionScope operatorIdentity => if definitionScope = .established then operatorIdentity else .undetermined⟩

/-- 本法所称相关市场，是指经营者在一定时期内就特定商品或者服务进行竞争的商品范围和地域范围。 -/
@[legal_model] def art15RelevantMarketDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 15) "2"
       "本法所称相关市场，是指经营者在一定时期内就特定商品或者服务（以下统称商品）进行竞争的商品范围和地域范围。"
     methods := [.literal, .systematic]
     conclusion := "本法所称相关市场，是指经营者在一定时期内就特定商品或者服务进行竞争的商品范围和地域范围。"
     scopeNote := "两分量逐分量锁死：商品范围与地域范围分列，不合并为单一市场谓词；「一定时期内」为期间要素由外部核定，本模型不硬编码公历月、年天数近似；术语相对性限定本法，不与其他法律的「市场」定义归一。"
     externalFacts := ["是否在本法所称相关市场的术语作用域内", "是否核定特定商品或者服务的商品范围", "是否核定进行竞争的地域范围"] },
   fun definitionScope productRange geographicRange => (if definitionScope = .established then productRange else .undetermined, if definitionScope = .established then geographicRange else .undetermined)⟩

/-- 本法所称垄断协议，是指排除、限制竞争的协议、决定或者其他协同行为。 -/
@[legal_model] def art16MonopolyAgreementDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 16) "1"
       "本法所称垄断协议，是指排除、限制竞争的协议、决定或者其他协同行为。"
     methods := [.literal, .systematic]
     conclusion := "本法所称垄断协议，是指排除、限制竞争的协议、决定或者其他协同行为。"
     scopeNote := "三类形式择一 or 主导（established 主导），「其他协同行为」为开放兜底由外部核定，不收窄为封闭必选合取；「排除、限制竞争」为定义要件合取失败关闭；定义不推导第17—19条禁止规范的构成要件。"
     externalFacts := ["是否在本法所称垄断协议的术语作用域内", "是否属协议", "是否属决定", "是否属其他协同行为", "是否排除、限制竞争"] },
   fun definitionScope agreement decision otherConcertedConduct exclusionOrRestriction => if definitionScope = .established then (((agreement).or (decision)).or (otherConcertedConduct)).and (exclusionOrRestriction) else .undetermined⟩

/-- 禁止具有竞争关系的经营者达成固定或者变更商品价格、限制生产或者销售数量、分割销售市场或者原材料采购市场、限制购买新技术新设备或者限制开发新技术新产品、联合抵制交易以及国务院反垄断执法机构认定的其他垄断协议。 -/
@[legal_model] def art17HorizontalAgreementProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 17) "1"
       "禁止具有竞争关系的经营者达成下列垄断协议："
     methods := [.literal, .systematic]
     conclusion := "禁止具有竞争关系的经营者达成固定或者变更商品价格、限制生产或者销售数量、分割销售市场或者原材料采购市场、限制购买新技术新设备或者限制开发新技术新产品、联合抵制交易以及国务院反垄断执法机构认定的其他垄断协议。"
     scopeNote := "禁止规范恒等映射不倒置；六项情形择一 or 主导由外部事实核定，镜像仅存引导句记录，第（六）项「国务院反垄断执法机构认定的其他垄断协议」为开放兜底不收窄为封闭合取；「具有竞争关系的经营者」与「达成」两项合取为必要条失败关闭。"
     externalFacts := ["是否属具有竞争关系的经营者", "是否达成第17条所列垄断协议", "是否属第17条六项情形之一（含认定的其他垄断协议）"] },
   fun competingOperators horizontalAgreement oneOfSixItems => if (competingOperators).and (horizontalAgreement) = .established then oneOfSixItems else .undetermined⟩

/-- 禁止经营者与交易相对人达成固定向第三人转售商品的价格、限定向第三人转售商品的最低价格以及国务院反垄断执法机构认定的其他垄断协议。 -/
@[legal_model] def art18VerticalAgreementProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 18) "1"
       "禁止经营者与交易相对人达成下列垄断协议："
     methods := [.literal, .systematic]
     conclusion := "禁止经营者与交易相对人达成固定向第三人转售商品的价格、限定向第三人转售商品的最低价格以及国务院反垄断执法机构认定的其他垄断协议。"
     scopeNote := "禁止规范恒等映射不倒置；三项情形择一 or 主导由外部核定，第（三）项为开放兜底；「经营者与交易相对人」与「达成」两项合取为必要条失败关闭；与第18条第2、3款豁免后果分列，不在本模型内叠加豁免。"
     externalFacts := ["是否属经营者与交易相对人", "是否达成第18条第一款所列垄断协议", "是否属第18条第一款三项情形之一（含认定的其他垄断协议）"] },
   fun operatorCounterparty verticalAgreement oneOfThreeItems => if (operatorCounterparty).and (verticalAgreement) = .established then oneOfThreeItems else .undetermined⟩

/-- 对前款第一项和第二项规定的协议，经营者能够证明其不具有排除、限制竞争效果的，不予禁止。 -/
@[legal_model] def art18NoEffectExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 18) "2"
       "对前款第一项和第二项规定的协议，经营者能够证明其不具有排除、限制竞争效果的，不予禁止。"
     methods := [.literal, .systematic]
     conclusion := "对前款第一项和第二项规定的协议，经营者能够证明其不具有排除、限制竞争效果的，不予禁止。"
     scopeNote := "豁免后果作恒等映射不以 .not 倒置（证明不能时不反向推出禁止成立）；「属前款第一项和第二项规定的协议」与「能够证明不具有排除、限制竞争效果」两项合取为必要条失败关闭，证明未核实时保持未定；与第1款禁止规范分列不互推。"
     externalFacts := ["是否属第18条第一款第一项和第二项规定的协议", "经营者是否能够证明其不具有排除、限制竞争效果", "是否产生不予禁止的豁免后果"] },
   fun firstTwoItems noExclusionEffectProven exemptionConsequence => if (firstTwoItems).and (noExclusionEffectProven) = .established then exemptionConsequence else .undetermined⟩

/-- 经营者能够证明其在相关市场的市场份额低于国务院反垄断执法机构规定的标准，并符合国务院反垄断执法机构规定的其他条件的，不予禁止。 -/
@[legal_model] def art18MarketShareExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 18) "3"
       "经营者能够证明其在相关市场的市场份额低于国务院反垄断执法机构规定的标准，并符合国务院反垄断执法机构规定的其他条件的，不予禁止。"
     methods := [.literal, .systematic]
     conclusion := "经营者能够证明其在相关市场的市场份额低于国务院反垄断执法机构规定的标准，并符合国务院反垄断执法机构规定的其他条件的，不予禁止。"
     scopeNote := "市场份额标准与「其他条件」均由国务院反垄断执法机构规定，属外部核定事实，本模型不硬编码数值或比例；「低于标准」「符合其他条件」「能够证明」三项合取为必要条失败关闭，必要条未获确证（未定或明确否定）时返回未定，不编码为准予豁免亦不编码为禁止；豁免后果恒等映射不倒置。"
     externalFacts := ["相关市场份额是否低于国务院反垄断执法机构规定的标准", "是否符合国务院反垄断执法机构规定的其他条件", "经营者是否能够证明上述两项", "是否产生不予禁止的豁免后果"] },
   fun shareBelowStandard otherConditionsMet proofProvided exemptionConsequence => if (shareBelowStandard).and ((otherConditionsMet).and (proofProvided)) = .established then exemptionConsequence else .undetermined⟩

/-- 经营者不得组织其他经营者达成垄断协议或者为其他经营者达成垄断协议提供实质性帮助。 -/
@[legal_model] def art19OrganizingOrAssistingProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 19) "1"
       "经营者不得组织其他经营者达成垄断协议或者为其他经营者达成垄断协议提供实质性帮助。"
     methods := [.literal, .systematic]
     conclusion := "经营者不得组织其他经营者达成垄断协议或者为其他经营者达成垄断协议提供实质性帮助。"
     scopeNote := "禁止规范恒等映射不倒置；「组织」「提供实质性帮助」两类行为择一 or 主导，不收窄为封闭必选合取；「实质性帮助」程度与「其他经营者」身份由外部核定；与第17、18条协议当事人禁止按主体相对性分列。"
     externalFacts := ["是否属经营者", "是否组织其他经营者达成垄断协议", "是否为其他经营者达成垄断协议提供实质性帮助"] },
   fun operatorScope organizingAgreement substantialAssistance => if operatorScope = .established then (organizingAgreement).or (substantialAssistance) else .undetermined⟩

/-- 经营者能够证明所达成的协议属于改进技术、提高质量降低成本、提高中小经营者经营效率、节约能源保护环境救灾救助等社会公共利益、经济不景气、保障对外贸易和对外经济合作正当利益以及法律和国务院规定的其他情形之一，不适用第17条、第18条第一款、第19条的规定。 -/
@[legal_model] def art20StatutoryExemptionGrounds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 20) "1"
       "经营者能够证明所达成的协议属于下列情形之一的，不适用本法第十七条、第十八条第一款、第十九条的规定："
     methods := [.literal, .systematic]
     conclusion := "经营者能够证明所达成的协议属于改进技术、提高质量降低成本、提高中小经营者经营效率、节约能源保护环境救灾救助等社会公共利益、经济不景气、保障对外贸易和对外经济合作正当利益以及法律和国务院规定的其他情形之一，不适用第17条、第18条第一款、第19条的规定。"
     scopeNote := "七类情形择一 or 主导由外部核定，第（七）项「法律和国务院规定的其他情形」为开放兜底；「能够证明」与「属于法定情形之一」两项合取为必要条失败关闭；「不适用」为豁免后果恒等映射不倒置，具体不适用范围按原文所列三条由外部核定，不扩张至其他条款；第2款附加证明义务另列。"
     externalFacts := ["经营者是否能够证明所达成的协议属于法定情形", "是否属第20条七类情形之一（含法律和国务院规定的其他情形）", "是否产生不适用第17条、第18条第一款、第19条的后果"] },
   fun proofProvided oneOfSevenGrounds nonApplicationConsequence => if (proofProvided).and (oneOfSevenGrounds) = .established then nonApplicationConsequence else .undetermined⟩

/-- 属于前款第一项至第五项情形，不适用第17条、第18条第一款、第19条规定的，经营者还应当证明所达成的协议不会严重限制相关市场的竞争，并且能够使消费者分享由此产生的利益。 -/
@[legal_model] def art20AdditionalProofDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 20) "2"
       "属于前款第一项至第五项情形，不适用本法第十七条、第十八条第一款、第十九条规定的，经营者还应当证明所达成的协议不会严重限制相关市场的竞争，并且能够使消费者分享由此产生的利益。"
     methods := [.literal, .systematic]
     conclusion := "属于前款第一项至第五项情形，不适用第17条、第18条第一款、第19条规定的，经营者还应当证明所达成的协议不会严重限制相关市场的竞争，并且能够使消费者分享由此产生的利益。"
     scopeNote := "羁束义务（还应当证明）两项合取失败关闭（negated 主导）；「属于前款第一项至第五项情形」与「不适用三条禁止规定」两项合取为必要条失败关闭，第六、七项情形不在本款义务范围内，范围外保持未定；「不会严重限制相关市场的竞争」「使消费者分享由此产生的利益」开放标准由外部核定；与第1款豁免后果分列不互推。"
     externalFacts := ["是否属第20条第一款第一项至第五项情形", "是否已不适用第17条、第18条第一款、第19条的规定", "是否证明所达成的协议不会严重限制相关市场的竞争", "是否证明能够使消费者分享由此产生的利益"] },
   fun firstFiveGrounds nonApplicationApplied noSevereRestrictionProven consumerBenefitProven => if (firstFiveGrounds).and (nonApplicationApplied) = .established then (noSevereRestrictionProven).and (consumerBenefitProven) else .undetermined⟩

/-- 行业协会不得组织本行业的经营者从事本章禁止的垄断行为。 -/
@[legal_model] def art21AssociationOrganizationProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 21) "1"
       "行业协会不得组织本行业的经营者从事本章禁止的垄断行为。"
     methods := [.literal, .systematic]
     conclusion := "行业协会不得组织本行业的经营者从事本章禁止的垄断行为。"
     scopeNote := "禁止规范恒等映射不倒置；「本章禁止的垄断行为」为跨条转致必要条失败关闭，具体构成要件由外部核定，不臆造第17—19条内容；与第14条行业协会自律羁束义务按规范类型分列，义务不推导为禁止；「本行业的经营者」由外部核定。"
     externalFacts := ["是否属行业协会", "是否属本章禁止的垄断行为", "是否组织本行业的经营者从事该垄断行为"] },
   fun associationScope chapterProhibitedConduct organizationOfOperators => if (associationScope).and (chapterProhibitedConduct) = .established then organizationOfOperators else .undetermined⟩

theorem art2_scope_domestic_and_extraterritorial_states :
    (art2ScopeDomesticAndExtraterritorial.expected .established .established .established .established).1 = .established ∧ (art2ScopeDomesticAndExtraterritorial.expected .established .established .established .established).2 = .established ∧
    (art2ScopeDomesticAndExtraterritorial.expected .established .negated .established .established).1 = .negated ∧ (art2ScopeDomesticAndExtraterritorial.expected .established .negated .established .established).2 = .established ∧
    (art2ScopeDomesticAndExtraterritorial.expected .established .undetermined .established .established).1 = .undetermined ∧ (art2ScopeDomesticAndExtraterritorial.expected .established .undetermined .established .established).2 = .established ∧
    (art2ScopeDomesticAndExtraterritorial.expected .established .established .established .undetermined).1 = .established ∧ (art2ScopeDomesticAndExtraterritorial.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art2_scope_domestic_and_extraterritorial_components_distinct :
    (art2ScopeDomesticAndExtraterritorial.expected .established .established .established .negated).1 = .established ∧ (art2ScopeDomesticAndExtraterritorial.expected .established .established .established .negated).2 = .negated := by decide

theorem art2_scope_domestic_and_extraterritorial_gate_undetermined_witness :
    (art2ScopeDomesticAndExtraterritorial.expected .undetermined .established .established .established).1 = .undetermined ∧ (art2ScopeDomesticAndExtraterritorial.expected .undetermined .established .established .established).2 = .established ∧
    (art2ScopeDomesticAndExtraterritorial.expected .established .established .undetermined .established).1 = .established ∧ (art2ScopeDomesticAndExtraterritorial.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art2_scope_domestic_and_extraterritorial_provision_article : art2ScopeDomesticAndExtraterritorial.provision.article = .ordinary 2 := by decide

theorem art3_three_monopoly_conduct_types_states :
    art3ThreeMonopolyConductTypes.expected .established .established .established .established = .established ∧
    art3ThreeMonopolyConductTypes.expected .established .negated .negated .negated = .negated ∧
    art3ThreeMonopolyConductTypes.expected .established .negated .negated .undetermined = .undetermined ∧
    art3ThreeMonopolyConductTypes.expected .established .established .established .undetermined = .established := by decide

theorem art3_three_monopoly_conduct_types_established_iff (statuteScope : FactStatus) (agreement : FactStatus) (dominanceAbuse : FactStatus) (concentrationEffect : FactStatus) :
    art3ThreeMonopolyConductTypes.expected statuteScope agreement dominanceAbuse concentrationEffect = .established ↔ (statuteScope = .established ∧ ((agreement = .established ∨ dominanceAbuse = .established) ∨ concentrationEffect = .established)) := by
  cases statuteScope <;> cases agreement <;> cases dominanceAbuse <;> cases concentrationEffect <;> decide

theorem art3_three_monopoly_conduct_types_gate_undetermined_witness :
    art3ThreeMonopolyConductTypes.expected .undetermined .established .established .established = .undetermined := by decide

theorem art3_three_monopoly_conduct_types_provision_article : art3ThreeMonopolyConductTypes.provision.article = .ordinary 3 := by decide

theorem art5_fair_competition_review_states :
    art5FairCompetitionReview.expected .established .established .established = .established ∧
    art5FairCompetitionReview.expected .established .established .negated = .negated ∧
    art5FairCompetitionReview.expected .established .established .undetermined = .undetermined := by decide

theorem art5_fair_competition_review_established_iff (ruleMaking : FactStatus) (subjectQualified : FactStatus) (reviewPerformed : FactStatus) :
    art5FairCompetitionReview.expected ruleMaking subjectQualified reviewPerformed = .established ↔ ((ruleMaking = .established ∧ subjectQualified = .established) ∧ reviewPerformed = .established) := by
  cases ruleMaking <;> cases subjectQualified <;> cases reviewPerformed <;> decide

theorem art5_fair_competition_review_negated_iff (ruleMaking : FactStatus) (subjectQualified : FactStatus) (reviewPerformed : FactStatus) :
    art5FairCompetitionReview.expected ruleMaking subjectQualified reviewPerformed = .negated ↔ ((ruleMaking = .established ∧ subjectQualified = .established) ∧ reviewPerformed = .negated) := by
  cases ruleMaking <;> cases subjectQualified <;> cases reviewPerformed <;> decide

theorem art5_fair_competition_review_gate_undetermined_witness :
    art5FairCompetitionReview.expected .undetermined .established .established = .undetermined ∧
    art5FairCompetitionReview.expected .established .undetermined .established = .undetermined ∧
    art5FairCompetitionReview.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_fair_competition_review_provision_article : art5FairCompetitionReview.provision.article = .ordinary 5 := by decide

theorem art6_concentration_permission_states :
    art6ConcentrationPermission.expected .established .established = .established ∧
    art6ConcentrationPermission.expected .established .negated = .negated ∧
    art6ConcentrationPermission.expected .established .undetermined = .undetermined := by decide

theorem art6_concentration_permission_established_iff (lawfulConcentrationScope : FactStatus) (concentrationByFairCompetition : FactStatus) :
    art6ConcentrationPermission.expected lawfulConcentrationScope concentrationByFairCompetition = .established ↔ (lawfulConcentrationScope = .established ∧ concentrationByFairCompetition = .established) := by
  cases lawfulConcentrationScope <;> cases concentrationByFairCompetition <;> decide

theorem art6_concentration_permission_negated_iff (lawfulConcentrationScope : FactStatus) (concentrationByFairCompetition : FactStatus) :
    art6ConcentrationPermission.expected lawfulConcentrationScope concentrationByFairCompetition = .negated ↔ (lawfulConcentrationScope = .established ∧ concentrationByFairCompetition = .negated) := by
  cases lawfulConcentrationScope <;> cases concentrationByFairCompetition <;> decide

theorem art6_concentration_permission_gate_undetermined_witness :
    art6ConcentrationPermission.expected .undetermined .established = .undetermined := by decide

theorem art6_concentration_permission_provision_article : art6ConcentrationPermission.provision.article = .ordinary 6 := by decide

theorem art7_dominance_abuse_prohibition_states :
    art7DominanceAbuseProhibition.expected .established .established .established = .established ∧
    art7DominanceAbuseProhibition.expected .established .established .negated = .negated ∧
    art7DominanceAbuseProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art7_dominance_abuse_prohibition_established_iff (dominantOperatorScope : FactStatus) (abuseOfDominance : FactStatus) (exclusionOrRestriction : FactStatus) :
    art7DominanceAbuseProhibition.expected dominantOperatorScope abuseOfDominance exclusionOrRestriction = .established ↔ (dominantOperatorScope = .established ∧ (abuseOfDominance = .established ∧ exclusionOrRestriction = .established)) := by
  cases dominantOperatorScope <;> cases abuseOfDominance <;> cases exclusionOrRestriction <;> decide

theorem art7_dominance_abuse_prohibition_negated_iff (dominantOperatorScope : FactStatus) (abuseOfDominance : FactStatus) (exclusionOrRestriction : FactStatus) :
    art7DominanceAbuseProhibition.expected dominantOperatorScope abuseOfDominance exclusionOrRestriction = .negated ↔ (dominantOperatorScope = .established ∧ (abuseOfDominance = .negated ∨ exclusionOrRestriction = .negated)) := by
  cases dominantOperatorScope <;> cases abuseOfDominance <;> cases exclusionOrRestriction <;> decide

theorem art7_dominance_abuse_prohibition_gate_undetermined_witness :
    art7DominanceAbuseProhibition.expected .undetermined .established .established = .undetermined := by decide

theorem art7_dominance_abuse_prohibition_provision_article : art7DominanceAbuseProhibition.provision.article = .ordinary 7 := by decide

theorem art8_protection_and_regulation_states :
    (art8ProtectionAndRegulation.expected .established .established .established .established).1 = .established ∧ (art8ProtectionAndRegulation.expected .established .established .established .established).2 = .established ∧
    (art8ProtectionAndRegulation.expected .established .negated .established .established).1 = .negated ∧ (art8ProtectionAndRegulation.expected .established .negated .established .established).2 = .established ∧
    (art8ProtectionAndRegulation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art8ProtectionAndRegulation.expected .established .undetermined .established .established).2 = .established ∧
    (art8ProtectionAndRegulation.expected .established .established .established .undetermined).1 = .established ∧ (art8ProtectionAndRegulation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art8_protection_and_regulation_components_distinct :
    (art8ProtectionAndRegulation.expected .established .established .established .negated).1 = .established ∧ (art8ProtectionAndRegulation.expected .established .established .established .negated).2 = .negated := by decide

theorem art8_protection_and_regulation_gate_undetermined_witness :
    (art8ProtectionAndRegulation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art8ProtectionAndRegulation.expected .undetermined .established .established .established).2 = .established ∧
    (art8ProtectionAndRegulation.expected .established .established .undetermined .established).1 = .established ∧ (art8ProtectionAndRegulation.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art8_protection_and_regulation_provision_article : art8ProtectionAndRegulation.provision.article = .ordinary 8 := by decide

theorem art8_operator_duties_and_harm_prohibition_states :
    (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .established .established).1 = .established ∧ (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .established .established).2 = .established ∧
    (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .negated .established).1 = .negated ∧ (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .negated .established).2 = .established ∧
    (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .undetermined .established).2 = .established ∧
    (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .established .undetermined).1 = .established ∧ (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art8_operator_duties_and_harm_prohibition_components_distinct :
    (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .established .negated).1 = .established ∧ (art8OperatorDutiesAndHarmProhibition.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art8_operator_duties_and_harm_prohibition_gate_undetermined_witness :
    (art8OperatorDutiesAndHarmProhibition.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art8OperatorDutiesAndHarmProhibition.expected .undetermined .established .established .established .established).2 = .undetermined := by decide

theorem art8_operator_duties_and_harm_prohibition_provision_article : art8OperatorDutiesAndHarmProhibition.provision.article = .ordinary 8 := by decide

theorem art9_digital_means_prohibition_states :
    art9DigitalMeansProhibition.expected .established .established .established = .established ∧
    art9DigitalMeansProhibition.expected .established .established .negated = .negated ∧
    art9DigitalMeansProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art9_digital_means_prohibition_established_iff (operatorScope : FactStatus) (statuteProhibitedConduct : FactStatus) (digitalOrPlatformMeans : FactStatus) :
    art9DigitalMeansProhibition.expected operatorScope statuteProhibitedConduct digitalOrPlatformMeans = .established ↔ ((operatorScope = .established ∧ statuteProhibitedConduct = .established) ∧ digitalOrPlatformMeans = .established) := by
  cases operatorScope <;> cases statuteProhibitedConduct <;> cases digitalOrPlatformMeans <;> decide

theorem art9_digital_means_prohibition_negated_iff (operatorScope : FactStatus) (statuteProhibitedConduct : FactStatus) (digitalOrPlatformMeans : FactStatus) :
    art9DigitalMeansProhibition.expected operatorScope statuteProhibitedConduct digitalOrPlatformMeans = .negated ↔ ((operatorScope = .established ∧ statuteProhibitedConduct = .established) ∧ digitalOrPlatformMeans = .negated) := by
  cases operatorScope <;> cases statuteProhibitedConduct <;> cases digitalOrPlatformMeans <;> decide

theorem art9_digital_means_prohibition_gate_undetermined_witness :
    art9DigitalMeansProhibition.expected .undetermined .established .established = .undetermined ∧
    art9DigitalMeansProhibition.expected .established .undetermined .established = .undetermined ∧
    art9DigitalMeansProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_digital_means_prohibition_provision_article : art9DigitalMeansProhibition.provision.article = .ordinary 9 := by decide

theorem art10_administrative_power_prohibition_states :
    art10AdministrativePowerProhibition.expected .established .established .established = .established ∧
    art10AdministrativePowerProhibition.expected .established .established .negated = .negated ∧
    art10AdministrativePowerProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art10_administrative_power_prohibition_established_iff (adminOrgScope : FactStatus) (administrativePowerAbuse : FactStatus) (exclusionOrRestriction : FactStatus) :
    art10AdministrativePowerProhibition.expected adminOrgScope administrativePowerAbuse exclusionOrRestriction = .established ↔ (adminOrgScope = .established ∧ (administrativePowerAbuse = .established ∧ exclusionOrRestriction = .established)) := by
  cases adminOrgScope <;> cases administrativePowerAbuse <;> cases exclusionOrRestriction <;> decide

theorem art10_administrative_power_prohibition_negated_iff (adminOrgScope : FactStatus) (administrativePowerAbuse : FactStatus) (exclusionOrRestriction : FactStatus) :
    art10AdministrativePowerProhibition.expected adminOrgScope administrativePowerAbuse exclusionOrRestriction = .negated ↔ (adminOrgScope = .established ∧ (administrativePowerAbuse = .negated ∨ exclusionOrRestriction = .negated)) := by
  cases adminOrgScope <;> cases administrativePowerAbuse <;> cases exclusionOrRestriction <;> decide

theorem art10_administrative_power_prohibition_gate_undetermined_witness :
    art10AdministrativePowerProhibition.expected .undetermined .established .established = .undetermined := by decide

theorem art10_administrative_power_prohibition_provision_article : art10AdministrativePowerProhibition.provision.article = .ordinary 10 := by decide

theorem art12_committee_functions_states :
    art12CommitteeFunctions.expected .established .established = .established ∧
    art12CommitteeFunctions.expected .established .negated = .negated ∧
    art12CommitteeFunctions.expected .established .undetermined = .undetermined := by decide

theorem art12_committee_functions_established_iff (committeeScope : FactStatus) (oneOfFiveFunctions : FactStatus) :
    art12CommitteeFunctions.expected committeeScope oneOfFiveFunctions = .established ↔ (committeeScope = .established ∧ oneOfFiveFunctions = .established) := by
  cases committeeScope <;> cases oneOfFiveFunctions <;> decide

theorem art12_committee_functions_negated_iff (committeeScope : FactStatus) (oneOfFiveFunctions : FactStatus) :
    art12CommitteeFunctions.expected committeeScope oneOfFiveFunctions = .negated ↔ (committeeScope = .established ∧ oneOfFiveFunctions = .negated) := by
  cases committeeScope <;> cases oneOfFiveFunctions <;> decide

theorem art12_committee_functions_gate_undetermined_witness :
    art12CommitteeFunctions.expected .undetermined .established = .undetermined := by decide

theorem art12_committee_functions_provision_article : art12CommitteeFunctions.provision.article = .ordinary 12 := by decide

theorem art12_composition_delegation_states :
    art12CompositionDelegation.expected .established .established = .established ∧
    art12CompositionDelegation.expected .established .negated = .negated ∧
    art12CompositionDelegation.expected .established .undetermined = .undetermined := by decide

theorem art12_composition_delegation_established_iff (committeeScope : FactStatus) (delegatedCompositionRules : FactStatus) :
    art12CompositionDelegation.expected committeeScope delegatedCompositionRules = .established ↔ (committeeScope = .established ∧ delegatedCompositionRules = .established) := by
  cases committeeScope <;> cases delegatedCompositionRules <;> decide

theorem art12_composition_delegation_negated_iff (committeeScope : FactStatus) (delegatedCompositionRules : FactStatus) :
    art12CompositionDelegation.expected committeeScope delegatedCompositionRules = .negated ↔ (committeeScope = .established ∧ delegatedCompositionRules = .negated) := by
  cases committeeScope <;> cases delegatedCompositionRules <;> decide

theorem art12_composition_delegation_gate_undetermined_witness :
    art12CompositionDelegation.expected .undetermined .established = .undetermined := by decide

theorem art12_composition_delegation_provision_article : art12CompositionDelegation.provision.article = .ordinary 12 := by decide

theorem art13_unified_enforcement_states :
    art13UnifiedEnforcement.expected .established .established = .established ∧
    art13UnifiedEnforcement.expected .established .negated = .negated ∧
    art13UnifiedEnforcement.expected .established .undetermined = .undetermined := by decide

theorem art13_unified_enforcement_established_iff (unifiedEnforcementScope : FactStatus) (unifiedEnforcement : FactStatus) :
    art13UnifiedEnforcement.expected unifiedEnforcementScope unifiedEnforcement = .established ↔ (unifiedEnforcementScope = .established ∧ unifiedEnforcement = .established) := by
  cases unifiedEnforcementScope <;> cases unifiedEnforcement <;> decide

theorem art13_unified_enforcement_negated_iff (unifiedEnforcementScope : FactStatus) (unifiedEnforcement : FactStatus) :
    art13UnifiedEnforcement.expected unifiedEnforcementScope unifiedEnforcement = .negated ↔ (unifiedEnforcementScope = .established ∧ unifiedEnforcement = .negated) := by
  cases unifiedEnforcementScope <;> cases unifiedEnforcement <;> decide

theorem art13_unified_enforcement_gate_undetermined_witness :
    art13UnifiedEnforcement.expected .undetermined .established = .undetermined := by decide

theorem art13_unified_enforcement_provision_article : art13UnifiedEnforcement.provision.article = .ordinary 13 := by decide

theorem art13_delegated_enforcement_states :
    art13DelegatedEnforcement.expected .established .established .established = .established ∧
    art13DelegatedEnforcement.expected .established .established .negated = .negated ∧
    art13DelegatedEnforcement.expected .established .established .undetermined = .undetermined := by decide

theorem art13_delegated_enforcement_established_iff (workNeed : FactStatus) (delegationAuthority : FactStatus) (provincialEnforcement : FactStatus) :
    art13DelegatedEnforcement.expected workNeed delegationAuthority provincialEnforcement = .established ↔ ((workNeed = .established ∧ delegationAuthority = .established) ∧ provincialEnforcement = .established) := by
  cases workNeed <;> cases delegationAuthority <;> cases provincialEnforcement <;> decide

theorem art13_delegated_enforcement_negated_iff (workNeed : FactStatus) (delegationAuthority : FactStatus) (provincialEnforcement : FactStatus) :
    art13DelegatedEnforcement.expected workNeed delegationAuthority provincialEnforcement = .negated ↔ ((workNeed = .established ∧ delegationAuthority = .established) ∧ provincialEnforcement = .negated) := by
  cases workNeed <;> cases delegationAuthority <;> cases provincialEnforcement <;> decide

theorem art13_delegated_enforcement_gate_undetermined_witness :
    art13DelegatedEnforcement.expected .established .undetermined .established = .undetermined ∧
    art13DelegatedEnforcement.expected .undetermined .established .established = .undetermined ∧
    art13DelegatedEnforcement.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art13_delegated_enforcement_provision_article : art13DelegatedEnforcement.provision.article = .ordinary 13 := by decide

theorem art14_association_self_regulation_states :
    art14AssociationSelfRegulation.expected .established .established .established .established .established = .established ∧
    art14AssociationSelfRegulation.expected .established .established .established .established .negated = .negated ∧
    art14AssociationSelfRegulation.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art14_association_self_regulation_gate_undetermined_witness :
    art14AssociationSelfRegulation.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art14_association_self_regulation_provision_article : art14AssociationSelfRegulation.provision.article = .ordinary 14 := by decide

theorem art15_operator_definition_states :
    art15OperatorDefinition.expected .established .established = .established ∧
    art15OperatorDefinition.expected .established .negated = .negated ∧
    art15OperatorDefinition.expected .established .undetermined = .undetermined := by decide

theorem art15_operator_definition_established_iff (definitionScope : FactStatus) (operatorIdentity : FactStatus) :
    art15OperatorDefinition.expected definitionScope operatorIdentity = .established ↔ (definitionScope = .established ∧ operatorIdentity = .established) := by
  cases definitionScope <;> cases operatorIdentity <;> decide

theorem art15_operator_definition_negated_iff (definitionScope : FactStatus) (operatorIdentity : FactStatus) :
    art15OperatorDefinition.expected definitionScope operatorIdentity = .negated ↔ (definitionScope = .established ∧ operatorIdentity = .negated) := by
  cases definitionScope <;> cases operatorIdentity <;> decide

theorem art15_operator_definition_gate_undetermined_witness :
    art15OperatorDefinition.expected .undetermined .established = .undetermined := by decide

theorem art15_operator_definition_provision_article : art15OperatorDefinition.provision.article = .ordinary 15 := by decide

theorem art15_relevant_market_definition_states :
    (art15RelevantMarketDefinition.expected .established .established .established).1 = .established ∧ (art15RelevantMarketDefinition.expected .established .established .established).2 = .established ∧
    (art15RelevantMarketDefinition.expected .established .negated .established).1 = .negated ∧ (art15RelevantMarketDefinition.expected .established .negated .established).2 = .established ∧
    (art15RelevantMarketDefinition.expected .established .undetermined .established).1 = .undetermined ∧ (art15RelevantMarketDefinition.expected .established .undetermined .established).2 = .established ∧
    (art15RelevantMarketDefinition.expected .established .established .undetermined).1 = .established ∧ (art15RelevantMarketDefinition.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art15_relevant_market_definition_components_distinct :
    (art15RelevantMarketDefinition.expected .established .established .negated).1 = .established ∧ (art15RelevantMarketDefinition.expected .established .established .negated).2 = .negated := by decide

theorem art15_relevant_market_definition_gate_undetermined_witness :
    (art15RelevantMarketDefinition.expected .undetermined .established .established).1 = .undetermined ∧ (art15RelevantMarketDefinition.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art15_relevant_market_definition_provision_article : art15RelevantMarketDefinition.provision.article = .ordinary 15 := by decide

theorem art16_monopoly_agreement_definition_states :
    art16MonopolyAgreementDefinition.expected .established .established .established .established .established = .established ∧
    art16MonopolyAgreementDefinition.expected .established .established .established .established .negated = .negated ∧
    art16MonopolyAgreementDefinition.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art16_monopoly_agreement_definition_gate_undetermined_witness :
    art16MonopolyAgreementDefinition.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art16_monopoly_agreement_definition_provision_article : art16MonopolyAgreementDefinition.provision.article = .ordinary 16 := by decide

theorem art17_horizontal_agreement_prohibition_states :
    art17HorizontalAgreementProhibition.expected .established .established .established = .established ∧
    art17HorizontalAgreementProhibition.expected .established .established .negated = .negated ∧
    art17HorizontalAgreementProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art17_horizontal_agreement_prohibition_established_iff (competingOperators : FactStatus) (horizontalAgreement : FactStatus) (oneOfSixItems : FactStatus) :
    art17HorizontalAgreementProhibition.expected competingOperators horizontalAgreement oneOfSixItems = .established ↔ ((competingOperators = .established ∧ horizontalAgreement = .established) ∧ oneOfSixItems = .established) := by
  cases competingOperators <;> cases horizontalAgreement <;> cases oneOfSixItems <;> decide

theorem art17_horizontal_agreement_prohibition_negated_iff (competingOperators : FactStatus) (horizontalAgreement : FactStatus) (oneOfSixItems : FactStatus) :
    art17HorizontalAgreementProhibition.expected competingOperators horizontalAgreement oneOfSixItems = .negated ↔ ((competingOperators = .established ∧ horizontalAgreement = .established) ∧ oneOfSixItems = .negated) := by
  cases competingOperators <;> cases horizontalAgreement <;> cases oneOfSixItems <;> decide

theorem art17_horizontal_agreement_prohibition_gate_undetermined_witness :
    art17HorizontalAgreementProhibition.expected .undetermined .established .established = .undetermined ∧
    art17HorizontalAgreementProhibition.expected .established .undetermined .established = .undetermined ∧
    art17HorizontalAgreementProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_horizontal_agreement_prohibition_provision_article : art17HorizontalAgreementProhibition.provision.article = .ordinary 17 := by decide

theorem art18_vertical_agreement_prohibition_states :
    art18VerticalAgreementProhibition.expected .established .established .established = .established ∧
    art18VerticalAgreementProhibition.expected .established .established .negated = .negated ∧
    art18VerticalAgreementProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art18_vertical_agreement_prohibition_established_iff (operatorCounterparty : FactStatus) (verticalAgreement : FactStatus) (oneOfThreeItems : FactStatus) :
    art18VerticalAgreementProhibition.expected operatorCounterparty verticalAgreement oneOfThreeItems = .established ↔ ((operatorCounterparty = .established ∧ verticalAgreement = .established) ∧ oneOfThreeItems = .established) := by
  cases operatorCounterparty <;> cases verticalAgreement <;> cases oneOfThreeItems <;> decide

theorem art18_vertical_agreement_prohibition_negated_iff (operatorCounterparty : FactStatus) (verticalAgreement : FactStatus) (oneOfThreeItems : FactStatus) :
    art18VerticalAgreementProhibition.expected operatorCounterparty verticalAgreement oneOfThreeItems = .negated ↔ ((operatorCounterparty = .established ∧ verticalAgreement = .established) ∧ oneOfThreeItems = .negated) := by
  cases operatorCounterparty <;> cases verticalAgreement <;> cases oneOfThreeItems <;> decide

theorem art18_vertical_agreement_prohibition_gate_undetermined_witness :
    art18VerticalAgreementProhibition.expected .undetermined .established .established = .undetermined ∧
    art18VerticalAgreementProhibition.expected .established .undetermined .established = .undetermined ∧
    art18VerticalAgreementProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art18_vertical_agreement_prohibition_provision_article : art18VerticalAgreementProhibition.provision.article = .ordinary 18 := by decide

theorem art18_no_effect_exemption_states :
    art18NoEffectExemption.expected .established .established .established = .established ∧
    art18NoEffectExemption.expected .established .established .negated = .negated ∧
    art18NoEffectExemption.expected .established .established .undetermined = .undetermined := by decide

theorem art18_no_effect_exemption_established_iff (firstTwoItems : FactStatus) (noExclusionEffectProven : FactStatus) (exemptionConsequence : FactStatus) :
    art18NoEffectExemption.expected firstTwoItems noExclusionEffectProven exemptionConsequence = .established ↔ ((firstTwoItems = .established ∧ noExclusionEffectProven = .established) ∧ exemptionConsequence = .established) := by
  cases firstTwoItems <;> cases noExclusionEffectProven <;> cases exemptionConsequence <;> decide

theorem art18_no_effect_exemption_negated_iff (firstTwoItems : FactStatus) (noExclusionEffectProven : FactStatus) (exemptionConsequence : FactStatus) :
    art18NoEffectExemption.expected firstTwoItems noExclusionEffectProven exemptionConsequence = .negated ↔ ((firstTwoItems = .established ∧ noExclusionEffectProven = .established) ∧ exemptionConsequence = .negated) := by
  cases firstTwoItems <;> cases noExclusionEffectProven <;> cases exemptionConsequence <;> decide

theorem art18_no_effect_exemption_gate_undetermined_witness :
    art18NoEffectExemption.expected .undetermined .established .established = .undetermined ∧
    art18NoEffectExemption.expected .established .undetermined .established = .undetermined ∧
    art18NoEffectExemption.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art18_no_effect_exemption_provision_article : art18NoEffectExemption.provision.article = .ordinary 18 := by decide

theorem art18_market_share_exemption_states :
    art18MarketShareExemption.expected .established .established .established .established = .established ∧
    art18MarketShareExemption.expected .established .established .established .negated = .negated ∧
    art18MarketShareExemption.expected .established .established .established .undetermined = .undetermined := by decide

theorem art18_market_share_exemption_established_iff (shareBelowStandard : FactStatus) (otherConditionsMet : FactStatus) (proofProvided : FactStatus) (exemptionConsequence : FactStatus) :
    art18MarketShareExemption.expected shareBelowStandard otherConditionsMet proofProvided exemptionConsequence = .established ↔ ((shareBelowStandard = .established ∧ (otherConditionsMet = .established ∧ proofProvided = .established)) ∧ exemptionConsequence = .established) := by
  cases shareBelowStandard <;> cases otherConditionsMet <;> cases proofProvided <;> cases exemptionConsequence <;> decide

theorem art18_market_share_exemption_gate_undetermined_witness :
    art18MarketShareExemption.expected .established .undetermined .established .established = .undetermined ∧
    art18MarketShareExemption.expected .established .established .undetermined .established = .undetermined ∧
    art18MarketShareExemption.expected .undetermined .established .established .established = .undetermined ∧
    art18MarketShareExemption.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art18_market_share_exemption_provision_article : art18MarketShareExemption.provision.article = .ordinary 18 := by decide

theorem art19_organizing_or_assisting_prohibition_states :
    art19OrganizingOrAssistingProhibition.expected .established .established .established = .established ∧
    art19OrganizingOrAssistingProhibition.expected .established .negated .negated = .negated ∧
    art19OrganizingOrAssistingProhibition.expected .established .negated .undetermined = .undetermined ∧
    art19OrganizingOrAssistingProhibition.expected .established .established .undetermined = .established := by decide

theorem art19_organizing_or_assisting_prohibition_established_iff (operatorScope : FactStatus) (organizingAgreement : FactStatus) (substantialAssistance : FactStatus) :
    art19OrganizingOrAssistingProhibition.expected operatorScope organizingAgreement substantialAssistance = .established ↔ (operatorScope = .established ∧ (organizingAgreement = .established ∨ substantialAssistance = .established)) := by
  cases operatorScope <;> cases organizingAgreement <;> cases substantialAssistance <;> decide

theorem art19_organizing_or_assisting_prohibition_negated_iff (operatorScope : FactStatus) (organizingAgreement : FactStatus) (substantialAssistance : FactStatus) :
    art19OrganizingOrAssistingProhibition.expected operatorScope organizingAgreement substantialAssistance = .negated ↔ (operatorScope = .established ∧ (organizingAgreement = .negated ∧ substantialAssistance = .negated)) := by
  cases operatorScope <;> cases organizingAgreement <;> cases substantialAssistance <;> decide

theorem art19_organizing_or_assisting_prohibition_gate_undetermined_witness :
    art19OrganizingOrAssistingProhibition.expected .undetermined .established .established = .undetermined := by decide

theorem art19_organizing_or_assisting_prohibition_provision_article : art19OrganizingOrAssistingProhibition.provision.article = .ordinary 19 := by decide

theorem art20_statutory_exemption_grounds_states :
    art20StatutoryExemptionGrounds.expected .established .established .established = .established ∧
    art20StatutoryExemptionGrounds.expected .established .established .negated = .negated ∧
    art20StatutoryExemptionGrounds.expected .established .established .undetermined = .undetermined := by decide

theorem art20_statutory_exemption_grounds_established_iff (proofProvided : FactStatus) (oneOfSevenGrounds : FactStatus) (nonApplicationConsequence : FactStatus) :
    art20StatutoryExemptionGrounds.expected proofProvided oneOfSevenGrounds nonApplicationConsequence = .established ↔ ((proofProvided = .established ∧ oneOfSevenGrounds = .established) ∧ nonApplicationConsequence = .established) := by
  cases proofProvided <;> cases oneOfSevenGrounds <;> cases nonApplicationConsequence <;> decide

theorem art20_statutory_exemption_grounds_negated_iff (proofProvided : FactStatus) (oneOfSevenGrounds : FactStatus) (nonApplicationConsequence : FactStatus) :
    art20StatutoryExemptionGrounds.expected proofProvided oneOfSevenGrounds nonApplicationConsequence = .negated ↔ ((proofProvided = .established ∧ oneOfSevenGrounds = .established) ∧ nonApplicationConsequence = .negated) := by
  cases proofProvided <;> cases oneOfSevenGrounds <;> cases nonApplicationConsequence <;> decide

theorem art20_statutory_exemption_grounds_gate_undetermined_witness :
    art20StatutoryExemptionGrounds.expected .established .undetermined .established = .undetermined ∧
    art20StatutoryExemptionGrounds.expected .undetermined .established .established = .undetermined ∧
    art20StatutoryExemptionGrounds.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art20_statutory_exemption_grounds_provision_article : art20StatutoryExemptionGrounds.provision.article = .ordinary 20 := by decide

theorem art20_additional_proof_duty_states :
    art20AdditionalProofDuty.expected .established .established .established .established = .established ∧
    art20AdditionalProofDuty.expected .established .established .established .negated = .negated ∧
    art20AdditionalProofDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art20_additional_proof_duty_established_iff (firstFiveGrounds : FactStatus) (nonApplicationApplied : FactStatus) (noSevereRestrictionProven : FactStatus) (consumerBenefitProven : FactStatus) :
    art20AdditionalProofDuty.expected firstFiveGrounds nonApplicationApplied noSevereRestrictionProven consumerBenefitProven = .established ↔ ((firstFiveGrounds = .established ∧ nonApplicationApplied = .established) ∧ (noSevereRestrictionProven = .established ∧ consumerBenefitProven = .established)) := by
  cases firstFiveGrounds <;> cases nonApplicationApplied <;> cases noSevereRestrictionProven <;> cases consumerBenefitProven <;> decide

theorem art20_additional_proof_duty_gate_undetermined_witness :
    art20AdditionalProofDuty.expected .undetermined .established .established .established = .undetermined ∧
    art20AdditionalProofDuty.expected .established .undetermined .established .established = .undetermined ∧
    art20AdditionalProofDuty.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art20_additional_proof_duty_provision_article : art20AdditionalProofDuty.provision.article = .ordinary 20 := by decide

theorem art21_association_organization_prohibition_states :
    art21AssociationOrganizationProhibition.expected .established .established .established = .established ∧
    art21AssociationOrganizationProhibition.expected .established .established .negated = .negated ∧
    art21AssociationOrganizationProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art21_association_organization_prohibition_established_iff (associationScope : FactStatus) (chapterProhibitedConduct : FactStatus) (organizationOfOperators : FactStatus) :
    art21AssociationOrganizationProhibition.expected associationScope chapterProhibitedConduct organizationOfOperators = .established ↔ ((associationScope = .established ∧ chapterProhibitedConduct = .established) ∧ organizationOfOperators = .established) := by
  cases associationScope <;> cases chapterProhibitedConduct <;> cases organizationOfOperators <;> decide

theorem art21_association_organization_prohibition_negated_iff (associationScope : FactStatus) (chapterProhibitedConduct : FactStatus) (organizationOfOperators : FactStatus) :
    art21AssociationOrganizationProhibition.expected associationScope chapterProhibitedConduct organizationOfOperators = .negated ↔ ((associationScope = .established ∧ chapterProhibitedConduct = .established) ∧ organizationOfOperators = .negated) := by
  cases associationScope <;> cases chapterProhibitedConduct <;> cases organizationOfOperators <;> decide

theorem art21_association_organization_prohibition_gate_undetermined_witness :
    art21AssociationOrganizationProhibition.expected .undetermined .established .established = .undetermined ∧
    art21AssociationOrganizationProhibition.expected .established .undetermined .established = .undetermined ∧
    art21AssociationOrganizationProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art21_association_organization_prohibition_provision_article : art21AssociationOrganizationProhibition.provision.article = .ordinary 21 := by decide

end CnLaw.Semantics.Economic.MarketRegulation.GeneralProvisionsAndMonopolyAgreements
