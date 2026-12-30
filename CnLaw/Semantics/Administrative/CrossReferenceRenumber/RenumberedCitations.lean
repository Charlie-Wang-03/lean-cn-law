import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《治安管理处罚法》2025 年修订后的条号错位援引

《中华人民共和国治安管理处罚法》2025 年修订，2026-01-01 施行，条文由 119 条
重排为 144 条。现行有效的《军事设施保护法》（2021-08-01）、《拘留所条例》
（2012-04-01）与《旅馆业治安管理办法》（2022-05-01）中按条号转致的条款，
仍指向 2012 年修正、2013-01-01 施行版的旧条号；新法同号条文已换成无关内容。

本模块只核对「被援引条号在新版中是否仍承载原转致主题」这一事实：
不判断个案应适用哪一版，不认定立法瑕疵的性质，也不推定转致在新版下应落到哪一条。
转致目标及其是否存在实质范围变动由复核者结合体系解释确认。

固定语料：`lexifina/china-law@8cfb75cf`。金额与条号均为整数。
-/

namespace CnLaw.Semantics.CrossReferenceRenumber
open CnLaw

/-! ## 一、被援引法律的版别身份 -/

/-- 2012 年修正（2013-01-01 施行）版与 2025 年修订（2026-01-01 施行）版。此类型即版别身份，由下面的版别家族登记。 -/
inductive SecurityEdition where
  | v2013
  | v2025
  deriving DecidableEq, Repr

@[legal_edition_family] def securityFamily : Edition.Family SecurityEdition :=
  let r13 : Edition.Reference := ⟨"cn_04_046", "2013-01-01"⟩
  let r25 : Edition.Reference := ⟨"cn_04_046", "2026-01-01"⟩
  ⟨"cn_04_046",
   [(.v2013, ⟨r13, "中华人民共和国治安管理处罚法"⟩),
    (.v2025, ⟨r25, "中华人民共和国治安管理处罚法"⟩)],
   by decide, by decide, by decide, by decide, []⟩

/-! ## 二、旧条号承载的主题（2012 年修正、2013-01-01 施行版） -/

@[legal_model] def oldArt21Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2013 21 "1"
       "违反治安管理行为人有下列情形之一，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚：（一）已满十四周岁不满十六周岁的；（二）已满十六周岁不满十八周岁，初次违反治安管理的；（三）七十周岁以上的；（四）怀孕或者哺乳自己不满一周岁婴儿的。"
     methods := [.literal]
     conclusion := "该款列举四类不执行行政拘留的情形。"
     scopeNote := "只记录该款规范的主题，不判断具体主体是否符合。"
     externalFacts := ["年龄、是否初次违反、怀孕或哺乳事实。"] },
   fun topic => topic == "拘留不执行"⟩

@[legal_model] def oldArt23Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2013 23 "1"
       "有下列行为之一的，处警告或者二百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处五百元以下罚款：（一）扰乱机关、团体、企业、事业单位秩序，致使工作、生产、营业、医疗、教学、科研不能正常进行，尚未造成严重损失的；（二）扰乱车站、港口、码头、机场、商场、公园、展览馆或者其他公共场所秩序的；（三）扰乱公共汽车、电车、火车、船舶、航空器或者其他公共交通工具上的秩序的；（四）非法拦截或者强登、扒乘机动车、船舶、航空器以及其他交通工具，影响交通工具正常行驶的；（五）破坏依法进行的选举秩序的。"
     methods := [.literal]
     conclusion := "该款列举五类扰乱单位、公共场所、公共交通工具秩序等行为。"
     scopeNote := "只记录该款规范的主题，不判断具体行为是否落入列举。"
     externalFacts := ["具体行为类型与情节认定。"] },
   fun topic => topic == "扰乱秩序"⟩

@[legal_model] def oldArt28Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2013 28 "1"
       "违反国家规定，故意干扰无线电业务正常进行的，或者对正常运行的无线电台（站）产生有害干扰，经有关主管部门指出后，拒不采取有效措施消除的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留。"
     methods := [.literal]
     conclusion := "该条只规范干扰无线电业务与拒不消除有害干扰。"
     scopeNote := "只记录该条规范的主题，不评价技术认定。"
     externalFacts := ["是否属于无线电干扰及拒不消除的事实。"] },
   fun topic => topic == "无线电干扰"⟩

@[legal_model] def oldArt33Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2013 33 "1"
       "有下列行为之一的，处十日以上十五日以下拘留：（一）盗窃、损毁油气管道设施、电力电信设施、广播电视设施、水利防汛工程设施或者水文监测、测量、气象测报、环境监测、地质监测、地震监测等公共设施的；（二）移动、损毁国家边境的界碑、界桩以及其他边境标志、边境设施或者领土、领海标志设施的；（三）非法进行影响国（边）界线走向的活动或者修建有碍国（边）境管理的设施的。"
     methods := [.literal]
     conclusion := "该条规范损毁公共设施、边境标志与影响国（边）界线走向三类行为。"
     scopeNote := "只记录该条规范的主题，不判断设施性质与损害程度。"
     externalFacts := ["设施是否属于本项列举范围、损害事实。"] },
   fun topic => topic == "公共设施"⟩

@[legal_model] def oldArt102Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2013 102 "1"
       "被处罚人对治安管理处罚决定不服的，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "该条为对处罚决定不服的救济条款。"
     scopeNote := "只记录该条规范的主题，不判断期限与管辖。"
     externalFacts := ["是否存在处罚决定及当事人是否不服。"] },
   fun topic => topic == "救济途径"⟩

/-! ## 三、新法同号条文的实际主题（2025 年修订、2026-01-01 施行版） -/

@[legal_model] def newArt21Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 21 "1"
       "违反治安管理行为人自愿向公安机关如实陈述自己的违法行为，承认违法事实，愿意接受处罚的，可以依法从宽处理。"
     methods := [.literal]
     conclusion := "该条规定自愿如实陈述并愿意接受处罚时的从宽处理，不涉及拘留执行豁免。"
     scopeNote := "只记录该条规范的主题。"
     externalFacts := ["是否自愿如实陈述、承认事实并愿意接受处罚。"] },
   fun topic => topic == "从宽处理"⟩

@[legal_model] def newArt23Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 23 "1"
       "违反治安管理行为人有下列情形之一，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚：（一）已满十四周岁不满十六周岁的；（二）已满十六周岁不满十八周岁，初次违反治安管理的；（三）七十周岁以上的；（四）怀孕或者哺乳自己不满一周岁婴儿的。"
     supporting := [⟨.fromFamily securityFamily .v2025 23 "2"
       "前款第一项、第二项、第三项规定的行为人违反治安管理情节严重、影响恶劣的，或者第一项、第三项规定的行为人在一年以内二次以上违反治安管理的，不受前款规定的限制。",
       .relatedProvision,
       "2025 年修订版第 23 条新增第 2 款实质例外：第（一）（二）（三）项情节严重、影响恶劣，或第（一）（三）项一年内二次以上违反治安管理的，不再适用不执行行政拘留；评估《拘留所条例》第 12 条能否直接改指新第 23 条时须核查该实质变动。"⟩]
     methods := [.literal, .systematic]
     conclusion := "该条第 1 款列举四类不执行行政拘留的情形（承接旧第 21 条主题），但新增第 2 款在情节严重或一年内二次以上违法情形下缩限了豁免范围，并不与旧第 21 条规范等效。"
     scopeNote := "只记录该条承载的拘留不执行主题并提示第 2 款实质例外，不替代法学复核判断转致边界。"
     externalFacts := ["年龄、是否初次违反、怀孕或哺乳事实，以及是否情节严重、影响恶劣或一年以内二次以上违反治安管理。"] },
   fun topic => topic == "拘留不执行"⟩

@[legal_model] def newArt26Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 26 "1"
       "有下列行为之一的，处警告或者五百元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款：（一）扰乱机关、团体、企业、事业单位秩序，致使工作、生产、营业、医疗、教学、科研不能正常进行，尚未造成严重损失的；（二）扰乱车站、港口、码头、机场、商场、公园、展览馆或者其他公共场所秩序的；（三）扰乱公共汽车、电车、城市轨道交通车辆、火车、船舶、航空器或者其他公共交通工具上的秩序的；（四）非法拦截或者强登、扒乘机动车、船舶、航空器以及其他交通工具，影响交通工具正常行驶的；（五）破坏依法进行的选举秩序的。"
     methods := [.literal]
     conclusion := "该款承接旧第 23 条的扰乱秩序主题，并提高罚款上限、增列城市轨道交通车辆。"
     scopeNote := "只记录该款规范的主题。"
     externalFacts := ["具体行为类型与情节认定。"] },
   fun topic => topic == "扰乱秩序"⟩

@[legal_model] def newArt28Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 28 "1"
       "有下列行为之一，扰乱体育、文化等大型群众性活动秩序的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款：（一）强行进入场内的；（二）违反规定，在场内燃放烟花爆竹或者其他物品的；（三）展示侮辱性标语、条幅等物品的；（四）围攻裁判员、运动员或者其他工作人员的；（五）向场内投掷杂物，不听制止的；（六）扰乱大型群众性活动秩序的其他行为。"
     methods := [.literal]
     conclusion := "该条第 1 款规范大型群众性活动秩序，不涉及无线电干扰。"
     scopeNote := "只记录该款规范的主题。"
     externalFacts := ["活动是否属于大型群众性活动、行为事实。"] },
   fun topic => topic == "大型活动秩序"⟩

@[legal_model] def newArt32Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 32 "1"
       "违反国家规定，有下列行为之一的，处五日以上十日以下拘留；情节严重的，处十日以上十五日以下拘留：（一）故意干扰无线电业务正常进行的；（二）对正常运行的无线电台（站）产生有害干扰，经有关主管部门指出后，拒不采取有效措施消除的；（三）未经批准设置无线电广播电台、通信基站等无线电台（站）的，或者非法使用、占用无线电频率，从事违法活动的。"
     methods := [.literal]
     conclusion := "该条承接旧第 28 条的无线电干扰主题，并增列擅自设台与非法占用频率。"
     scopeNote := "只记录该条规范的主题。"
     externalFacts := ["是否属于无线电干扰及拒不消除的事实。"] },
   fun topic => topic == "无线电干扰"⟩

@[legal_model] def newArt33Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 33 "1"
       "有下列行为之一，造成危害的，处五日以下拘留；情节较重的，处五日以上十五日以下拘留：（一）违反国家规定，侵入计算机信息系统或者采用其他技术手段，获取计算机信息系统中存储、处理或者传输的数据，或者对计算机信息系统实施非法控制的；（二）违反国家规定，对计算机信息系统功能进行删除、修改、增加、干扰的；（三）违反国家规定，对计算机信息系统中存储、处理、传输的数据和应用程序进行删除、修改、增加的；（四）故意制作、传播计算机病毒等破坏性程序的；（五）提供专门用于侵入、非法控制计算机信息系统的程序、工具，或者明知他人实施侵入、非法控制计算机信息系统的违法犯罪行为而为其提供程序、工具的。"
     methods := [.literal]
     conclusion := "该条规范侵入计算机信息系统等危害网络安全行为，不涉及公共设施损毁。"
     scopeNote := "只记录该条规范的主题。"
     externalFacts := ["是否侵入系统、是否造成危害。"] },
   fun topic => topic == "网络安全"⟩

@[legal_model] def newArt39Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 39 "1"
       "有下列行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留：（一）盗窃、损毁油气管道设施、电力电信设施、广播电视设施、水利工程设施、公共供水设施、公路及附属设施或者水文监测、测量、气象测报、生态环境监测、地质监测、地震监测等公共设施，危及公共安全的；（二）移动、损毁国家边境的界碑、界桩以及其他边境标志、边境设施或者领土、领海基点标志设施的；（三）非法进行影响国（边）界线走向的活动或者修建有碍国（边）境管理的设施的。"
     methods := [.literal]
     conclusion := "该条承接旧第 33 条的公共设施保护主题，并增列公共供水设施与公路及附属设施。"
     scopeNote := "只记录该条规范的主题。"
     externalFacts := ["设施是否属于本项列举范围、损害事实。"] },
   fun topic => topic == "公共设施"⟩

@[legal_model] def newArt102Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 102 "1"
       "为了查明案件事实，确定违反治安管理行为人、被侵害人的某些特征、伤害情况或者生理状态，需要对其人身进行检查，提取或者采集肖像、指纹信息和血液、尿液等生物样本的，经公安机关办案部门负责人批准后进行。对已经提取、采集的信息或者样本，不得重复提取、采集。提取或者采集被侵害人的信息或者样本，应当征得被侵害人或者其监护人同意。"
     methods := [.literal]
     conclusion := "该条规定人身检查与生物样本采集，不涉及对处罚决定的救济。"
     scopeNote := "只记录该条规范的主题。"
     externalFacts := ["是否属于查明案件事实所需的人身检查或样本采集。"] },
   fun topic => topic == "人身检查"⟩

@[legal_model] def newArt121Topic : LegalModel (String → Bool) :=
  ⟨{ source := .fromFamily securityFamily .v2025 121 "1"
       "被处罚人、被侵害人对公安机关依照本法规定作出的治安管理处罚决定，作出的收缴、追缴决定，或者采取的有关限制性、禁止性措施等不服的，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal]
     conclusion := "该条承接旧第 102 条的救济主题，并把可诉对象扩至收缴、追缴与限制性、禁止性措施。"
     scopeNote := "只记录该条规范的主题。"
     externalFacts := ["是否存在相应决定或措施及当事人是否不服。"] },
   fun topic => topic == "救济途径"⟩

/-! ## 四、同号条文主题对照 -/

/-- 第 23 号：旧版为扰乱秩序，新版改为拘留不执行；扰乱秩序移至第 26 条。 -/
theorem art23_renumbered :
    oldArt23Topic.expected "扰乱秩序" = true ∧
    newArt23Topic.expected "扰乱秩序" = false ∧
    newArt23Topic.expected "拘留不执行" = true ∧
    newArt26Topic.expected "扰乱秩序" = true := by
  decide

/-- 第 28 号：旧版为无线电干扰，新版改为大型活动秩序；无线电干扰移至第 32 条。 -/
theorem art28_renumbered :
    oldArt28Topic.expected "无线电干扰" = true ∧
    newArt28Topic.expected "无线电干扰" = false ∧
    newArt28Topic.expected "大型活动秩序" = true ∧
    newArt32Topic.expected "无线电干扰" = true := by
  decide

/-- 第 33 号：旧版为公共设施，新版改为网络安全；公共设施移至第 39 条。 -/
theorem art33_renumbered :
    oldArt33Topic.expected "公共设施" = true ∧
    newArt33Topic.expected "公共设施" = false ∧
    newArt33Topic.expected "网络安全" = true ∧
    newArt39Topic.expected "公共设施" = true := by
  decide

/-- 第 21 号：旧版为拘留不执行，新版改为从宽处理；拘留不执行移至第 23 条（且新增第 2 款实质例外）。 -/
theorem art21_renumbered :
    oldArt21Topic.expected "拘留不执行" = true ∧
    newArt21Topic.expected "拘留不执行" = false ∧
    newArt21Topic.expected "从宽处理" = true ∧
    newArt23Topic.expected "拘留不执行" = true := by
  decide

/-- 第 102 号：旧版为救济途径，新版改为人身检查；救济途径移至第 121 条。 -/
theorem art102_renumbered :
    oldArt102Topic.expected "救济途径" = true ∧
    newArt102Topic.expected "救济途径" = false ∧
    newArt102Topic.expected "人身检查" = true ∧
    newArt121Topic.expected "救济途径" = true := by
  decide

/-! ## 五、援引方：按旧条号转致的现行条款

每处援引只记录「它按哪一号转致、指望该号承载什么主题」。援引方本身只有一个版别，
不随被援引法律的版本变化，因此模型值不带版别参数；版别比较放在下面的纯对照函数里。 -/

/-- 《军事设施保护法》第 60 条：援引第二十三条，所指为扰乱军事禁区等秩序的处罚。 -/
@[legal_model] def militaryArt60 : LegalModel String :=
  ⟨{ source := ⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 60, "1"⟩,
       "有下列行为之一的，适用《中华人民共和国治安管理处罚法》第二十三条的处罚规定：（一）非法进入军事禁区、军事管理区或者驾驶、操控航空器在陆地、水域军事禁区上空低空飞行，不听制止的；（二）在军事禁区外围安全控制范围内，或者在没有划入军事禁区、军事管理区的军事设施一定距离内，进行危害军事设施安全和使用效能的活动，不听制止的；（三）在军用机场净空保护区域内，进行影响飞行安全和机场助航设施使用效能的活动，不听制止的；（四）对军事禁区、军事管理区非法进行摄影、摄像、录音、勘察、测量、定位、描绘和记述，不听制止的；（五）其他扰乱军事禁区、军事管理区管理秩序和危害军事设施安全的行为，情节轻微，尚不够刑事处罚的。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条列举的行为属扰乱管理秩序类，所援引的第二十三条应指该类处罚条款。"
     scopeNote := "只核对援引条号在所指版本中承载的主题，不判断个案适用与处罚幅度。"
     externalFacts := ["行为是否落入本条第（一）至（五）项。"] },
   "扰乱秩序"⟩

/-- 《军事设施保护法》第 61 条：援引第二十八条，所指为无线电干扰处罚。 -/
@[legal_model] def militaryArt61 : LegalModel String :=
  ⟨{ source := ⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 61, "1"⟩,
       "违反国家规定，故意干扰军用无线电设施正常工作的，或者对军用无线电设施产生有害干扰，拒不按照有关主管部门的要求改正的，依照《中华人民共和国治安管理处罚法》第二十八条的规定处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条针对军用无线电设施干扰，所援引的第二十八条应指无线电干扰处罚条款。"
     scopeNote := "只核对援引条号在所指版本中承载的主题，不判断个案适用与处罚幅度。"
     externalFacts := ["是否属于干扰军用无线电设施且拒不改正。"] },
   "无线电干扰"⟩

/-- 《军事设施保护法》第 62 条：援引第三十三条，所指为损毁公共设施处罚。 -/
@[legal_model] def militaryArt62 : LegalModel String :=
  ⟨{ source := ⟨⟨.registered "cn_04_016", "2021-08-01", ArticleId.ordinary 62, "1"⟩,
       "毁坏边防、海防管控设施以及军事禁区、军事管理区的围墙、铁丝网、界线标志或者其他军事设施的，依照《中华人民共和国治安管理处罚法》第三十三条的规定处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条针对毁坏边防、海防管控设施等，所援引的第三十三条应指损毁公共设施处罚条款。"
     scopeNote := "只核对援引条号在所指版本中承载的主题，不判断个案适用与处罚幅度。"
     externalFacts := ["是否毁坏本条规定所列设施。"] },
   "公共设施"⟩

/-- 《拘留所条例》第 12 条：援引第二十一条，所指为不执行行政拘留的情形。 -/
@[legal_model] def detentionCenterArt12 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/拘留所条例" "拘留所条例", "2012-04-01", ArticleId.ordinary 12, "1"⟩,
       "拘留所发现被拘留人可能被错误拘留的，应当通知拘留决定机关，拘留决定机关应当在24小时内作出处理决定；对依照《中华人民共和国治安管理处罚法》第二十一条的规定不应当被执行拘留的，拘留所不予收拘，并通知拘留决定机关。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条针对不予收拘，所援引的第二十一条应指不执行行政拘留的情形。"
     scopeNote := "只核对援引条号在所指版本中承载的主题，不判断个案是否应收拘。"
     externalFacts := ["是否属于不应当被执行拘留的情形。"] },
   "拘留不执行"⟩

/-- 《旅馆业治安管理办法》第 18 条：援引第一百零二条，所指为对处罚决定的救济。 -/
@[legal_model] def hotelArt18 : LegalModel String :=
  ⟨{ source := ⟨⟨.pending "行政法规/旅馆业治安管理办法" "旅馆业治安管理办法", "2022-05-01", ArticleId.ordinary 18, "1"⟩,
       "当事人对公安机关的行政处罚决定不服的，按照《中华人民共和国治安管理处罚法》第一百零二条的规定办理。"⟩
     methods := [.literal, .systematic]
     conclusion := "本条针对对处罚决定不服的救济，所援引的第一百零二条应指救济途径条款。"
     scopeNote := "只核对援引条号在所指版本中承载的主题，不判断具体救济期限与管辖。"
     externalFacts := ["是否存在处罚决定及当事人是否不服。"] },
   "救济途径"⟩

/-- 该版该号是否承载给定主题。只做查表，不引入新的法律判断。 -/
@[legal_auxiliary "把已建模的各版条号主题按版别与条号查表，供错位对照使用"]
def carriesTopic (edition : SecurityEdition) (article : Nat) (topic : String) : Bool :=
  match edition, article with
  | .v2013, 21 => oldArt21Topic.expected topic
  | .v2013, 23 => oldArt23Topic.expected topic
  | .v2013, 28 => oldArt28Topic.expected topic
  | .v2013, 33 => oldArt33Topic.expected topic
  | .v2013, 102 => oldArt102Topic.expected topic
  | .v2025, 21 => newArt21Topic.expected topic
  | .v2025, 23 => newArt23Topic.expected topic
  | .v2025, 26 => newArt26Topic.expected topic
  | .v2025, 28 => newArt28Topic.expected topic
  | .v2025, 32 => newArt32Topic.expected topic
  | .v2025, 33 => newArt33Topic.expected topic
  | .v2025, 39 => newArt39Topic.expected topic
  | .v2025, 102 => newArt102Topic.expected topic
  | .v2025, 121 => newArt121Topic.expected topic
  | _, _ => false

/-! ## 六、错位结论：同一转致文本在新版下指向无关条文 -/

theorem militaryArt60_stale :
    carriesTopic .v2013 23 militaryArt60.expected = true ∧
    carriesTopic .v2025 23 militaryArt60.expected = false := by
  decide

theorem militaryArt61_stale :
    carriesTopic .v2013 28 militaryArt61.expected = true ∧
    carriesTopic .v2025 28 militaryArt61.expected = false := by
  decide

theorem militaryArt62_stale :
    carriesTopic .v2013 33 militaryArt62.expected = true ∧
    carriesTopic .v2025 33 militaryArt62.expected = false := by
  decide

theorem detentionCenterArt12_stale :
    carriesTopic .v2013 21 detentionCenterArt12.expected = true ∧
    carriesTopic .v2025 21 detentionCenterArt12.expected = false := by
  decide

theorem hotelArt18_stale :
    carriesTopic .v2013 102 hotelArt18.expected = true ∧
    carriesTopic .v2025 102 hotelArt18.expected = false := by
  decide

/-- 五处援引在同一版本判断下同向失效：旧版全部成立，新版全部落空。 -/
theorem all_five_stale :
    carriesTopic .v2013 23 militaryArt60.expected = true ∧
    carriesTopic .v2013 28 militaryArt61.expected = true ∧
    carriesTopic .v2013 33 militaryArt62.expected = true ∧
    carriesTopic .v2013 21 detentionCenterArt12.expected = true ∧
    carriesTopic .v2013 102 hotelArt18.expected = true ∧
    carriesTopic .v2025 23 militaryArt60.expected = false ∧
    carriesTopic .v2025 28 militaryArt61.expected = false ∧
    carriesTopic .v2025 33 militaryArt62.expected = false ∧
    carriesTopic .v2025 21 detentionCenterArt12.expected = false ∧
    carriesTopic .v2025 102 hotelArt18.expected = false := by
  decide

/-- 相反方向：若把「同号即同内容」当作默认，则每一处援引都会得出相反结论。 -/
theorem same_number_alone_is_unsound :
    (oldArt23Topic.expected "扰乱秩序" = newArt23Topic.expected "扰乱秩序") = false ∧
    (oldArt28Topic.expected "无线电干扰" = newArt28Topic.expected "无线电干扰") = false ∧
    (oldArt33Topic.expected "公共设施" = newArt33Topic.expected "公共设施") = false ∧
    (oldArt21Topic.expected "拘留不执行" = newArt21Topic.expected "拘留不执行") = false ∧
    (oldArt102Topic.expected "救济途径" = newArt102Topic.expected "救济途径") = false := by
  decide

/-! ## 七、负向对照：判定确实随主题变化，不是恒真或恒假 -/

example : oldArt23Topic.expected "扰乱秩序" ≠ oldArt23Topic.expected "无线电干扰" := by decide
example : oldArt28Topic.expected "无线电干扰" ≠ oldArt28Topic.expected "公共设施" := by decide
example : oldArt33Topic.expected "公共设施" ≠ oldArt33Topic.expected "扰乱秩序" := by decide
example : oldArt21Topic.expected "拘留不执行" ≠ oldArt21Topic.expected "救济途径" := by decide
example : oldArt102Topic.expected "救济途径" ≠ oldArt102Topic.expected "拘留不执行" := by decide
example : carriesTopic .v2013 23 militaryArt60.expected ≠
    carriesTopic .v2025 23 militaryArt60.expected := by decide
example : carriesTopic .v2013 102 hotelArt18.expected ≠
    carriesTopic .v2025 102 hotelArt18.expected := by decide

end CnLaw.Semantics.CrossReferenceRenumber
