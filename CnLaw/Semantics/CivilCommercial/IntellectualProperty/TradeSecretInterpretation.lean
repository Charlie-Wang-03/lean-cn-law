import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 最高人民法院商业秘密民事案件司法解释（法释〔2020〕7号）

《最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定》
（法释〔2020〕7号，2020-09-10公布，2020-09-12施行，共29条，现行有效）。
公开镜像固定版本：
https://github.com/lexifina/china-law/blob/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f/司法解释/最高人民法院/最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定/

本文件按专题合批建模：
1. 商业秘密信息类型、非公知性、商业价值与保密措施（第1—7条），含客户信息边界与
   公开信息衍生新信息、第6条七类保密措施；
2. 不正当获取、使用、保密义务、员工范围、实质相同、反向工程抗辩及许可合同原告资格
   （第8—14、16—18、26—28条）；
3. 行为保全、诉讼保密、刑事证据调取、刑事生效裁判赔偿依据、账簿提供与中止审理
   （第15、19—25条）；
4. 司法解释援引旧版《反不正当竞争法》条/款的现行位置核对（第1、3、5、7、11、13、20条）。
   该核对仅检验现行2025年修订版（2025-10-15施行）的条/款计数，不判断司法解释实质规则
   是否失效，不作为缺陷入库，待法学复核。

所有法源使用待登记键 `spc-trade-secret-interp-2020`，因司法解释尚无全国法律骨架编号，
不创建 `data/semantic_coverage/*.json`；待接入骨架后补登。
本文件不复制现行《反不正当竞争法》第39条证明责任模型（见
`CnLaw/Semantics/CivilCommercial/IntellectualProperty/TradeSecretBurdens.lean`），
其跨法衔接需独立 Norm/法学复核。
模型使用三值 `FactStatus` 保留未定事实；开放用语、裁量因素与利益衡量不由模型自行确定化。
-/

namespace CnLaw.Semantics.TradeSecretInterpretation

open CnLaw CnLaw.Organization

/-! ## 一、逐条原文锚点（2020-09-12施行文本） -/

@[legal_source] def art1p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (1 : ArticleId), "1"⟩
  quotation := "与技术有关的结构、原料、组分、配方、材料、样品、样式、植物新品种繁殖材料、工艺、方法或其步骤、算法、数据、计算机程序及其有关文档等信息，人民法院可以认定构成反不正当竞争法第九条第四款所称的技术信息。"

@[legal_source] def art1p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (1 : ArticleId), "2"⟩
  quotation := "与经营活动有关的创意、管理、销售、财务、计划、样本、招投标材料、客户信息、数据等信息，人民法院可以认定构成反不正当竞争法第九条第四款所称的经营信息。"

@[legal_source] def art1p3 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (1 : ArticleId), "3"⟩
  quotation := "前款所称的客户信息，包括客户的名称、地址、联系方式以及交易习惯、意向、内容等信息。"

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (2 : ArticleId), "1"⟩
  quotation := "当事人仅以与特定客户保持长期稳定交易关系为由，主张该特定客户属于商业秘密的，人民法院不予支持。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (2 : ArticleId), "2"⟩
  quotation := "客户基于对员工个人的信赖而与该员工所在单位进行交易，该员工离职后，能够证明客户自愿选择与该员工或者该员工所在的新单位进行交易的，人民法院应当认定该员工没有采用不正当手段获取权利人的商业秘密。"

@[legal_source] def art3 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (3 : ArticleId), "1"⟩
  quotation := "权利人请求保护的信息在被诉侵权行为发生时不为所属领域的相关人员普遍知悉和容易获得的，人民法院应当认定为反不正当竞争法第九条第四款所称的不为公众所知悉。"

@[legal_source] def art4p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (4 : ArticleId), "1"⟩
  quotation := "具有下列情形之一的，人民法院可以认定有关信息为公众所知悉：\n（一）该信息在所属领域属于一般常识或者行业惯例的；\n（二）该信息仅涉及产品的尺寸、结构、材料、部件的简单组合等内容，所属领域的相关人员通过观察上市产品即可直接获得的；\n（三）该信息已经在公开出版物或者其他媒体上公开披露的；\n（四）该信息已通过公开的报告会、展览等方式公开的；\n（五）所属领域的相关人员从其他公开渠道可以获得该信息的。"

@[legal_source] def art4p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (4 : ArticleId), "2"⟩
  quotation := "将为公众所知悉的信息进行整理、改进、加工后形成的新信息，符合本规定第三条规定的，应当认定该新信息不为公众所知悉。"

@[legal_source] def art5p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (5 : ArticleId), "1"⟩
  quotation := "权利人为防止商业秘密泄露，在被诉侵权行为发生以前所采取的合理保密措施，人民法院应当认定为反不正当竞争法第九条第四款所称的相应保密措施。"

@[legal_source] def art5p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (5 : ArticleId), "2"⟩
  quotation := "人民法院应当根据商业秘密及其载体的性质、商业秘密的商业价值、保密措施的可识别程度、保密措施与商业秘密的对应程度以及权利人的保密意愿等因素，认定权利人是否采取了相应保密措施。"

@[legal_source] def art6 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (6 : ArticleId), "1"⟩
  quotation := "具有下列情形之一，在正常情况下足以防止商业秘密泄露的，人民法院应当认定权利人采取了相应保密措施：\n（一）签订保密协议或者在合同中约定保密义务的；\n（二）通过章程、培训、规章制度、书面告知等方式，对能够接触、获取商业秘密的员工、前员工、供应商、客户、来访者等提出保密要求的；\n（三）对涉密的厂房、车间等生产经营场所限制来访者或者进行区分管理的；\n（四）以标记、分类、隔离、加密、封存、限制能够接触或者获取的人员范围等方式，对商业秘密及其载体进行区分和管理的；\n（五）对能够接触、获取商业秘密的计算机设备、电子设备、网络设备、存储设备、软件等，采取禁止或者限制使用、访问、存储、复制等措施的；\n（六）要求离职员工登记、返还、清除、销毁其接触或者获取的商业秘密及其载体，继续承担保密义务的；\n（七）采取其他合理保密措施的。"

@[legal_source] def art7p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (7 : ArticleId), "1"⟩
  quotation := "权利人请求保护的信息因不为公众所知悉而具有现实的或者潜在的商业价值的，人民法院经审查可以认定为反不正当竞争法第九条第四款所称的具有商业价值。"

@[legal_source] def art7p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (7 : ArticleId), "2"⟩
  quotation := "生产经营活动中形成的阶段性成果符合前款规定的，人民法院经审查可以认定该成果具有商业价值。"

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (8 : ArticleId), "1"⟩
  quotation := "被诉侵权人以违反法律规定或者公认的商业道德的方式获取权利人的商业秘密的，人民法院应当认定属于反不正当竞争法第九条第一款所称的以其他不正当手段获取权利人的商业秘密。"

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (9 : ArticleId), "1"⟩
  quotation := "被诉侵权人在生产经营活动中直接使用商业秘密，或者对商业秘密进行修改、改进后使用，或者根据商业秘密调整、优化、改进有关生产经营活动的，人民法院应当认定属于反不正当竞争法第九条所称的使用商业秘密。"

@[legal_source] def art10p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (10 : ArticleId), "1"⟩
  quotation := "当事人根据法律规定或者合同约定所承担的保密义务，人民法院应当认定属于反不正当竞争法第九条第一款所称的保密义务。"

@[legal_source] def art10p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (10 : ArticleId), "2"⟩
  quotation := "当事人未在合同中约定保密义务，但根据诚信原则以及合同的性质、目的、缔约过程、交易习惯等，被诉侵权人知道或者应当知道其获取的信息属于权利人的商业秘密的，人民法院应当认定被诉侵权人对其获取的商业秘密承担保密义务。"

@[legal_source] def art11 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (11 : ArticleId), "1"⟩
  quotation := "法人、非法人组织的经营、管理人员以及具有劳动关系的其他人员，人民法院可以认定为反不正当竞争法第九条第三款所称的员工、前员工。"

@[legal_source] def art12 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (12 : ArticleId), "1"⟩
  quotation := "人民法院认定员工、前员工是否有渠道或者机会获取权利人的商业秘密，可以考虑与其有关的下列因素：\n（一）职务、职责、权限；\n（二）承担的本职工作或者单位分配的任务；\n（三）参与和商业秘密有关的生产经营活动的具体情形；\n（四）是否保管、使用、存储、复制、控制或者以其他方式接触、获取商业秘密及其载体；\n（五）需要考虑的其他因素。"

@[legal_source] def art13p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (13 : ArticleId), "1"⟩
  quotation := "被诉侵权信息与商业秘密不存在实质性区别的，人民法院可以认定被诉侵权信息与商业秘密构成反不正当竞争法第三十二条第二款所称的实质上相同。"

@[legal_source] def art13p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (13 : ArticleId), "2"⟩
  quotation := "人民法院认定是否构成前款所称的实质上相同，可以考虑下列因素：\n（一）被诉侵权信息与商业秘密的异同程度；\n（二）所属领域的相关人员在被诉侵权行为发生时是否容易想到被诉侵权信息与商业秘密的区别；\n（三）被诉侵权信息与商业秘密的用途、使用方式、目的、效果等是否具有实质性差异；\n（四）公有领域中与商业秘密相关信息的情况；\n（五）需要考虑的其他因素。"

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (14 : ArticleId), "1"⟩
  quotation := "通过自行开发研制或者反向工程获得被诉侵权信息的，人民法院应当认定不属于反不正当竞争法第九条规定的侵犯商业秘密行为。"

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (14 : ArticleId), "2"⟩
  quotation := "前款所称的反向工程，是指通过技术手段对从公开渠道取得的产品进行拆卸、测绘、分析等而获得该产品的有关技术信息。"

@[legal_source] def art14p3 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (14 : ArticleId), "3"⟩
  quotation := "被诉侵权人以不正当手段获取权利人的商业秘密后，又以反向工程为由主张未侵犯商业秘密的，人民法院不予支持。"

@[legal_source] def art15p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (15 : ArticleId), "1"⟩
  quotation := "被申请人试图或者已经以不正当手段获取、披露、使用或者允许他人使用权利人所主张的商业秘密，不采取行为保全措施会使判决难以执行或者造成当事人其他损害，或者将会使权利人的合法权益受到难以弥补的损害的，人民法院可以依法裁定采取行为保全措施。"

@[legal_source] def art15p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (15 : ArticleId), "2"⟩
  quotation := "前款规定的情形属于民事诉讼法第一百条、第一百零一条所称情况紧急的，人民法院应当在四十八小时内作出裁定。"

@[legal_source] def art16 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (16 : ArticleId), "1"⟩
  quotation := "经营者以外的其他自然人、法人和非法人组织侵犯商业秘密，权利人依据反不正当竞争法第十七条的规定主张侵权人应当承担的民事责任的，人民法院应予支持。"

@[legal_source] def art17p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (17 : ArticleId), "1"⟩
  quotation := "人民法院对于侵犯商业秘密行为判决停止侵害的民事责任时，停止侵害的时间一般应当持续到该商业秘密已为公众所知悉时为止。"

@[legal_source] def art17p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (17 : ArticleId), "2"⟩
  quotation := "依照前款规定判决停止侵害的时间明显不合理的，人民法院可以在依法保护权利人的商业秘密竞争优势的情况下，判决侵权人在一定期限或者范围内停止使用该商业秘密。"

@[legal_source] def art18 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (18 : ArticleId), "1"⟩
  quotation := "权利人请求判决侵权人返还或者销毁商业秘密载体，清除其控制的商业秘密信息的，人民法院一般应予支持。"

@[legal_source] def art19p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (19 : ArticleId), "1"⟩
  quotation := "因侵权行为导致商业秘密为公众所知悉的，人民法院依法确定赔偿数额时，可以考虑商业秘密的商业价值。"

@[legal_source] def art19p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (19 : ArticleId), "2"⟩
  quotation := "人民法院认定前款所称的商业价值，应当考虑研究开发成本、实施该项商业秘密的收益、可得利益、可保持竞争优势的时间等因素。"

@[legal_source] def art20p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (20 : ArticleId), "1"⟩
  quotation := "权利人请求参照商业秘密许可使用费确定因被侵权所受到的实际损失的，人民法院可以根据许可的性质、内容、实际履行情况以及侵权行为的性质、情节、后果等因素确定。"

@[legal_source] def art20p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (20 : ArticleId), "2"⟩
  quotation := "人民法院依照反不正当竞争法第十七条第四款确定赔偿数额的，可以考虑商业秘密的性质、商业价值、研究开发成本、创新程度、能带来的竞争优势以及侵权人的主观过错、侵权行为的性质、情节、后果等因素。"

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (21 : ArticleId), "1"⟩
  quotation := "对于涉及当事人或者案外人的商业秘密的证据、材料，当事人或者案外人书面申请人民法院采取保密措施的，人民法院应当在保全、证据交换、质证、委托鉴定、询问、庭审等诉讼活动中采取必要的保密措施。"

@[legal_source] def art21p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (21 : ArticleId), "2"⟩
  quotation := "违反前款所称的保密措施的要求，擅自披露商业秘密或者在诉讼活动之外使用或者允许他人使用在诉讼中接触、获取的商业秘密的，应当依法承担民事责任。构成民事诉讼法第一百一十一条规定情形的，人民法院可以依法采取强制措施。构成犯罪的，依法追究刑事责任。"

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (22 : ArticleId), "1"⟩
  quotation := "人民法院审理侵犯商业秘密民事案件时，对在侵犯商业秘密犯罪刑事诉讼程序中形成的证据，应当按照法定程序，全面、客观地审查。"

@[legal_source] def art22p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (22 : ArticleId), "2"⟩
  quotation := "由公安机关、检察机关或者人民法院保存的与被诉侵权行为具有关联性的证据，侵犯商业秘密民事案件的当事人及其诉讼代理人因客观原因不能自行收集，申请调查收集的，人民法院应当准许，但可能影响正在进行的刑事诉讼程序的除外。"

@[legal_source] def art23 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (23 : ArticleId), "1"⟩
  quotation := "当事人主张依据生效刑事裁判认定的实际损失或者违法所得确定涉及同一侵犯商业秘密行为的民事案件赔偿数额的，人民法院应予支持。"

@[legal_source] def art24 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (24 : ArticleId), "1"⟩
  quotation := "权利人已经提供侵权人因侵权所获得的利益的初步证据，但与侵犯商业秘密行为相关的账簿、资料由侵权人掌握的，人民法院可以根据权利人的申请，责令侵权人提供该账簿、资料。侵权人无正当理由拒不提供或者不如实提供的，人民法院可以根据权利人的主张和提供的证据认定侵权人因侵权所获得的利益。"

@[legal_source] def art25 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (25 : ArticleId), "1"⟩
  quotation := "当事人以涉及同一被诉侵犯商业秘密行为的刑事案件尚未审结为由，请求中止审理侵犯商业秘密民事案件，人民法院在听取当事人意见后认为必须以该刑事案件的审理结果为依据的，应予支持。"

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (26 : ArticleId), "1"⟩
  quotation := "对于侵犯商业秘密行为，商业秘密独占使用许可合同的被许可人提起诉讼的，人民法院应当依法受理。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (26 : ArticleId), "2"⟩
  quotation := "排他使用许可合同的被许可人和权利人共同提起诉讼，或者在权利人不起诉的情况下自行提起诉讼的，人民法院应当依法受理。"

@[legal_source] def art26p3 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (26 : ArticleId), "3"⟩
  quotation := "普通使用许可合同的被许可人和权利人共同提起诉讼，或者经权利人书面授权单独提起诉讼的，人民法院应当依法受理。"

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (27 : ArticleId), "1"⟩
  quotation := "权利人应当在一审法庭辩论结束前明确所主张的商业秘密具体内容。仅能明确部分的，人民法院对该明确的部分进行审理。"

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (27 : ArticleId), "2"⟩
  quotation := "权利人在第二审程序中另行主张其在一审中未明确的商业秘密具体内容的，第二审人民法院可以根据当事人自愿的原则就与该商业秘密具体内容有关的诉讼请求进行调解；调解不成的，告知当事人另行起诉。双方当事人均同意由第二审人民法院一并审理的，第二审人民法院可以一并裁判。"

@[legal_source] def art28 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (28 : ArticleId), "1"⟩
  quotation := "人民法院审理侵犯商业秘密民事案件，适用被诉侵权行为发生时的法律。被诉侵权行为在法律修改之前已经发生且持续到法律修改之后的，适用修改后的法律。"

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (29 : ArticleId), "1"⟩
  quotation := "本规定自2020年9月12日起施行。最高人民法院以前发布的相关司法解释与本规定不一致的，以本规定为准。"

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (29 : ArticleId), "2"⟩
  quotation := "本规定施行后，人民法院正在审理的一审、二审案件适用本规定；施行前已经作出生效裁判的案件，不适用本规定再审。"

/-! ## 二、三值逻辑证明辅助 -/

@[legal_auxiliary "纯三值逻辑析取等价式，供各条模型证明复用"]
theorem fs_or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 三、商业秘密信息类型、非公知性、商业价值与保密措施（第1—7条） -/

@[legal_model, legal_non_action] inductive TechnicalInfoKind where
  | structural | rawMaterial | component | formula | material | sample | style
  | plantPropagationMaterial | process | methodOrStep | algorithm | data
  | computerProgramAndDocs
  deriving DecidableEq, Repr

@[legal_model] def technicalInfoKinds : LegalModel (List TechnicalInfoKind) :=
  ⟨{ source := art1p1
     methods := [.literal]
     conclusion := "第1款明列与技术有关的信息类型，作为技术信息的候选范围。"
     scopeNote := "原文以“等信息”收尾，本表仅登记明列项，不将开放列举封闭化为穷尽清单。"
     assumptions := ["按原文列举顺序登记；每项独立取值。"]
     externalFacts := ["具体信息是否属于技术信息以及是否具备秘密性由法院认定。"] },
   [.structural, .rawMaterial, .component, .formula, .material, .sample, .style,
    .plantPropagationMaterial, .process, .methodOrStep, .algorithm, .data,
    .computerProgramAndDocs]⟩

@[legal_model] def technicalInfoKindsMapping : LegalModel.EnumerationMapping technicalInfoKinds :=
  { entries := [
      ("结构", [.structural]), ("原料", [.rawMaterial]), ("组分", [.component]),
      ("配方", [.formula]), ("材料", [.material]), ("样品", [.sample]),
      ("样式", [.style]), ("植物新品种繁殖材料", [.plantPropagationMaterial]),
      ("工艺", [.process]), ("方法或其步骤", [.methodOrStep]),
      ("算法", [.algorithm]), ("数据", [.data]),
      ("计算机程序及其有关文档", [.computerProgramAndDocs]) ] }

@[legal_model, legal_non_action] inductive OperationalInfoKind where
  | creative | management | sales | finance | plan | sample
  | biddingMaterial | customerInfo | data
  deriving DecidableEq, Repr

@[legal_model] def operationalInfoKinds : LegalModel (List OperationalInfoKind) :=
  ⟨{ source := art1p2
     methods := [.literal]
     conclusion := "第2款明列与经营活动有关的信息类型，作为经营信息的候选范围。"
     scopeNote := "原文以“等信息”收尾，本表仅登记明列项，不将开放列举封闭化为穷尽清单。"
     assumptions := ["按原文列举顺序登记；每项独立取值。"]
     externalFacts := ["具体信息是否属于经营信息以及是否具备秘密性由法院认定。"] },
   [.creative, .management, .sales, .finance, .plan, .sample,
    .biddingMaterial, .customerInfo, .data]⟩

@[legal_model] def operationalInfoKindsMapping : LegalModel.EnumerationMapping operationalInfoKinds :=
  { entries := [
      ("创意", [.creative]), ("管理", [.management]), ("销售", [.sales]),
      ("财务", [.finance]), ("计划", [.plan]), ("样本", [.sample]),
      ("招投标材料", [.biddingMaterial]), ("客户信息", [.customerInfo]),
      ("数据", [.data]) ] }

@[legal_model, legal_non_action] inductive CustomerInfoField where
  | name | address | contact | tradingHabit | intention | content
  deriving DecidableEq, Repr

@[legal_model] def customerInfoFields : LegalModel (List CustomerInfoField) :=
  ⟨{ source := art1p3
     methods := [.literal]
     conclusion := "第3款明列客户信息的组成信息项。"
     scopeNote := "原文以“等信息”收尾，本表不把客户信息缩减为单一客户名单，也不封闭列举。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["具体信息是否属于客户信息及是否受保护由法院认定。"] },
   [.name, .address, .contact, .tradingHabit, .intention, .content]⟩

@[legal_model] def customerInfoFieldsMapping : LegalModel.EnumerationMapping customerInfoFields :=
  { entries := [
      ("名称", [.name]), ("地址", [.address]), ("联系方式", [.contact]),
      ("交易习惯", [.tradingHabit]), ("意向", [.intention]), ("内容", [.content]) ] }

/-- 第1条三款明列项的数量核对；开放兜底和个案归类不由本定理决定。 -/
theorem article1_enumeration_shapes :
    technicalInfoKinds.expected.length = 13 ∧
    operationalInfoKinds.expected.length = 9 ∧
    customerInfoFields.expected.length = 6 := by decide

@[legal_model] def notPublic (generallyKnown easilyObtained : FactStatus) : FactStatus :=
  (generallyKnown.or easilyObtained).not

@[legal_model] def notPublicModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art3
     methods := [.literal]
     conclusion := "被诉侵权行为发生时，信息须同时不为所属领域相关人员普遍知悉且不容易获得。"
     scopeNote := "仅核对第3条非公知性要件；时点、所属领域和公开渠道范围须另行核定。"
     externalFacts := ["被诉侵权行为发生时点、所属领域、相关人员知悉及获取难易程度。"] }, notPublic⟩

/-- 非公知性成立须同时否定“普遍知悉”和“容易获得”。 -/
theorem notPublic_iff (g e : FactStatus) :
    notPublic g e = .established ↔ g = .negated ∧ e = .negated := by
  cases g <;> cases e <;> decide

/-- 任一公开条件成立即否定非公知性；两者均未定时保持未定。 -/
theorem notPublic_negated_iff (g e : FactStatus) :
    notPublic g e = .negated ↔ g = .established ∨ e = .established := by
  cases g <;> cases e <;> decide

@[legal_model, legal_non_action] inductive PublicKnowledgeGround where
  | generalCustomOrIndustryPractice | observableFromListedProduct
  | publicPublicationOrMedia | publicReportExhibition | otherPublicChannel
  deriving DecidableEq, Repr

@[legal_model] def publicKnowledgeGrounds : LegalModel (List PublicKnowledgeGround) :=
  ⟨{ source := art4p1
     methods := [.literal]
     conclusion := "第4条第1款明列五类可认定信息为公众所知悉的情形。"
     scopeNote := "各项为择一即可的公开情形；法院仍须结合证据认定。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["各公开渠道、常识惯例及观察可得性的事实认定。"] },
   [.generalCustomOrIndustryPractice, .observableFromListedProduct,
    .publicPublicationOrMedia, .publicReportExhibition, .otherPublicChannel]⟩

@[legal_model] def publicKnowledgeGroundsMapping :
    LegalModel.EnumerationMapping publicKnowledgeGrounds :=
  { entries := [
      ("一般常识或者行业惯例", [.generalCustomOrIndustryPractice]),
      ("通过观察上市产品即可直接获得", [.observableFromListedProduct]),
      ("公开出版物或者其他媒体上公开披露", [.publicPublicationOrMedia]),
      ("通过公开的报告会、展览等方式公开", [.publicReportExhibition]),
      ("从其他公开渠道可以获得该信息", [.otherPublicChannel]) ] }

@[legal_model] def publiclyKnown (facts : PublicKnowledgeGround → FactStatus) : FactStatus :=
  ((facts .generalCustomOrIndustryPractice).or (facts .observableFromListedProduct)).or
    (((facts .publicPublicationOrMedia).or (facts .publicReportExhibition)).or
      (facts .otherPublicChannel))

@[legal_model] def publiclyKnownModel :
    LegalModel ((PublicKnowledgeGround → FactStatus) → FactStatus) :=
  ⟨{ source := art4p1
     methods := [.literal]
     conclusion := "第4条第1款五项公开情形择一成立，即可认定有关信息为公众所知悉。"
     scopeNote := "只聚合五项法定公开情形，不把“容易获得”或衍生信息另行并入；事实由法院认定。"
     supporting := [⟨publicKnowledgeGrounds.reading.source, .relatedProvision,
       "五类公开情形来自同款明列项。"⟩]
     externalFacts := ["各公开情形对应的客观事实。"] }, publiclyKnown⟩

/-- 只要一项法定公开情形成立，即可认定信息为公众所知悉。 -/
theorem publiclyKnown_iff (facts : PublicKnowledgeGround → FactStatus) :
    publiclyKnown facts = .established ↔
      facts .generalCustomOrIndustryPractice = .established ∨
      facts .observableFromListedProduct = .established ∨
      facts .publicPublicationOrMedia = .established ∨
      facts .publicReportExhibition = .established ∨
      facts .otherPublicChannel = .established := by
  simp only [publiclyKnown, fs_or_established_iff]
  grind

@[legal_model] def derivativeNotPublic (processed meetsArt3 : FactStatus) : FactStatus :=
  FactStatus.all [processed, meetsArt3]

@[legal_model] def derivativeNotPublicModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art4p2
     methods := [.literal, .systematic]
     supporting := [⟨art3, .relatedProvision, "新信息须独立符合第3条非公知性要件。"⟩]
     conclusion := "对公开信息整理、改进、加工形成的新信息，独立符合第3条时才认定为非公知。"
     scopeNote := "不使原公开信息重新成为秘密，也不推定所有衍生信息当然受保护。"
     externalFacts := ["整理、改进、加工是否形成新信息及新信息是否独立满足第3条。"] },
   derivativeNotPublic⟩

/-- 衍生新信息受保护须同时具备加工形成新信息与独立符合第3条。 -/
theorem derivativeNotPublic_iff (p m : FactStatus) :
    derivativeNotPublic p m = .established ↔ p = .established ∧ m = .established := by
  simp [derivativeNotPublic, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def customerClaimSucceeds
    (soleLongTermRelation fullTradeSecretShown : FactStatus) : FactStatus :=
  fullTradeSecretShown.and soleLongTermRelation.not

@[legal_model] def customerClaimModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art2p1
     methods := [.literal]
     conclusion := "仅以与特定客户保持长期稳定交易关系为由，不能支持该客户信息构成商业秘密的主张。"
     scopeNote := "fullTradeSecretShown 表示独立于长期交易关系的商业秘密要件已获认定；本模型不判断该事实。"
     externalFacts := ["当事人是否仅以长期稳定交易关系为唯一依据，以及其他要件是否成立。"] },
   customerClaimSucceeds⟩

/-- 只要唯一依据是长期稳定交易关系，客户信息主张即不能成立。 -/
theorem customerClaimSucceeds_iff (sole full : FactStatus) :
    customerClaimSucceeds sole full = .established ↔
      full = .established ∧ sole = .negated := by
  cases sole <;> cases full <;> decide

@[legal_model] def noImproperMeansByCustomerChoice
    (personalTrust voluntaryAfterLeave employeeLeft employeeProof : FactStatus) : FactStatus :=
  FactStatus.all [personalTrust, voluntaryAfterLeave, employeeLeft, employeeProof]

@[legal_model] def noImproperMeansByCustomerChoiceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art2p2
     methods := [.literal, .systematic]
     conclusion := "客户基于对员工个人信赖交易，员工离职后能证明客户自愿选择该员工或其新单位的，应认定该员工未以不正当手段获取商业秘密。"
     scopeNote := "仅处理第2款的不正当手段认定，不决定客户信息是否属于商业秘密或是否构成其他侵权。"
     externalFacts := ["个人信赖、客户交易对象、离职、自愿选择及员工举证情况。"] },
   noImproperMeansByCustomerChoice⟩

/-- 第2款免责认定须四项事实同时成立。 -/
theorem noImproperMeansByCustomerChoice_iff
    (trust voluntary left proof : FactStatus) :
    noImproperMeansByCustomerChoice trust voluntary left proof = .established ↔
      trust = .established ∧ voluntary = .established ∧
      left = .established ∧ proof = .established := by
  simp [noImproperMeansByCustomerChoice, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def reasonableMeasuresFinding (takenBefore reasonable : FactStatus) : FactStatus :=
  FactStatus.all [takenBefore, reasonable]

@[legal_model] def reasonableMeasuresFindingModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art5p1
     methods := [.literal]
     conclusion := "被诉侵权行为发生以前采取合理保密措施的，应认定为相应保密措施。"
     scopeNote := "仅核对时间和合理性两项；具体措施是否合理仍由法院综合第2款因素判断。"
     externalFacts := ["措施采取时间、措施内容及合理性评价。"] }, reasonableMeasuresFinding⟩

/-- 第5条第1款要求行为前采取且合理。 -/
theorem reasonableMeasuresFinding_iff (taken reasonable : FactStatus) :
    reasonableMeasuresFinding taken reasonable = .established ↔
      taken = .established ∧ reasonable = .established := by
  simp [reasonableMeasuresFinding, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model, legal_non_action] inductive MeasureFactor where
  | secretAndCarrierNature | commercialValue | identifiability
  | correspondence | holderIntent
  deriving DecidableEq, Repr

@[legal_model] def measureFactors : LegalModel (List MeasureFactor) :=
  ⟨{ source := art5p2
     methods := [.literal]
     conclusion := "第5条第2款明列法院认定保密措施时应考虑的衡量因素。"
     scopeNote := "原文以“等因素”收尾，列举不封闭，也不把任一因素设为单独充分条件。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["各因素的具体证据及综合权衡由法院认定。"] },
   [.secretAndCarrierNature, .commercialValue, .identifiability,
    .correspondence, .holderIntent]⟩

@[legal_model] def measureFactorsMapping : LegalModel.EnumerationMapping measureFactors :=
  { entries := [
      ("商业秘密及其载体的性质", [.secretAndCarrierNature]),
      ("商业秘密的商业价值", [.commercialValue]),
      ("保密措施的可识别程度", [.identifiability]),
      ("保密措施与商业秘密的对应程度", [.correspondence]),
      ("权利人的保密意愿", [.holderIntent]) ] }

/-- 第5条衡量因素的明列项数量；不把“等因素”封闭化。 -/
theorem article5_factor_shape : measureFactors.expected.length = 5 := by decide

@[legal_model, legal_non_action] inductive MeasureCategory where
  | agreement | policyNotice | premisesControl | markingCustodyAccess
  | deviceControl | exitReturnContinueDuty | otherReasonable
  deriving DecidableEq, Repr

@[legal_model] def measureCategories : LegalModel (List MeasureCategory) :=
  ⟨{ source := art6
     methods := [.literal]
     conclusion := "第6条明列七类可认定权利人采取相应保密措施的情形。"
     scopeNote := "每项还须结合“在正常情况下足以防止商业秘密泄露”评价；第七项保留其他合理措施。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["具体措施内容及正常情况下是否足以防止泄露的事实认定。"] },
   [.agreement, .policyNotice, .premisesControl, .markingCustodyAccess,
    .deviceControl, .exitReturnContinueDuty, .otherReasonable]⟩

@[legal_model] def measureCategoriesMapping : LegalModel.EnumerationMapping measureCategories :=
  { entries := [
      ("签订保密协议或者在合同中约定保密义务", [.agreement]),
      ("通过章程、培训、规章制度、书面告知等方式", [.policyNotice]),
      ("对涉密的厂房、车间等生产经营场所限制来访者或者进行区分管理", [.premisesControl]),
      ("以标记、分类、隔离、加密、封存、限制能够接触或者获取的人员范围等方式",
        [.markingCustodyAccess]),
      ("对能够接触、获取商业秘密的计算机设备、电子设备、网络设备、存储设备、软件等",
        [.deviceControl]),
      ("要求离职员工登记、返还、清除、销毁其接触或者获取的商业秘密及其载体",
        [.exitReturnContinueDuty]),
      ("采取其他合理保密措施", [.otherReasonable]) ] }

@[legal_model] def article6MeasureSufficient
    (normalSufficient : FactStatus) (grounds : MeasureCategory → FactStatus) : FactStatus :=
  normalSufficient.and
    ((((grounds .agreement).or (grounds .policyNotice)).or (grounds .premisesControl)).or
      (((grounds .markingCustodyAccess).or (grounds .deviceControl)).or
        ((grounds .exitReturnContinueDuty).or (grounds .otherReasonable))))

@[legal_model] def article6MeasureSufficientModel :
    LegalModel (FactStatus → (MeasureCategory → FactStatus) → FactStatus) :=
  ⟨{ source := art6
     methods := [.literal, .systematic]
     supporting := [⟨art5p1, .relatedProvision, "相应保密措施的认定衔接第5条。"⟩]
     conclusion := "第6条七类情形之一的，在正常情况下足以防止泄露即应认定采取相应保密措施。"
     scopeNote := "本模型只聚合法定七项与正常情况充分性，不判断具体证据是否可信或是否存在其他合理措施。"
     externalFacts := ["各情形是否存在及在正常情况下是否足以防止泄露。"] },
   article6MeasureSufficient⟩

/-- 第6条任一项成立且正常情况下足以防止泄露，即应认定采取相应保密措施。 -/
theorem article6MeasureSufficient_iff
    (normalSufficient : FactStatus) (grounds : MeasureCategory → FactStatus) :
    article6MeasureSufficient normalSufficient grounds = .established ↔
      normalSufficient = .established ∧
        (grounds .agreement = .established ∨ grounds .policyNotice = .established ∨
         grounds .premisesControl = .established ∨
         grounds .markingCustodyAccess = .established ∨
         grounds .deviceControl = .established ∨
         grounds .exitReturnContinueDuty = .established ∨
         grounds .otherReasonable = .established) := by
  simp only [article6MeasureSufficient, FactStatus.and_eq_established_iff, fs_or_established_iff]
  grind

@[legal_model] def commercialValueFound
    (secrecyCausal actualOrPotential : FactStatus) : FactStatus :=
  FactStatus.all [secrecyCausal, actualOrPotential]

@[legal_model] def commercialValueFoundModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art7p1
     methods := [.literal]
     conclusion := "信息因不为公众所知悉而具有现实或潜在商业价值的，可认定为具有商业价值。"
     scopeNote := "价值须源于非公知性；现实价值与潜在价值均可，具体数额不在本模型确定。"
     externalFacts := ["非公知性与商业价值之间的关联、价值现实性或潜在性。"] },
   commercialValueFound⟩

/-- 商业价值认定须具备非公知性关联及现实或潜在价值。 -/
theorem commercialValueFound_iff (causal value : FactStatus) :
    commercialValueFound causal value = .established ↔
      causal = .established ∧ value = .established := by
  simp [commercialValueFound, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def stageResultCommercialValue
    (stageResult firstParagraphCondition : FactStatus) : FactStatus :=
  FactStatus.all [stageResult, firstParagraphCondition]

@[legal_model] def stageResultCommercialValueModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art7p2
     methods := [.literal, .systematic]
     supporting := [⟨art7p1, .relatedProvision, "阶段性成果须符合前款商业价值条件。"⟩]
     conclusion := "生产经营活动中的阶段性成果符合第1款条件的，可以认定具有商业价值。"
     scopeNote := "不把阶段性成果自动等同于最终产品，也不判断其是否已可实施。"
     externalFacts := ["是否形成阶段性成果及是否符合第1款。" ] },
   stageResultCommercialValue⟩

/-- 阶段性成果具有商业价值须同时满足成果属性与前款条件。 -/
theorem stageResultCommercialValue_iff (stage first : FactStatus) :
    stageResultCommercialValue stage first = .established ↔
      stage = .established ∧ first = .established := by
  simp [stageResultCommercialValue, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure TradeSecretElements where
  informationCategory : FactStatus
  notPublic : FactStatus
  commercialValue : FactStatus
  confidentialityMeasures : FactStatus

@[legal_model] def tradeSecretEstablished (e : TradeSecretElements) : FactStatus :=
  FactStatus.all [e.informationCategory, e.notPublic, e.commercialValue,
    e.confidentialityMeasures]

@[legal_model] def tradeSecretEstablishedModel :
    LegalModel (TradeSecretElements → FactStatus) :=
  ⟨{ source := art1p1
     methods := [.literal, .systematic]
     supporting := [⟨art3, .relatedProvision, "第3条非公知性要件。"⟩,
       ⟨art5p1, .relatedProvision, "第5条相应保密措施要件。"⟩,
       ⟨art7p1, .relatedProvision, "第7条商业价值要件。"⟩]
     conclusion := "商业秘密须同时具备信息类型、非公知性、商业价值与相应保密措施四项法定条件。"
     scopeNote := "仅汇总第1、3、5、7条正面要件；不判断具体信息、侵权行为、损害赔偿或第2、4、6条边界事实。"
     externalFacts := ["各要件的具体事实认定及信息类型归类。"] }, tradeSecretEstablished⟩

/-- 四项法定条件均成立时，商业秘密在模型上成立。 -/
theorem tradeSecretEstablished_iff (e : TradeSecretElements) :
    tradeSecretEstablished e = .established ↔
      e.informationCategory = .established ∧ e.notPublic = .established ∧
      e.commercialValue = .established ∧ e.confidentialityMeasures = .established := by
  simp [tradeSecretEstablished, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

/-! ## 四、获取、使用、保密义务、员工、实质相同与反向工程（第8—14条） -/

@[legal_model] def otherImproperAcquisition (violatesLaw againstBusinessEthics : FactStatus) :
    FactStatus :=
  violatesLaw.or againstBusinessEthics

@[legal_model] def otherImproperAcquisitionModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art8
     methods := [.literal]
     conclusion := "以违反法律规定或公认商业道德的方式获取商业秘密，属于其他不正当手段获取。"
     scopeNote := "只识别第8条其他不正当手段的获取方式，不涵盖披露、使用或允许使用，也不判断竞争关系的具体边界。"
     externalFacts := ["被诉获取行为是否违反法律规定或公认商业道德。"] },
   otherImproperAcquisition⟩

/-- 违反法律或公认商业道德任一成立，即构成其他不正当手段获取。 -/
theorem otherImproperAcquisition_iff (law ethics : FactStatus) :
    otherImproperAcquisition law ethics = .established ↔
      law = .established ∨ ethics = .established := by
  rw [otherImproperAcquisition, fs_or_established_iff]

@[legal_model] def useOfTradeSecret
    (directUse modifiedUse adjustedOperations : FactStatus) : FactStatus :=
  ((directUse.or modifiedUse).or adjustedOperations)

@[legal_model] def useOfTradeSecretModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art9
     methods := [.literal]
     conclusion := "直接使用、修改改进后使用，或据以调整优化改进生产经营活动，均属于使用商业秘密。"
     scopeNote := "仅核对生产经营活动中的使用形态，不判断获取手段或合法来源抗辩。"
     externalFacts := ["各使用形态是否发生及其与商业秘密的关联。"] }, useOfTradeSecret⟩

/-- 三种使用形态择一成立即构成使用商业秘密。 -/
theorem useOfTradeSecret_iff (d m a : FactStatus) :
    useOfTradeSecret d m a = .established ↔
      d = .established ∨ m = .established ∨ a = .established := by
  simp only [useOfTradeSecret, fs_or_established_iff]
  grind

@[legal_model] def declaredConfidentialityDuty (byLaw byContract : FactStatus) : FactStatus :=
  byLaw.or byContract

@[legal_model] def declaredConfidentialityDutyModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art10p1
     methods := [.literal]
     conclusion := "依法律规定或合同约定承担的保密义务，属于第9条第1款所称保密义务。"
     scopeNote := "不判断具体合同条款是否有效或是否存在法定保密义务。"
     externalFacts := ["法律规定、合同约定及所负义务内容。"] }, declaredConfidentialityDuty⟩

/-- 法定或约定保密义务择一成立即属第1款保密义务。 -/
theorem declaredConfidentialityDuty_iff (law contract : FactStatus) :
    declaredConfidentialityDuty law contract = .established ↔
      law = .established ∨ contract = .established := by
  rw [declaredConfidentialityDuty, fs_or_established_iff]

@[legal_model] def impliedConfidentialityDuty
    (noContractualTerm contextFactors knowOrShouldKnow : FactStatus) : FactStatus :=
  FactStatus.all [noContractualTerm, contextFactors, knowOrShouldKnow]

@[legal_model] def impliedConfidentialityDutyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art10p2
     methods := [.literal, .systematic]
     supporting := [⟨art10p1, .relatedProvision, "第1款区分法定与约定保密义务；第2款处理未约定情形。"⟩]
     conclusion := "未约定保密义务，但依诚信原则及合同性质、目的、缔约过程、交易习惯等知道或应当知道信息属于商业秘密的，承担保密义务。"
     scopeNote := "contextFactors 概括诚信原则及合同情境的综合评价，不把任一因素设为独立充分条件。"
     externalFacts := ["合同是否约定、情境因素、知道或应当知道的主观状态。"] },
   impliedConfidentialityDuty⟩

/-- 默示保密义务须未约定、情境因素及知道或应当知道三者并存。 -/
theorem impliedConfidentialityDuty_iff (noTerm context knowledge : FactStatus) :
    impliedConfidentialityDuty noTerm context knowledge = .established ↔
      noTerm = .established ∧ context = .established ∧ knowledge = .established := by
  simp [impliedConfidentialityDuty, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model, legal_non_action] inductive EmployeeCategory where
  | organizationManager | otherWithLaborRelation
  deriving DecidableEq, Repr

@[legal_model] def employeeCategories : LegalModel (List EmployeeCategory) :=
  ⟨{ source := art11
     methods := [.literal]
     conclusion := "第11条明列可认定为员工、前员工的两类人员。"
     scopeNote := "仅登记第11条人员范围，不判断具体劳动关系、职务或接触机会。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["法人或非法人组织身份、经营管理职务及劳动关系。"] },
   [.organizationManager, .otherWithLaborRelation]⟩

@[legal_model] def employeeCategoriesMapping : LegalModel.EnumerationMapping employeeCategories :=
  { entries := [
      ("经营、管理人员", [.organizationManager]),
      ("具有劳动关系的其他人员", [.otherWithLaborRelation]) ] }

@[legal_model] def employeeOrFormerQualifies (facts : EmployeeCategory → FactStatus) : FactStatus :=
  (facts .organizationManager).or (facts .otherWithLaborRelation)

@[legal_model] def employeeOrFormerQualifiesModel :
    LegalModel ((EmployeeCategory → FactStatus) → FactStatus) :=
  ⟨{ source := art11
     methods := [.literal]
     conclusion := "属经营管理人员的，或具有劳动关系的其他人员，可认定为员工、前员工。"
     scopeNote := "仅处理人员范围，不决定其是否实际接触商业秘密或实施侵权。"
     externalFacts := ["人员身份及劳动关系事实。"] }, employeeOrFormerQualifies⟩

/-- 两类人员范围择一成立即可认定为员工或前员工。 -/
theorem employeeOrFormerQualifies_iff (facts : EmployeeCategory → FactStatus) :
    employeeOrFormerQualifies facts = .established ↔
      facts .organizationManager = .established ∨
      facts .otherWithLaborRelation = .established := by
  rw [employeeOrFormerQualifies, fs_or_established_iff]

@[legal_model, legal_non_action] inductive AccessFactor where
  | positionDutyAuthority | assignedWorkOrTask | participationInSecretOperation
  | custodyUseStorageCopyContact | otherFactors
  deriving DecidableEq, Repr

@[legal_model] def accessFactors : LegalModel (List AccessFactor) :=
  ⟨{ source := art12
     methods := [.literal]
     conclusion := "第12条明列法院认定员工、前员工获取渠道或机会时可考虑的五类因素。"
     scopeNote := "各项为可考虑因素，原文未设为必须全部具备或任一独立充分条件；本模型仅登记范围，不计算获取机会结论。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["各项因素的具体事实及综合判断。"] },
   [.positionDutyAuthority, .assignedWorkOrTask, .participationInSecretOperation,
    .custodyUseStorageCopyContact, .otherFactors]⟩

@[legal_model] def accessFactorsMapping : LegalModel.EnumerationMapping accessFactors :=
  { entries := [
      ("职务、职责、权限", [.positionDutyAuthority]),
      ("承担的本职工作或者单位分配的任务", [.assignedWorkOrTask]),
      ("参与和商业秘密有关的生产经营活动的具体情形", [.participationInSecretOperation]),
      ("是否保管、使用、存储、复制、控制或者以其他方式接触、获取商业秘密及其载体",
        [.custodyUseStorageCopyContact]),
      ("需要考虑的其他因素", [.otherFactors]) ] }

/-- 获取渠道或机会因素恰有明文列举五项，不表示任一因素足以单独证明获取。 -/
theorem article12_factor_shape : accessFactors.expected.length = 5 := by decide

@[legal_model, legal_non_action] inductive SubstanceFactor where
  | degreeOfDifference | easyToConceiveDifference | purposeUseEffectDifference
  | publicDomainInfo | otherConsiderations
  deriving DecidableEq, Repr

@[legal_model] def substanceFactors : LegalModel (List SubstanceFactor) :=
  ⟨{ source := art13p2
     methods := [.literal]
     conclusion := "第13条第2款明列认定实质上相同可考虑的五类因素。"
     scopeNote := "各项为可考虑因素，不设为必须全部具备；本模型不计算实质相同结论。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["异同程度、市场认知、公有领域情况等具体事实及综合判断。"] },
   [.degreeOfDifference, .easyToConceiveDifference, .purposeUseEffectDifference,
    .publicDomainInfo, .otherConsiderations]⟩

@[legal_model] def substanceFactorsMapping : LegalModel.EnumerationMapping substanceFactors :=
  { entries := [
      ("被诉侵权信息与商业秘密的异同程度", [.degreeOfDifference]),
      ("是否容易想到被诉侵权信息与商业秘密的区别", [.easyToConceiveDifference]),
      ("用途、使用方式、目的、效果等是否具有实质性差异", [.purposeUseEffectDifference]),
      ("公有领域中与商业秘密相关信息的情况", [.publicDomainInfo]),
      ("需要考虑的其他因素", [.otherConsiderations]) ] }

@[legal_model] def substantiallyIdenticalFinding (noSubstantiveDifference : FactStatus) : FactStatus :=
  noSubstantiveDifference

@[legal_model] def substantiallyIdenticalFindingModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art13p1
     methods := [.literal, .systematic]
     supporting := [⟨art13p2, .relatedProvision, "第2款列出认定是否实质相同的裁量因素。"⟩]
     conclusion := "被诉侵权信息与商业秘密不存在实质性区别的，可以认定为实质上相同。"
     scopeNote := "本模型仅表达第1款的条件，不把第2款因素转为必要条件；法定条/款援引的现行位置核对另见第20组模型。"
     externalFacts := ["是否存在实质性区别及是否采用实质相同认定。" ] },
   substantiallyIdenticalFinding⟩

/-- 无实质性区别成立时，可认定实质上相同。 -/
theorem substantiallyIdenticalFinding_iff (noDiff : FactStatus) :
    substantiallyIdenticalFinding noDiff = .established ↔ noDiff = .established := by
  rfl

@[legal_model] def reverseEngineeringDefined
    (publicChannel technicalMeans dismantleMeasureAnalyze : FactStatus) : FactStatus :=
  FactStatus.all [publicChannel, technicalMeans, dismantleMeasureAnalyze]

@[legal_model] def reverseEngineeringDefinedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14p2
     methods := [.literal]
     conclusion := "反向工程须通过技术手段对公开渠道取得的产品进行拆卸、测绘、分析等，获得有关技术信息。"
     scopeNote := "不判断特定拆解测绘行为是否违反其他法律或合同义务。"
     externalFacts := ["产品来源公开渠道、技术手段及拆卸测绘分析等事实。"] },
   reverseEngineeringDefined⟩

/-- 反向工程定义要求公开渠道、技术手段与拆卸测绘分析并存。 -/
theorem reverseEngineeringDefined_iff (src tech analysis : FactStatus) :
    reverseEngineeringDefined src tech analysis = .established ↔
      src = .established ∧ tech = .established ∧ analysis = .established := by
  simp [reverseEngineeringDefined, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def lawfulSourceDefense
    (independentDevelopment reverseEngineeringDefined priorImproper : FactStatus) : FactStatus :=
  independentDevelopment.or (reverseEngineeringDefined.and priorImproper.not)

@[legal_model] def lawfulSourceDefenseModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal, .systematic]
     supporting := [⟨art14p2, .relatedProvision, "第2款反向工程定义。"⟩,
       ⟨art14p3, .relatedProvision, "先以不正当手段获取后不得再以反向工程抗辩。"⟩]
     conclusion := "自行开发研制，或合法定义的且先前无不正当获取的反向工程，构成不侵犯商业秘密的合法来源抗辩。"
     scopeNote := "仅整合第14条三款；不判断自主研发或反向工程的举证程度及其他侵权要件。"
     externalFacts := ["自主研发事实、反向工程定义事实、此前是否以不正当手段获取。"] },
   lawfulSourceDefense⟩

/-- 合法来源抗辩成立当且仅当自主研发，或反向工程成立且无不正当获取前科。 -/
theorem lawfulSourceDefense_iff (indep reverse prior : FactStatus) :
    lawfulSourceDefense indep reverse prior = .established ↔
      indep = .established ∨ (reverse = .established ∧ prior = .negated) := by
  cases indep <;> cases reverse <;> cases prior <;> decide

/-- 已证明先以不正当手段获取时，反向工程分支被阻断，仅自主研发可支持抗辩。 -/
theorem lawfulSourceDefense_priorImproper (indep reverse : FactStatus) :
    lawfulSourceDefense indep reverse .established = indep := by
  cases indep <;> cases reverse <;> rfl

/-! ## 五、责任承担、许可合同原告资格与时间适用（第16—18、26—28条） -/

@[legal_model] def nonOperatorCivilLiability
    (nonOperator infringes claimsUnderOldArt17 : FactStatus) : FactStatus :=
  FactStatus.all [nonOperator, infringes, claimsUnderOldArt17]

@[legal_model] def nonOperatorCivilLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art16
     methods := [.literal]
     conclusion := "经营者以外的自然人、法人和非法人组织侵犯商业秘密，权利人依法主张民事责任的，应予支持。"
     scopeNote := "不判断侵权是否成立或旧法第十七条的具体赔偿项目；跨法条号适用待法学复核。"
     externalFacts := ["主体是否为经营者以外主体、是否侵权及是否依法主张民事责任。"] },
   nonOperatorCivilLiability⟩

/-- 第16条支持责任须主体、侵权与依法主张三项并存。 -/
theorem nonOperatorCivilLiability_iff (subject infringes claims : FactStatus) :
    nonOperatorCivilLiability subject infringes claims = .established ↔
      subject = .established ∧ infringes = .established ∧ claims = .established := by
  simp [nonOperatorCivilLiability, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def defaultInjunctionContinues (secretBecamePublic : FactStatus) : FactStatus :=
  secretBecamePublic.not

@[legal_model] def defaultInjunctionContinuesModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art17p1
     methods := [.literal]
     conclusion := "停止侵害责任一般持续至商业秘密已为公众所知悉；在此之前原则上继续。"
     scopeNote := "仅表示一般规则，第2款另有明显不合理时的期限或范围限制。"
     externalFacts := ["商业秘密是否已为公众所知悉及停止侵害责任范围。"] },
   defaultInjunctionContinues⟩

/-- 尚未为公众所知悉时，一般停止侵害规则继续适用。 -/
theorem defaultInjunctionContinues_iff (publicFact : FactStatus) :
    defaultInjunctionContinues publicFact = .established ↔ publicFact = .negated := by
  cases publicFact <;> decide

@[legal_model] def limitedInjunctionAvailable
    (notYetPublic clearlyUnreasonable : FactStatus) : FactStatus :=
  FactStatus.all [notYetPublic, clearlyUnreasonable]

@[legal_model] def limitedInjunctionAvailableModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17p2
     methods := [.literal, .systematic]
     supporting := [⟨art17p1, .relatedProvision, "第1款的一般持续到公开规则。"⟩]
     conclusion := "一般停止时间明显不合理的，法院可在保护竞争优势的前提下判决一定期限或范围内停止使用。"
     scopeNote := "竞争优势保护与期限范围属法院裁量，不由模型设定固定年限。"
     externalFacts := ["尚未公开、一般期限明显不合理及竞争优势保护需要。"] },
   limitedInjunctionAvailable⟩

/-- 限缩停止侵害期限或范围须尚未公开且一般期限明显不合理。 -/
theorem limitedInjunctionAvailable_iff (notPublicYet unreasonable : FactStatus) :
    limitedInjunctionAvailable notPublicYet unreasonable = .established ↔
      notPublicYet = .established ∧ unreasonable = .established := by
  simp [limitedInjunctionAvailable, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def carrierRemedySupported
    (returnCarrier destroyCarrier clearControlled : FactStatus) : FactStatus :=
  (returnCarrier.or destroyCarrier).or clearControlled

@[legal_model] def carrierRemedySupportedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art18
     methods := [.literal]
     conclusion := "请求返还或销毁商业秘密载体、清除控制的商业秘密信息的，法院一般应予支持。"
     scopeNote := "“一般”保留个案例外与执行可行性审查；本模型不判断载体是否仍存在或信息能否清除。"
     externalFacts := ["返还、销毁或清除请求及载体与信息控制事实。"] },
   carrierRemedySupported⟩

/-- 返还、销毁载体或清除信息任一请求成立，即落入一般支持范围。 -/
theorem carrierRemedySupported_iff (ret destroy clear : FactStatus) :
    carrierRemedySupported ret destroy clear = .established ↔
      ret = .established ∨ destroy = .established ∨ clear = .established := by
  simp only [carrierRemedySupported, fs_or_established_iff]
  grind

@[legal_model] def exclusiveLicenseeStanding
    (validExclusiveLicense suitFiled : FactStatus) : FactStatus :=
  FactStatus.all [validExclusiveLicense, suitFiled]

@[legal_model] def exclusiveLicenseeStandingModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p1
     methods := [.literal]
     conclusion := "独占使用许可合同的被许可人提起诉讼的，法院应依法受理。"
     scopeNote := "仅核对起诉主体资格，不判断侵权是否成立。"
     externalFacts := ["独占许可合同有效及被许可人提起诉讼。"] }, exclusiveLicenseeStanding⟩

/-- 独占许可被许可人起诉受理须有效许可与起诉并存。 -/
theorem exclusiveLicenseeStanding_iff (license suit : FactStatus) :
    exclusiveLicenseeStanding license suit = .established ↔
      license = .established ∧ suit = .established := by
  simp [exclusiveLicenseeStanding, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def soleLicenseeStanding
    (validSoleLicense jointSuit rightHolderDeclines ownSuit : FactStatus) : FactStatus :=
  validSoleLicense.and (jointSuit.or (rightHolderDeclines.and ownSuit))

@[legal_model] def soleLicenseeStandingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p2
     methods := [.literal]
     conclusion := "排他许可被许可人与权利人共同起诉，或权利人不起诉时自行起诉的，法院应依法受理。"
     scopeNote := "仅核对起诉主体资格与共同诉讼/权利人不起诉分支。"
     externalFacts := ["排他许可有效、共同起诉、权利人不起诉及自行起诉事实。"] },
   soleLicenseeStanding⟩

/-- 排他许可被许可人可共同起诉，或在权利人不起诉时自行起诉。 -/
theorem soleLicenseeStanding_iff (license joint declines own : FactStatus) :
    soleLicenseeStanding license joint declines own = .established ↔
      license = .established ∧
        (joint = .established ∨ (declines = .established ∧ own = .established)) := by
  simp [soleLicenseeStanding, FactStatus.and_eq_established_iff, fs_or_established_iff]

@[legal_model] def ordinaryLicenseeStanding
    (validOrdinaryLicense jointSuit writtenAuthorization soloSuit : FactStatus) : FactStatus :=
  validOrdinaryLicense.and (jointSuit.or (writtenAuthorization.and soloSuit))

@[legal_model] def ordinaryLicenseeStandingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26p3
     methods := [.literal]
     conclusion := "普通许可被许可人与权利人共同起诉，或经书面授权单独起诉的，法院应依法受理。"
     scopeNote := "仅核对起诉主体资格；书面授权的形式与范围须另行核定。"
     externalFacts := ["普通许可有效、共同起诉、权利人书面授权及单独起诉事实。"] },
   ordinaryLicenseeStanding⟩

/-- 普通许可被许可人可共同起诉，或经书面授权单独起诉。 -/
theorem ordinaryLicenseeStanding_iff (license joint auth own : FactStatus) :
    ordinaryLicenseeStanding license joint auth own = .established ↔
      license = .established ∧
        (joint = .established ∨ (auth = .established ∧ own = .established)) := by
  simp [ordinaryLicenseeStanding, FactStatus.and_eq_established_iff, fs_or_established_iff]

@[legal_model] def firstInstanceHearsSpecified
    (specifiedBeforeDebate contentSpecified : FactStatus) : FactStatus :=
  FactStatus.all [specifiedBeforeDebate, contentSpecified]

@[legal_model] def firstInstanceHearsSpecifiedModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "权利人应在一审法庭辩论结束前明确商业秘密具体内容；仅能明确部分的，法院审理该明确部分。"
     scopeNote := "仅核对一审审理范围与明确时点；未明确部分不在本模型处理。"
     externalFacts := ["明确时点是否在一审辩论结束前及具体内容是否明确。"] },
   firstInstanceHearsSpecified⟩

/-- 一审审理明确部分须时点与内容明确并存。 -/
theorem firstInstanceHearsSpecified_iff (timely specified : FactStatus) :
    firstInstanceHearsSpecified timely specified = .established ↔
      timely = .established ∧ specified = .established := by
  simp [firstInstanceHearsSpecified, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def secondInstanceJointAdjudication
    (newContentOnAppeal bothPartiesAgree : FactStatus) : FactStatus :=
  FactStatus.all [newContentOnAppeal, bothPartiesAgree]

@[legal_model] def secondInstanceJointAdjudicationModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal, .systematic]
     supporting := [⟨art27p1, .relatedProvision, "第1款一审明确具体内容的基准。"⟩]
     conclusion := "二审另行主张一审未明确内容的，双方均同意时二审可以一并裁判；调解及另行起诉路径另计。"
     scopeNote := "仅核对二审一并裁判的合意条件，不强制调解或代替另行起诉告知。"
     externalFacts := ["二审新主张、自愿调解及双方同意一并审理的事实。"] },
   secondInstanceJointAdjudication⟩

/-- 二审一并裁判须存在新主张且双方均同意。 -/
theorem secondInstanceJointAdjudication_iff (newContent agree : FactStatus) :
    secondInstanceJointAdjudication newContent agree = .established ↔
      newContent = .established ∧ agree = .established := by
  simp [secondInstanceJointAdjudication, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] def appliesAmendedLaw
    (continuesAcrossAmendment occurredAfterAmendment : FactStatus) : FactStatus :=
  continuesAcrossAmendment.or occurredAfterAmendment

@[legal_model] def appliesAmendedLawModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art28
     methods := [.literal, .systematic]
     conclusion := "适用被诉侵权行为发生时的法律；行为在修改前发生并持续到修改后的，适用修改后法律。"
     scopeNote := "以持续到修改后或发生在修改后为修改后法适用条件；具体修改日与行为时点须外部核定。"
     externalFacts := ["法律修改生效日、被诉行为发生与持续期间。"] },
   appliesAmendedLaw⟩

/-- 持续到修改后或发生在修改后，任一成立即适用修改后法律。 -/
theorem appliesAmendedLaw_iff (continued after : FactStatus) :
    appliesAmendedLaw continued after = .established ↔
      continued = .established ∨ after = .established := by
  rw [appliesAmendedLaw, fs_or_established_iff]

/-! ## 六、行为保全、诉讼保密、刑事证据与赔偿程序（第15、19—25条） -/

@[legal_model] def behaviorPreservationConditions
    (attemptOrAct enforcementRiskOrOtherHarm irreparableHarm : FactStatus) : FactStatus :=
  attemptOrAct.and (enforcementRiskOrOtherHarm.or irreparableHarm)

@[legal_model] def behaviorPreservationConditionsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art15p1
     methods := [.literal]
     conclusion := "被申请人试图或已经不正当获取、披露、使用或允许使用商业秘密，且不保全难以执行、造成其他损害或难以弥补损害的，法院可裁定行为保全。"
     scopeNote := "仅核对第1款列明条件；是否裁定仍属法院裁量，不判断保全担保或范围。"
     externalFacts := ["被申请人行为、保全必要性与损害难以弥补性。"] },
   behaviorPreservationConditions⟩

/-- 行为保全条件须行为要件与两类危险之一并存。 -/
theorem behaviorPreservationConditions_iff (attempt risk irreparable : FactStatus) :
    behaviorPreservationConditions attempt risk irreparable = .established ↔
      attempt = .established ∧ (risk = .established ∨ irreparable = .established) := by
  simp [behaviorPreservationConditions, FactStatus.and_eq_established_iff,
    fs_or_established_iff]

@[legal_model] def urgentRulingWithin48 (urgent : FactStatus) (hours : Nat) : FactStatus :=
  match urgent with
  | .established => if hours ≤ 48 then .established else .negated
  | _ => .undetermined

@[legal_model] def urgentRulingWithin48Model : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := art15p2
     methods := [.literal]
     conclusion := "情况紧急的，法院应当在四十八小时内作出裁定。"
     scopeNote := "小时数由外部核定；非紧急情形不适用四十八小时特别期限，保持未定交由一般程序。"
     assumptions := ["按整小时数比较，不将起算时点或期间扣除规则内置。"]
     externalFacts := ["是否属于民事诉讼法规定的紧急情形、裁定实际作出时间。"] },
   urgentRulingWithin48⟩

/-- 紧急裁定须紧急成立且在四十八小时内作出。 -/
theorem urgentRulingWithin48_iff (urgent : FactStatus) (hours : Nat) :
    urgentRulingWithin48 urgent hours = .established ↔
      urgent = .established ∧ hours ≤ 48 := by
  cases urgent <;> by_cases h : hours ≤ 48 <;> simp [urgentRulingWithin48, h]

/-- 未认定紧急时不判断是否逾越特别期限，只有紧急成立且超过四十八小时才是否定。 -/
theorem urgentRulingWithin48_other_outcomes (urgent : FactStatus) (hours : Nat) :
    (urgentRulingWithin48 urgent hours = .undetermined ↔ urgent ≠ .established) ∧
    (urgentRulingWithin48 urgent hours = .negated ↔
      urgent = .established ∧ 48 < hours) := by
  cases urgent <;> by_cases h : hours ≤ 48 <;>
    simp [urgentRulingWithin48, h] <;> omega

/-- 超过四十八小时即不符合紧急裁定特别期限；四十八小时本身仍在期限内。 -/
theorem urgentRulingWithin48_boundary :
    urgentRulingWithin48 .established 48 = .established ∧
    urgentRulingWithin48 .established 49 = .negated := by decide

@[legal_model] def publicDisclosureValueRelevant (infringementCausedPublic : FactStatus) :
    FactStatus :=
  infringementCausedPublic

@[legal_model] def publicDisclosureValueRelevantModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art19p1
     methods := [.literal]
     conclusion := "侵权行为导致商业秘密为公众所知悉的，确定赔偿数额时可以考虑其商业价值。"
     scopeNote := "仅说明商业价值可被纳入考量，不自动确定赔偿数额或替代损失计算。"
     externalFacts := ["侵权行为与商业秘密公开之间的因果关系。"] },
   publicDisclosureValueRelevant⟩

/-- 侵权导致公开时，商业价值成为可考量的赔偿因素。 -/
theorem publicDisclosureValueRelevant_iff (caused : FactStatus) :
    publicDisclosureValueRelevant caused = .established ↔ caused = .established := by
  rfl

@[legal_model, legal_non_action] inductive CommercialValueFactor where
  | researchAndDevelopmentCost | implementationIncome | expectedBenefit | advantageDuration
  deriving DecidableEq, Repr

@[legal_model] def commercialValueFactors : LegalModel (List CommercialValueFactor) :=
  ⟨{ source := art19p2
     methods := [.literal]
     conclusion := "第19条第2款明列认定商业价值应考虑的四类因素。"
     scopeNote := "原文以“等因素”收尾，列举不封闭，各因素权重由法院认定。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["研发成本、实施收益、可得利益及竞争优势持续时间的具体证据。"] },
   [.researchAndDevelopmentCost, .implementationIncome, .expectedBenefit,
    .advantageDuration]⟩

@[legal_model] def commercialValueFactorsMapping :
    LegalModel.EnumerationMapping commercialValueFactors :=
  { entries := [
      ("研究开发成本", [.researchAndDevelopmentCost]),
      ("实施该项商业秘密的收益", [.implementationIncome]),
      ("可得利益", [.expectedBenefit]),
      ("可保持竞争优势的时间", [.advantageDuration]) ] }

/-- 第19条商业价值因素明列四项，保留开放兜底。 -/
theorem article19_factor_shape : commercialValueFactors.expected.length = 4 := by decide

@[legal_model] def licenseFeeReferenceRequested (requested : FactStatus) : FactStatus :=
  requested

@[legal_model] def licenseFeeReferenceRequestedModel : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art20p1
     methods := [.literal]
     conclusion := "权利人请求参照商业秘密许可使用费确定实际损失的，法院可结合许可及侵权因素确定。"
     scopeNote := "仅表达请求这一启动条件；许可性质、内容、履行及侵权情节等属于法院裁量因素，不设为全部前置门槛。"
     externalFacts := ["是否提出参照许可使用费的请求及各项裁量因素。"] },
   licenseFeeReferenceRequested⟩

/-- 提出参照许可使用费的请求是适用第1款方法的启动条件。 -/
theorem licenseFeeReferenceRequested_iff (requested : FactStatus) :
    licenseFeeReferenceRequested requested = .established ↔ requested = .established := by
  rfl

@[legal_model, legal_non_action] inductive DamagesFactor where
  | secretNature | commercialValue | researchAndDevelopmentCost | innovationDegree
  | competitiveAdvantage | subjectiveFault | infringementNature | circumstances | consequences
  deriving DecidableEq, Repr

@[legal_model] def damagesFactors : LegalModel (List DamagesFactor) :=
  ⟨{ source := art20p2
     methods := [.literal]
     conclusion := "第20条第2款明列依反不正当竞争法确定赔偿数额时可考虑的因素。"
     scopeNote := "各项为可考量因素，不设为赔偿成立要件；所援引旧法第17条第4款的现行条/款位置核对另见第20组模型。"
     assumptions := ["按原文列举顺序登记。"]
     externalFacts := ["各因素的具体证据及赔偿数额裁量。"] },
   [.secretNature, .commercialValue, .researchAndDevelopmentCost, .innovationDegree,
    .competitiveAdvantage, .subjectiveFault, .infringementNature, .circumstances,
    .consequences]⟩

@[legal_model] def damagesFactorsMapping : LegalModel.EnumerationMapping damagesFactors :=
  { entries := [
      ("商业秘密的性质", [.secretNature]),
      ("商业价值", [.commercialValue]),
      ("研究开发成本", [.researchAndDevelopmentCost]),
      ("创新程度", [.innovationDegree]),
      ("能带来的竞争优势", [.competitiveAdvantage]),
      ("侵权人的主观过错", [.subjectiveFault]),
      ("侵权行为的性质", [.infringementNature]),
      ("情节", [.circumstances]),
      ("后果", [.consequences]) ] }

/-- 第20条第2款裁量因素明列九项；不表示各项均为赔偿门槛。 -/
theorem article20_factor_shape : damagesFactors.expected.length = 9 := by decide

@[legal_model] def litigationConfidentialityMeasures
    (writtenApplication litigationActivity : FactStatus) : FactStatus :=
  FactStatus.all [writtenApplication, litigationActivity]

@[legal_model] def litigationConfidentialityMeasuresModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art21p1
     methods := [.literal]
     conclusion := "当事人或案外人书面申请对商业秘密证据材料采取保密措施的，法院应在保全、证据交换、质证、委托鉴定、询问、庭审等诉讼活动中采取必要措施。"
     scopeNote := "litigationActivity 表示处于法定或同类诉讼活动；必要措施的具体形式由法院裁量。"
     externalFacts := ["书面申请、所涉诉讼活动阶段及必要保密措施形式。"] },
   litigationConfidentialityMeasures⟩

/-- 书面申请且处于受涵盖诉讼活动时，应采取必要保密措施。 -/
theorem litigationConfidentialityMeasures_iff (application activity : FactStatus) :
    litigationConfidentialityMeasures application activity = .established ↔
      application = .established ∧ activity = .established := by
  simp [litigationConfidentialityMeasures, FactStatus.all, FactStatus.and_eq_established_iff]

@[legal_model] structure LitigationDisclosureSanctions where
  civilLiability : FactStatus
  compulsoryMeasure : FactStatus
  criminalLiability : FactStatus

@[legal_model] def litigationDisclosureSanctions
    (violatesMeasures compulsoryCondition crimeConstitutes : FactStatus) :
    LitigationDisclosureSanctions :=
  { civilLiability := violatesMeasures
    compulsoryMeasure := violatesMeasures.and compulsoryCondition
    criminalLiability := violatesMeasures.and crimeConstitutes }

@[legal_model] def litigationDisclosureSanctionsModel :
    LegalModel (FactStatus → FactStatus → FactStatus → LitigationDisclosureSanctions) :=
  ⟨{ source := art21p2
     methods := [.literal, .systematic]
     supporting := [⟨art21p1, .relatedProvision, "违反前款保密措施要求是第2款责任前提。"⟩]
     conclusion := "违反保密措施要求的，应依法承担民事责任；构成民诉法第一百一十一条情形的可采取强制措施；构成犯罪的追究刑事责任。"
     scopeNote := "三类法律后果分别列示；是否构成强制措施情形或犯罪由有权机关认定。"
     externalFacts := ["违反保密措施行为、民诉法第一百一十一条情形及犯罪构成。"] },
   litigationDisclosureSanctions⟩

/-- 违反保密措施分别触发民事责任，并在相应条件下触发强制措施或刑事责任。 -/
theorem litigationDisclosureSanctions_spec (violates compulsory crime : FactStatus) :
    let s := litigationDisclosureSanctions violates compulsory crime
    s.civilLiability = violates ∧
    (s.compulsoryMeasure = .established ↔
      violates = .established ∧ compulsory = .established) ∧
    (s.criminalLiability = .established ↔
      violates = .established ∧ crime = .established) := by
  simp [litigationDisclosureSanctions, FactStatus.and_eq_established_iff]

@[legal_model] def criminalEvidenceCollectionAllowed
    (heldByAuthorities relatedToInfringement objectiveInability applicationMade
      noCriminalImpact : FactStatus) : FactStatus :=
  FactStatus.all [heldByAuthorities, relatedToInfringement, objectiveInability,
    applicationMade, noCriminalImpact]

@[legal_model] def criminalEvidenceCollectionAllowedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art22p2
     methods := [.literal, .systematic]
     supporting := [⟨art22p1, .relatedProvision, "刑事诉讼中形成的证据在民事案件中应全面客观审查。"⟩]
     conclusion := "公安、检察或法院保存的关联证据，当事人及诉讼代理人因客观原因不能自行收集并申请调查收集的，法院应准许，但可能影响正在进行的刑事诉讼程序的除外。"
     scopeNote := "仅核对调取证据的准许条件；第1款证据审查标准未被自动替代。"
     externalFacts := ["证据保存机关、关联性、客观不能自行收集、申请及对刑事诉讼程序的影响。"] },
   criminalEvidenceCollectionAllowed⟩

/-- 准许调查收集须五项条件并存，包括不影响正在进行的刑事诉讼程序。 -/
theorem criminalEvidenceCollectionAllowed_iff (held related inability application noImpact :
    FactStatus) :
    criminalEvidenceCollectionAllowed held related inability application noImpact =
      .established ↔
      held = .established ∧ related = .established ∧ inability = .established ∧
      application = .established ∧ noImpact = .established := by
  simp [criminalEvidenceCollectionAllowed, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def criminalJudgmentBasisSupported
    (effectiveJudgment sameInfringement claimsBasis : FactStatus) : FactStatus :=
  FactStatus.all [effectiveJudgment, sameInfringement, claimsBasis]

@[legal_model] def criminalJudgmentBasisSupportedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art23
     methods := [.literal]
     conclusion := "当事人主张依据生效刑事裁判认定的实际损失或违法所得确定同一侵权行为民事赔偿数额的，法院应予支持。"
     scopeNote := "仅核对同一侵权行为与生效刑事裁判前提；不判断刑事认定数额是否合理或是否需另行鉴定。"
     externalFacts := ["刑事裁判生效、同一侵犯商业秘密行为及当事人主张。"] },
   criminalJudgmentBasisSupported⟩

/-- 生效刑事裁判作为民事赔偿依据须同一行为且当事人主张。 -/
theorem criminalJudgmentBasisSupported_iff (effective same claims : FactStatus) :
    criminalJudgmentBasisSupported effective same claims = .established ↔
      effective = .established ∧ same = .established ∧ claims = .established := by
  simp [criminalJudgmentBasisSupported, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def accountBookOrderAvailable
    (preliminaryEvidence booksControlled applicationMade : FactStatus) : FactStatus :=
  FactStatus.all [preliminaryEvidence, booksControlled, applicationMade]

@[legal_model] def accountBookOrderAvailableModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art24
     methods := [.literal]
     conclusion := "权利人提供侵权获利初步证据、相关账簿资料由侵权人掌握并申请的，法院可责令侵权人提供。"
     scopeNote := "仅核对责令提供账簿资料的条件；法院仍可裁量是否责令。"
     externalFacts := ["初步证据、账簿资料由侵权人掌握及申请事实。"] },
   accountBookOrderAvailable⟩

/-- 责令提供账簿资料须初步证据、侵权人掌握及申请三项并存。 -/
theorem accountBookOrderAvailable_iff (preliminary controlled application : FactStatus) :
    accountBookOrderAvailable preliminary controlled application = .established ↔
      preliminary = .established ∧ controlled = .established ∧
      application = .established := by
  simp [accountBookOrderAvailable, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def adverseProfitInference
    (orderIssued noJustification refusesOrFalse : FactStatus) : FactStatus :=
  FactStatus.all [orderIssued, noJustification, refusesOrFalse]

@[legal_model] def adverseProfitInferenceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art24
     methods := [.literal, .systematic]
     supporting := [⟨art24, .relatedProvision, "同一第24条后段规定证据妨碍的后果；来源定位相同。"⟩]
     conclusion := "侵权人无正当理由拒不提供或不如实提供的，法院可根据权利人主张和证据认定侵权获利。"
     scopeNote := "仅核对不利推定的触发条件，不固定推定数额；‘正当理由’由法院判断。"
     externalFacts := ["责令已作出、无正当理由及拒不提供或不如实提供事实。"] },
   adverseProfitInference⟩

/-- 不利推定须责令、无正当理由及拒不/不如实提供三项并存。 -/
theorem adverseProfitInference_iff (order noReason refuse : FactStatus) :
    adverseProfitInference order noReason refuse = .established ↔
      order = .established ∧ noReason = .established ∧ refuse = .established := by
  simp [adverseProfitInference, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

@[legal_model] def civilSuspensionSupported
    (relatedCriminalPending requestMade heardOpinion necessaryBasis : FactStatus) :
    FactStatus :=
  FactStatus.all [relatedCriminalPending, requestMade, heardOpinion, necessaryBasis]

@[legal_model] def civilSuspensionSupportedModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25
     methods := [.literal]
     conclusion := "当事人以同一行为刑事案件未审结请求中止民事案件，法院听取意见后认为必须以刑事结果为依据的，应予支持。"
     scopeNote := "并非所有刑民并行案件都中止；必要性由法院判断。"
     externalFacts := ["刑事案件同一行为且未审结、当事人请求、听取意见及以刑事结果为必要依据。"] },
   civilSuspensionSupported⟩

/-- 中止审理须同一刑事案件未结、请求、听取意见及必要性并存。 -/
theorem civilSuspensionSupported_iff (pending request heard necessary : FactStatus) :
    civilSuspensionSupported pending request heard necessary = .established ↔
      pending = .established ∧ request = .established ∧ heard = .established ∧
      necessary = .established := by
  simp [civilSuspensionSupported, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_established]

/-! ## 七、旧版《反不正当竞争法》条/款援引的现行位置核对（防误报，不作缺陷入库） -/

/-- 按现行2025年修订版（2025-10-15施行）的条/款计数核对所指条款位置是否存在。
已知第9条2款、第17条1款、第32条1款；其他条号未在本模型内核定，返回未定。 -/
@[legal_model] def currentAULClauseExists (article paragraph : Nat) : FactStatus :=
  match article with
  | 9 => .ofBool (decide (1 ≤ paragraph ∧ paragraph ≤ 2))
  | 17 => .ofBool (decide (paragraph = 1))
  | 32 => .ofBool (decide (paragraph = 1))
  | _ => .undetermined

@[legal_model] def currentAULClauseExistsModel : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := art1p1
     methods := [.literal, .systematic]
     supporting := [⟨art1p2, .relatedProvision, "第1条第2款同样援引旧法第9条第4款。"⟩,
       ⟨art3, .relatedProvision, "第3条援引旧法第9条第4款。"⟩,
       ⟨art5p1, .relatedProvision, "第5条援引旧法第9条第4款。"⟩,
       ⟨art7p1, .relatedProvision, "第7条援引旧法第9条第4款。"⟩,
       ⟨art11, .relatedProvision, "第11条援引旧法第9条第3款。"⟩,
       ⟨art13p1, .relatedProvision, "第13条援引旧法第32条第2款。"⟩,
       ⟨art20p2, .relatedProvision, "第20条援引旧法第17条第4款。"⟩]
     conclusion := "按现行2025年修订反不正当竞争法的条/款结构，司法解释所援引的第9条第4款、第9条第3款、第32条第2款、第17条第4款均不存在对应款项位置；现行反法第9条仅2款、第17条仅1款、第32条仅1款。"
     scopeNote := "防误报：本模型只登记条/款位置的存在性核对，不判断司法解释实质规则是否仍可沿用或应如何体系解释，不认定为 legislativeDefect，不作为缺陷入库，待法学复核。现行反法第39条证明责任模型另见 TradeSecretBurdens.lean，其衔接须独立 Norm/法学复核。"
     assumptions := ["现行反不正当竞争法2025年修订版于2025-10-15施行，第9条2款、第17条1款、第32条1款；未核定条号返回未定。"]
     externalFacts := ["法源修订时间、条/款结构及实质规则衔接的法学解释。"] },
   currentAULClauseExists⟩

/-- 按现行2025年版条款计数，司法解释第1、3、5、7、11、13、20条援引的旧款位置均不存在；防误报，不作为缺陷入库，待法学复核，不等于实质规则失效。 -/
theorem old_reference_paragraphs_missing :
    currentAULClauseExists 9 4 = .negated ∧
    currentAULClauseExists 9 3 = .negated ∧
    currentAULClauseExists 32 2 = .negated ∧
    currentAULClauseExists 17 4 = .negated := by decide

/-- 现行2025年版中仍存在的对应低款可作为体系解释参照；防误报，不作为缺陷入库，待法学复核。 -/
theorem current_reference_paragraphs_present :
    currentAULClauseExists 9 2 = .established ∧
    currentAULClauseExists 17 1 = .established ∧
    currentAULClauseExists 32 1 = .established := by decide

/-- 未在模型内核定条款数的其他条号保持未定，不从缺失模型推定存在或不存在。 -/
theorem other_article_clause_unknown (article paragraph : Nat)
    (h9 : article ≠ 9) (h17 : article ≠ 17) (h32 : article ≠ 32) :
    currentAULClauseExists article paragraph = .undetermined := by
  unfold currentAULClauseExists
  split
  · exact absurd rfl h9
  · exact absurd rfl h17
  · exact absurd rfl h32
  · rfl

/-! ## 八、合成回归对照 -/

/-- 三要件合成对照：只改变一项事实时分别出现成立、否定和未定。 -/
theorem tradeSecret_examples :
    let ok : TradeSecretElements :=
      ⟨.established, .established, .established, .established⟩
    tradeSecretEstablished ok = .established ∧
    tradeSecretEstablished { ok with confidentialityMeasures := .negated } = .negated ∧
    tradeSecretEstablished { ok with notPublic := .undetermined } = .undetermined := by decide

/-- 第6条保密措施合成对照：正常充分性缺证保持未定，任一项成立且充分则成立。 -/
theorem measures_examples :
    let g : MeasureCategory → FactStatus := fun c =>
      if c = .deviceControl then .established else .negated
    article6MeasureSufficient .established g = .established ∧
    article6MeasureSufficient .undetermined g = .undetermined ∧
    article6MeasureSufficient .established (fun _ => .negated) = .negated := by
  decide

/-- 反向工程抗辩合成对照：先有不正当获取时即使反向工程成立也被阻断。 -/
theorem reverse_examples :
    lawfulSourceDefense .negated .established .established = .negated ∧
    lawfulSourceDefense .negated .established .negated = .established ∧
    lawfulSourceDefense .established .established .established = .established ∧
    lawfulSourceDefense .negated .established .undetermined = .undetermined := by
  decide

/-! ## 第4、14条：列举入口、裁判及反向工程取得 -/
@[legal_model] def reverseObtained : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14p2
     methods := [.literal, .systematic]
     supporting := [⟨art14p1, .relatedProvision, "取得的信息与被诉侵权信息关联。"⟩]
     conclusion := "公开渠道产品经技术手段拆卸测绘分析等取得有关技术信息，且该信息为被诉侵权信息。"
     scopeNote := "取得结果和与被诉信息的关联分别核实；不裁定侵权。"
     externalFacts := ["产品来源、技术手段、拆卸测绘分析、信息取得及被诉信息关联。"] },
   fun s t a g i => s.and (t.and (a.and (g.and i)))⟩

@[legal_model] def reverseDefenseDetailed : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14p1
     methods := [.literal, .systematic]
     supporting := [⟨art14p2, .relatedProvision, "反向工程定义和取得结果。"⟩,
       ⟨art14p3, .relatedProvision, "先不正当获取后以反向工程抗辩不予支持。"⟩]
     conclusion := "反向工程取得被诉信息且第3款排除情形不存在时，该路径成立。"
     scopeNote := "先后与不正当获取外部认定；未知不等于不存在；不判断自行开发路径。"
     externalFacts := ["各反向工程事实、信息关联及先行不正当获取。"] },
   fun s t a g i p => (reverseObtained.expected s t a g i).and p.not⟩

@[legal_model] def publicDiscretionBoundary : LegalModel
    ((PublicKnowledgeGround → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art4p1
     methods := [.literal]
     conclusion := "并列给出五项列举情形入口和外部裁判结果。"
     scopeNote := "入口否定不代表信息非公知；裁判结果不由模型推定，亦可能依据其他材料。"
     externalFacts := ["五项公开情形及法院对该信息的裁判认定。"] },
   fun grounds decision => (publiclyKnown grounds, decision)⟩

theorem reverseObtained_established_iff (s t a g i : FactStatus) :
    reverseObtained.expected s t a g i = .established ↔
      s = .established ∧ t = .established ∧ a = .established ∧
        g = .established ∧ i = .established := by
  simp [reverseObtained, FactStatus.and_eq_established_iff]

theorem reverseObtained_negated_iff (s t a g i : FactStatus) :
    reverseObtained.expected s t a g i = .negated ↔
      s = .negated ∨ t = .negated ∨ a = .negated ∨ g = .negated ∨ i = .negated := by
  simp [reverseObtained, FactStatus.and_eq_negated_iff]

theorem reverseDefenseDetailed_established_iff (s t a g i p : FactStatus) :
    reverseDefenseDetailed.expected s t a g i p = .established ↔
      s = .established ∧ t = .established ∧ a = .established ∧
        g = .established ∧ i = .established ∧ p = .negated := by
  simp [reverseDefenseDetailed, reverseObtained, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc]

theorem reverseDefenseDetailed_negated_iff (s t a g i p : FactStatus) :
    reverseDefenseDetailed.expected s t a g i p = .negated ↔
      s = .negated ∨ t = .negated ∨ a = .negated ∨ g = .negated ∨
        i = .negated ∨ p = .established := by
  simp [reverseDefenseDetailed, reverseObtained, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc]

theorem publicDiscretionBoundary_spec (f : PublicKnowledgeGround → FactStatus) (d : FactStatus) :
    ((publicDiscretionBoundary.expected f d).1 = .established ↔
      f .generalCustomOrIndustryPractice = .established ∨
      f .observableFromListedProduct = .established ∨
      f .publicPublicationOrMedia = .established ∨
      f .publicReportExhibition = .established ∨ f .otherPublicChannel = .established) ∧
    ((publicDiscretionBoundary.expected f d).2 = d) := by
  exact ⟨publiclyKnown_iff f, rfl⟩

theorem publicDiscretionBoundary_negated_iff (f : PublicKnowledgeGround → FactStatus) (d : FactStatus) :
    (publicDiscretionBoundary.expected f d).1 = .negated ↔
      f .generalCustomOrIndustryPractice = .negated ∧
      f .observableFromListedProduct = .negated ∧
      f .publicPublicationOrMedia = .negated ∧
      f .publicReportExhibition = .negated ∧ f .otherPublicChannel = .negated := by
  simp [publicDiscretionBoundary, publiclyKnown, FactStatus.or_eq_negated_iff, and_assoc]

/-- 与成立和否定规格合用，逐一覆盖所有未定情形。 -/
@[legal_auxiliary "三值事实状态的通用互斥穷尽等价式，不涉及具体法律判断"]
theorem detailedStatus_undetermined (x : FactStatus) :
    x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by
  cases x <;> decide

example : reverseObtained.reading.source = art14p2 ∧
    reverseDefenseDetailed.reading.source = art14p1 ∧
    publicDiscretionBoundary.reading.source = art4p1 := by exact ⟨rfl, rfl, rfl⟩

example : art14p1.quotation = "通过自行开发研制或者反向工程获得被诉侵权信息的，人民法院应当认定不属于反不正当竞争法第九条规定的侵犯商业秘密行为。" ∧
    art14p2.quotation = "前款所称的反向工程，是指通过技术手段对从公开渠道取得的产品进行拆卸、测绘、分析等而获得该产品的有关技术信息。" ∧
    art14p3.quotation = "被诉侵权人以不正当手段获取权利人的商业秘密后，又以反向工程为由主张未侵犯商业秘密的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl⟩

example : reverseObtained.expected .established .established .established .negated .established = .negated := by decide
example : reverseDefenseDetailed.expected .established .established .established .established .established .undetermined = .undetermined := by decide
example : (publicDiscretionBoundary.expected (fun _ => .established) .undetermined).2 = .undetermined := by decide

/-- 对所有事实组合保留待核结果；否定不是缺证的默认值。 -/
theorem customerClaimSucceeds_undetermined_iff (sole full : FactStatus) :
    customerClaimSucceeds sole full = .undetermined ↔
      (full = .undetermined ∧ sole ≠ .established) ∨
      (sole = .undetermined ∧ full ≠ .negated) := by
  cases sole <;> cases full <;> decide

/-- 第九条所有自然数款号的结构，包含零和上界外的输入。 -/
theorem currentAULClauseExists_article9 (p : Nat) :
    currentAULClauseExists 9 p = .ofBool (decide (1 ≤ p ∧ p ≤ 2)) := by rfl

/-- 既有来源组合的逐值契约，不改变自行开发与先前获取的法律评价。 -/
theorem lawfulSourceDefense_all (i r p : FactStatus) :
    lawfulSourceDefense i r p = i.or (r.and p.not) := by rfl

example : art1p1.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (1 : ArticleId), "1"⟩ := by rfl

example : art1p2.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (1 : ArticleId), "2"⟩ := by rfl

example : art1p3.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (1 : ArticleId), "3"⟩ := by rfl

example : art2p1.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (2 : ArticleId), "1"⟩ := by rfl

example : art2p2.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (2 : ArticleId), "2"⟩ := by rfl

example : art3.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (3 : ArticleId), "1"⟩ := by rfl

example : art4p1.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (4 : ArticleId), "1"⟩ := by rfl

example : art4p2.provision = ⟨.pending "spc-trade-secret-interp-2020"
    "最高人民法院关于审理侵犯商业秘密民事案件适用法律若干问题的规定",
    "2020-09-12", (4 : ArticleId), "2"⟩ := by rfl

end CnLaw.Semantics.TradeSecretInterpretation
