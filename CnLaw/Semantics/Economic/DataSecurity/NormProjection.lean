import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国数据安全法（2021-06-10 通过，2021-09-01 施行）原文—规则逐段对照投影

https://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311888.html

本模块用 `.mappedText` 对应第1至55条各款和规则模型引用的句段。字符映射只说明原文覆盖范围。
抽取记录与业务模型的语义对应仍须单独核验。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.NormProjection
open CnLaw CnLaw.Organization

/-- 第1条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt1p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt1p1Q1Scope : LegalModel (List NvArt1p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 1) "1"
    "为了规范数据处理活动，保障数据安全，促进数据开发利用，保护个人、组织的合法权益，维护国家主权、安全和发展利益，制定本法。").literalModel
    "对应第1条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt1p1Q1Mapping : LegalModel.EnumerationMapping nvArt1p1Q1Scope :=
  nvArt1p1Q1Scope.mapSingle "为了规范数据处理活动，保障数据安全，促进数据开发利用，保护个人、组织的合法权益，维护国家主权、安全和发展利益，制定本法。"

/-- 第2条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt2p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt2p1Q1Scope : LegalModel (List NvArt2p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 2) "1"
    "在中华人民共和国境内开展数据处理活动及其安全监管，适用本法。").literalModel
    "对应第2条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt2p1Q1Mapping : LegalModel.EnumerationMapping nvArt2p1Q1Scope :=
  nvArt2p1Q1Scope.mapSingle "在中华人民共和国境内开展数据处理活动及其安全监管，适用本法。"

/-- 第2条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt2p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt2p2Q1Scope : LegalModel (List NvArt2p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 2) "2"
    "在中华人民共和国境外开展数据处理活动，损害中华人民共和国国家安全、公共利益或者公民、组织合法权益的，依法追究法律责任。").literalModel
    "对应第2条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt2p2Q1Mapping : LegalModel.EnumerationMapping nvArt2p2Q1Scope :=
  nvArt2p2Q1Scope.mapSingle "在中华人民共和国境外开展数据处理活动，损害中华人民共和国国家安全、公共利益或者公民、组织合法权益的，依法追究法律责任。"

/-- 第3条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt3p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt3p1Q1Scope : LegalModel (List NvArt3p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 3) "1"
    "本法所称数据，是指任何以电子或者其他方式对信息的记录。").literalModel
    "对应第3条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt3p1Q1Mapping : LegalModel.EnumerationMapping nvArt3p1Q1Scope :=
  nvArt3p1Q1Scope.mapSingle "本法所称数据，是指任何以电子或者其他方式对信息的记录。"

/-- 第3条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt3p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt3p2Q1Scope : LegalModel (List NvArt3p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 3) "2"
    "数据处理，包括数据的收集、存储、使用、加工、传输、提供、公开等。").literalModel
    "对应第3条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt3p2Q1Mapping : LegalModel.EnumerationMapping nvArt3p2Q1Scope :=
  nvArt3p2Q1Scope.mapSingle "数据处理，包括数据的收集、存储、使用、加工、传输、提供、公开等。"

/-- 第3条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt3p3Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt3p3Q1Scope : LegalModel (List NvArt3p3Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 3) "3"
    "数据安全，是指通过采取必要措施，确保数据处于有效保护和合法利用的状态，以及具备保障持续安全状态的能力。").literalModel
    "对应第3条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt3p3Q1Mapping : LegalModel.EnumerationMapping nvArt3p3Q1Scope :=
  nvArt3p3Q1Scope.mapSingle "数据安全，是指通过采取必要措施，确保数据处于有效保护和合法利用的状态，以及具备保障持续安全状态的能力。"

/-- 第4条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt4p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt4p1Q1Scope : LegalModel (List NvArt4p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 4) "1"
    "维护数据安全，应当坚持总体国家安全观，建立健全数据安全治理体系，提高数据安全保障能力。").literalModel
    "对应第4条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt4p1Q1Mapping : LegalModel.EnumerationMapping nvArt4p1Q1Scope :=
  nvArt4p1Q1Scope.mapSingle "维护数据安全，应当坚持总体国家安全观，建立健全数据安全治理体系，提高数据安全保障能力。"

/-- 第5条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt5p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt5p1Q1Scope : LegalModel (List NvArt5p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 5) "1"
    "中央国家安全领导机构负责国家数据安全工作的决策和议事协调，研究制定、指导实施国家数据安全战略和有关重大方针政策，统筹协调国家数据安全的重大事项和重要工作，建立国家数据安全工作协调机制。").literalModel
    "对应第5条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt5p1Q1Mapping : LegalModel.EnumerationMapping nvArt5p1Q1Scope :=
  nvArt5p1Q1Scope.mapSingle "中央国家安全领导机构负责国家数据安全工作的决策和议事协调，研究制定、指导实施国家数据安全战略和有关重大方针政策，统筹协调国家数据安全的重大事项和重要工作，建立国家数据安全工作协调机制。"

/-- 第6条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt6p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt6p1Q1Scope : LegalModel (List NvArt6p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 6) "1"
    "各地区、各部门对本地区、本部门工作中收集和产生的数据及数据安全负责。").literalModel
    "对应第6条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt6p1Q1Mapping : LegalModel.EnumerationMapping nvArt6p1Q1Scope :=
  nvArt6p1Q1Scope.mapSingle "各地区、各部门对本地区、本部门工作中收集和产生的数据及数据安全负责。"

/-- 第6条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt6p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt6p2Q1Scope : LegalModel (List NvArt6p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 6) "2"
    "工业、电信、交通、金融、自然资源、卫生健康、教育、科技等主管部门承担本行业、本领域数据安全监管职责。").literalModel
    "对应第6条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt6p2Q1Mapping : LegalModel.EnumerationMapping nvArt6p2Q1Scope :=
  nvArt6p2Q1Scope.mapSingle "工业、电信、交通、金融、自然资源、卫生健康、教育、科技等主管部门承担本行业、本领域数据安全监管职责。"

/-- 第6条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt6p3Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt6p3Q1Scope : LegalModel (List NvArt6p3Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 6) "3"
    "公安机关、国家安全机关等依照本法和有关法律、行政法规的规定，在各自职责范围内承担数据安全监管职责。").literalModel
    "对应第6条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt6p3Q1Mapping : LegalModel.EnumerationMapping nvArt6p3Q1Scope :=
  nvArt6p3Q1Scope.mapSingle "公安机关、国家安全机关等依照本法和有关法律、行政法规的规定，在各自职责范围内承担数据安全监管职责。"

/-- 第6条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt6p4Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt6p4Q1Scope : LegalModel (List NvArt6p4Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 6) "4"
    "国家网信部门依照本法和有关法律、行政法规的规定，负责统筹协调网络数据安全和相关监管工作。").literalModel
    "对应第6条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt6p4Q1Mapping : LegalModel.EnumerationMapping nvArt6p4Q1Scope :=
  nvArt6p4Q1Scope.mapSingle "国家网信部门依照本法和有关法律、行政法规的规定，负责统筹协调网络数据安全和相关监管工作。"

/-- 第7条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt7p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt7p1Q1Scope : LegalModel (List NvArt7p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 7) "1"
    "国家保护个人、组织与数据有关的权益，鼓励数据依法合理有效利用，保障数据依法有序自由流动，促进以数据为关键要素的数字经济发展。").literalModel
    "对应第7条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt7p1Q1Mapping : LegalModel.EnumerationMapping nvArt7p1Q1Scope :=
  nvArt7p1Q1Scope.mapSingle "国家保护个人、组织与数据有关的权益，鼓励数据依法合理有效利用，保障数据依法有序自由流动，促进以数据为关键要素的数字经济发展。"

/-- 第8条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt8p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt8p1Q1Scope : LegalModel (List NvArt8p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 8) "1"
    "开展数据处理活动，应当遵守法律、法规，尊重社会公德和伦理，遵守商业道德和职业道德，诚实守信，履行数据安全保护义务，承担社会责任，不得危害国家安全、公共利益，不得损害个人、组织的合法权益。").literalModel
    "对应第8条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt8p1Q1Mapping : LegalModel.EnumerationMapping nvArt8p1Q1Scope :=
  nvArt8p1Q1Scope.mapSingle "开展数据处理活动，应当遵守法律、法规，尊重社会公德和伦理，遵守商业道德和职业道德，诚实守信，履行数据安全保护义务，承担社会责任，不得危害国家安全、公共利益，不得损害个人、组织的合法权益。"

/-- 第9条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt9p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt9p1Q1Scope : LegalModel (List NvArt9p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 9) "1"
    "国家支持开展数据安全知识宣传普及，提高全社会的数据安全保护意识和水平，推动有关部门、行业组织、科研机构、企业、个人等共同参与数据安全保护工作，形成全社会共同维护数据安全和促进发展的良好环境。").literalModel
    "对应第9条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt9p1Q1Mapping : LegalModel.EnumerationMapping nvArt9p1Q1Scope :=
  nvArt9p1Q1Scope.mapSingle "国家支持开展数据安全知识宣传普及，提高全社会的数据安全保护意识和水平，推动有关部门、行业组织、科研机构、企业、个人等共同参与数据安全保护工作，形成全社会共同维护数据安全和促进发展的良好环境。"

/-- 第10条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt10p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt10p1Q1Scope : LegalModel (List NvArt10p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 10) "1"
    "相关行业组织按照章程，依法制定数据安全行为规范和团体标准，加强行业自律，指导会员加强数据安全保护，提高数据安全保护水平，促进行业健康发展。").literalModel
    "对应第10条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt10p1Q1Mapping : LegalModel.EnumerationMapping nvArt10p1Q1Scope :=
  nvArt10p1Q1Scope.mapSingle "相关行业组织按照章程，依法制定数据安全行为规范和团体标准，加强行业自律，指导会员加强数据安全保护，提高数据安全保护水平，促进行业健康发展。"

/-- 第11条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt11p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt11p1Q1Scope : LegalModel (List NvArt11p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 11) "1"
    "国家积极开展数据安全治理、数据开发利用等领域的国际交流与合作，参与数据安全相关国际规则和标准的制定，促进数据跨境安全、自由流动。").literalModel
    "对应第11条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt11p1Q1Mapping : LegalModel.EnumerationMapping nvArt11p1Q1Scope :=
  nvArt11p1Q1Scope.mapSingle "国家积极开展数据安全治理、数据开发利用等领域的国际交流与合作，参与数据安全相关国际规则和标准的制定，促进数据跨境安全、自由流动。"

/-- 第12条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt12p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt12p1Q1Scope : LegalModel (List NvArt12p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 12) "1"
    "任何个人、组织都有权对违反本法规定的行为向有关主管部门投诉、举报。收到投诉、举报的部门应当及时依法处理。").literalModel
    "对应第12条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt12p1Q1Mapping : LegalModel.EnumerationMapping nvArt12p1Q1Scope :=
  nvArt12p1Q1Scope.mapSingle "任何个人、组织都有权对违反本法规定的行为向有关主管部门投诉、举报。收到投诉、举报的部门应当及时依法处理。"

/-- 第12条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt12p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt12p2Q1Scope : LegalModel (List NvArt12p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 12) "2"
    "有关主管部门应当对投诉、举报人的相关信息予以保密，保护投诉、举报人的合法权益。").literalModel
    "对应第12条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt12p2Q1Mapping : LegalModel.EnumerationMapping nvArt12p2Q1Scope :=
  nvArt12p2Q1Scope.mapSingle "有关主管部门应当对投诉、举报人的相关信息予以保密，保护投诉、举报人的合法权益。"

/-- 第13条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt13p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt13p1Q1Scope : LegalModel (List NvArt13p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 13) "1"
    "国家统筹发展和安全，坚持以数据开发利用和产业发展促进数据安全，以数据安全保障数据开发利用和产业发展。").literalModel
    "对应第13条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt13p1Q1Mapping : LegalModel.EnumerationMapping nvArt13p1Q1Scope :=
  nvArt13p1Q1Scope.mapSingle "国家统筹发展和安全，坚持以数据开发利用和产业发展促进数据安全，以数据安全保障数据开发利用和产业发展。"

/-- 第14条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt14p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt14p1Q1Scope : LegalModel (List NvArt14p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 14) "1"
    "国家实施大数据战略，推进数据基础设施建设，鼓励和支持数据在各行业、各领域的创新应用。").literalModel
    "对应第14条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt14p1Q1Mapping : LegalModel.EnumerationMapping nvArt14p1Q1Scope :=
  nvArt14p1Q1Scope.mapSingle "国家实施大数据战略，推进数据基础设施建设，鼓励和支持数据在各行业、各领域的创新应用。"

/-- 第14条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt14p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt14p2Q1Scope : LegalModel (List NvArt14p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 14) "2"
    "省级以上人民政府应当将数字经济发展纳入本级国民经济和社会发展规划，并根据需要制定数字经济发展规划。").literalModel
    "对应第14条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt14p2Q1Mapping : LegalModel.EnumerationMapping nvArt14p2Q1Scope :=
  nvArt14p2Q1Scope.mapSingle "省级以上人民政府应当将数字经济发展纳入本级国民经济和社会发展规划，并根据需要制定数字经济发展规划。"

/-- 第15条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt15p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt15p1Q1Scope : LegalModel (List NvArt15p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 15) "1"
    "国家支持开发利用数据提升公共服务的智能化水平。提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。").literalModel
    "对应第15条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt15p1Q1Mapping : LegalModel.EnumerationMapping nvArt15p1Q1Scope :=
  nvArt15p1Q1Scope.mapSingle "国家支持开发利用数据提升公共服务的智能化水平。提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。"

/-- 第15条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt15p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt15p1Q2Scope : LegalModel (List NvArt15p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 15) "1"
    "提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。").literalModel
    "对应第15条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt15p1Q2Mapping : LegalModel.EnumerationMapping nvArt15p1Q2Scope :=
  nvArt15p1Q2Scope.mapSingle "提供智能化公共服务，应当充分考虑老年人、残疾人的需求，避免对老年人、残疾人的日常生活造成障碍。"

/-- 第16条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt16p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt16p1Q1Scope : LegalModel (List NvArt16p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 16) "1"
    "国家支持数据开发利用和数据安全技术研究，鼓励数据开发利用和数据安全等领域的技术推广和商业创新，培育、发展数据开发利用和数据安全产品、产业体系。").literalModel
    "对应第16条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt16p1Q1Mapping : LegalModel.EnumerationMapping nvArt16p1Q1Scope :=
  nvArt16p1Q1Scope.mapSingle "国家支持数据开发利用和数据安全技术研究，鼓励数据开发利用和数据安全等领域的技术推广和商业创新，培育、发展数据开发利用和数据安全产品、产业体系。"

/-- 第17条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt17p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt17p1Q1Scope : LegalModel (List NvArt17p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 17) "1"
    "国家推进数据开发利用技术和数据安全标准体系建设。国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准。国家支持企业、社会团体和教育、科研机构等参与标准制定。").literalModel
    "对应第17条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt17p1Q1Mapping : LegalModel.EnumerationMapping nvArt17p1Q1Scope :=
  nvArt17p1Q1Scope.mapSingle "国家推进数据开发利用技术和数据安全标准体系建设。国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准。国家支持企业、社会团体和教育、科研机构等参与标准制定。"

/-- 第17条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt17p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt17p1Q2Scope : LegalModel (List NvArt17p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 17) "1"
    "国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准。").literalModel
    "对应第17条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt17p1Q2Mapping : LegalModel.EnumerationMapping nvArt17p1Q2Scope :=
  nvArt17p1Q2Scope.mapSingle "国务院标准化行政主管部门和国务院有关部门根据各自的职责，组织制定并适时修订有关数据开发利用技术、产品和数据安全相关标准。"

/-- 第17条引文片段 3 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt17p1Q3Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt17p1Q3Scope : LegalModel (List NvArt17p1Q3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 17) "1"
    "国家支持企业、社会团体和教育、科研机构等参与标准制定。").literalModel
    "对应第17条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt17p1Q3Mapping : LegalModel.EnumerationMapping nvArt17p1Q3Scope :=
  nvArt17p1Q3Scope.mapSingle "国家支持企业、社会团体和教育、科研机构等参与标准制定。"

/-- 第18条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt18p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt18p1Q1Scope : LegalModel (List NvArt18p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 18) "1"
    "国家促进数据安全检测评估、认证等服务的发展，支持数据安全检测评估、认证等专业机构依法开展服务活动。").literalModel
    "对应第18条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt18p1Q1Mapping : LegalModel.EnumerationMapping nvArt18p1Q1Scope :=
  nvArt18p1Q1Scope.mapSingle "国家促进数据安全检测评估、认证等服务的发展，支持数据安全检测评估、认证等专业机构依法开展服务活动。"

/-- 第18条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt18p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt18p2Q1Scope : LegalModel (List NvArt18p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 18) "2"
    "国家支持有关部门、行业组织、企业、教育和科研机构、有关专业机构等在数据安全风险评估、防范、处置等方面开展协作。").literalModel
    "对应第18条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt18p2Q1Mapping : LegalModel.EnumerationMapping nvArt18p2Q1Scope :=
  nvArt18p2Q1Scope.mapSingle "国家支持有关部门、行业组织、企业、教育和科研机构、有关专业机构等在数据安全风险评估、防范、处置等方面开展协作。"

/-- 第19条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt19p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt19p1Q1Scope : LegalModel (List NvArt19p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 19) "1"
    "国家建立健全数据交易管理制度，规范数据交易行为，培育数据交易市场。").literalModel
    "对应第19条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt19p1Q1Mapping : LegalModel.EnumerationMapping nvArt19p1Q1Scope :=
  nvArt19p1Q1Scope.mapSingle "国家建立健全数据交易管理制度，规范数据交易行为，培育数据交易市场。"

/-- 第20条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt20p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt20p1Q1Scope : LegalModel (List NvArt20p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 20) "1"
    "国家支持教育、科研机构和企业等开展数据开发利用技术和数据安全相关教育和培训，采取多种方式培养数据开发利用技术和数据安全专业人才，促进人才交流。").literalModel
    "对应第20条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt20p1Q1Mapping : LegalModel.EnumerationMapping nvArt20p1Q1Scope :=
  nvArt20p1Q1Scope.mapSingle "国家支持教育、科研机构和企业等开展数据开发利用技术和数据安全相关教育和培训，采取多种方式培养数据开发利用技术和数据安全专业人才，促进人才交流。"

/-- 第21条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt21p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt21p1Q1Scope : LegalModel (List NvArt21p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 21) "1"
    "国家建立数据分类分级保护制度，根据数据在经济社会发展中的重要程度，以及一旦遭到篡改、破坏、泄露或者非法获取、非法利用，对国家安全、公共利益或者个人、组织合法权益造成的危害程度，对数据实行分类分级保护。国家数据安全工作协调机制统筹协调有关部门制定重要数据目录，加强对重要数据的保护。").literalModel
    "对应第21条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt21p1Q1Mapping : LegalModel.EnumerationMapping nvArt21p1Q1Scope :=
  nvArt21p1Q1Scope.mapSingle "国家建立数据分类分级保护制度，根据数据在经济社会发展中的重要程度，以及一旦遭到篡改、破坏、泄露或者非法获取、非法利用，对国家安全、公共利益或者个人、组织合法权益造成的危害程度，对数据实行分类分级保护。国家数据安全工作协调机制统筹协调有关部门制定重要数据目录，加强对重要数据的保护。"

/-- 第21条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt21p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt21p2Q1Scope : LegalModel (List NvArt21p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 21) "2"
    "关系国家安全、国民经济命脉、重要民生、重大公共利益等数据属于国家核心数据，实行更加严格的管理制度。").literalModel
    "对应第21条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt21p2Q1Mapping : LegalModel.EnumerationMapping nvArt21p2Q1Scope :=
  nvArt21p2Q1Scope.mapSingle "关系国家安全、国民经济命脉、重要民生、重大公共利益等数据属于国家核心数据，实行更加严格的管理制度。"

/-- 第21条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt21p3Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt21p3Q1Scope : LegalModel (List NvArt21p3Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 21) "3"
    "各地区、各部门应当按照数据分类分级保护制度，确定本地区、本部门以及相关行业、领域的重要数据具体目录，对列入目录的数据进行重点保护。").literalModel
    "对应第21条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt21p3Q1Mapping : LegalModel.EnumerationMapping nvArt21p3Q1Scope :=
  nvArt21p3Q1Scope.mapSingle "各地区、各部门应当按照数据分类分级保护制度，确定本地区、本部门以及相关行业、领域的重要数据具体目录，对列入目录的数据进行重点保护。"

/-- 第22条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt22p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt22p1Q1Scope : LegalModel (List NvArt22p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 22) "1"
    "国家建立集中统一、高效权威的数据安全风险评估、报告、信息共享、监测预警机制。国家数据安全工作协调机制统筹协调有关部门加强数据安全风险信息的获取、分析、研判、预警工作。").literalModel
    "对应第22条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt22p1Q1Mapping : LegalModel.EnumerationMapping nvArt22p1Q1Scope :=
  nvArt22p1Q1Scope.mapSingle "国家建立集中统一、高效权威的数据安全风险评估、报告、信息共享、监测预警机制。国家数据安全工作协调机制统筹协调有关部门加强数据安全风险信息的获取、分析、研判、预警工作。"

/-- 第23条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt23p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt23p1Q1Scope : LegalModel (List NvArt23p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 23) "1"
    "国家建立数据安全应急处置机制。发生数据安全事件，有关主管部门应当依法启动应急预案，采取相应的应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。").literalModel
    "对应第23条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt23p1Q1Mapping : LegalModel.EnumerationMapping nvArt23p1Q1Scope :=
  nvArt23p1Q1Scope.mapSingle "国家建立数据安全应急处置机制。发生数据安全事件，有关主管部门应当依法启动应急预案，采取相应的应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。"

/-- 第23条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt23p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt23p1Q2Scope : LegalModel (List NvArt23p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 23) "1"
    "发生数据安全事件，有关主管部门应当依法启动应急预案，采取相应的应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。").literalModel
    "对应第23条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt23p1Q2Mapping : LegalModel.EnumerationMapping nvArt23p1Q2Scope :=
  nvArt23p1Q2Scope.mapSingle "发生数据安全事件，有关主管部门应当依法启动应急预案，采取相应的应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。"

/-- 第24条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt24p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt24p1Q1Scope : LegalModel (List NvArt24p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 24) "1"
    "国家建立数据安全审查制度，对影响或者可能影响国家安全的数据处理活动进行国家安全审查。").literalModel
    "对应第24条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt24p1Q1Mapping : LegalModel.EnumerationMapping nvArt24p1Q1Scope :=
  nvArt24p1Q1Scope.mapSingle "国家建立数据安全审查制度，对影响或者可能影响国家安全的数据处理活动进行国家安全审查。"

/-- 第24条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt24p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt24p2Q1Scope : LegalModel (List NvArt24p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 24) "2"
    "依法作出的安全审查决定为最终决定。").literalModel
    "对应第24条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt24p2Q1Mapping : LegalModel.EnumerationMapping nvArt24p2Q1Scope :=
  nvArt24p2Q1Scope.mapSingle "依法作出的安全审查决定为最终决定。"

/-- 第25条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt25p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt25p1Q1Scope : LegalModel (List NvArt25p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 25) "1"
    "国家对与维护国家安全和利益、履行国际义务相关的属于管制物项的数据依法实施出口管制。").literalModel
    "对应第25条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt25p1Q1Mapping : LegalModel.EnumerationMapping nvArt25p1Q1Scope :=
  nvArt25p1Q1Scope.mapSingle "国家对与维护国家安全和利益、履行国际义务相关的属于管制物项的数据依法实施出口管制。"

/-- 第26条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt26p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt26p1Q1Scope : LegalModel (List NvArt26p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 26) "1"
    "任何国家或者地区在与数据和数据开发利用技术等有关的投资、贸易等方面对中华人民共和国采取歧视性的禁止、限制或者其他类似措施的，中华人民共和国可以根据实际情况对该国家或者地区对等采取措施。").literalModel
    "对应第26条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt26p1Q1Mapping : LegalModel.EnumerationMapping nvArt26p1Q1Scope :=
  nvArt26p1Q1Scope.mapSingle "任何国家或者地区在与数据和数据开发利用技术等有关的投资、贸易等方面对中华人民共和国采取歧视性的禁止、限制或者其他类似措施的，中华人民共和国可以根据实际情况对该国家或者地区对等采取措施。"

/-- 第27条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt27p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt27p1Q1Scope : LegalModel (List NvArt27p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 27) "1"
    "开展数据处理活动应当依照法律、法规的规定，建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。利用互联网等信息网络开展数据处理活动，应当在网络安全等级保护制度的基础上，履行上述数据安全保护义务。").literalModel
    "对应第27条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt27p1Q1Mapping : LegalModel.EnumerationMapping nvArt27p1Q1Scope :=
  nvArt27p1Q1Scope.mapSingle "开展数据处理活动应当依照法律、法规的规定，建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。利用互联网等信息网络开展数据处理活动，应当在网络安全等级保护制度的基础上，履行上述数据安全保护义务。"

/-- 第27条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt27p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt27p1Q2Scope : LegalModel (List NvArt27p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 27) "1"
    "开展数据处理活动应当依照法律、法规的规定，建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。").literalModel
    "对应第27条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt27p1Q2Mapping : LegalModel.EnumerationMapping nvArt27p1Q2Scope :=
  nvArt27p1Q2Scope.mapSingle "开展数据处理活动应当依照法律、法规的规定，建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。"

/-- 第27条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt27p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt27p2Q1Scope : LegalModel (List NvArt27p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 27) "2"
    "重要数据的处理者应当明确数据安全负责人和管理机构，落实数据安全保护责任。").literalModel
    "对应第27条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt27p2Q1Mapping : LegalModel.EnumerationMapping nvArt27p2Q1Scope :=
  nvArt27p2Q1Scope.mapSingle "重要数据的处理者应当明确数据安全负责人和管理机构，落实数据安全保护责任。"

/-- 第28条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt28p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt28p1Q1Scope : LegalModel (List NvArt28p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 28) "1"
    "开展数据处理活动以及研究开发数据新技术，应当有利于促进经济社会发展，增进人民福祉，符合社会公德和伦理。").literalModel
    "对应第28条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt28p1Q1Mapping : LegalModel.EnumerationMapping nvArt28p1Q1Scope :=
  nvArt28p1Q1Scope.mapSingle "开展数据处理活动以及研究开发数据新技术，应当有利于促进经济社会发展，增进人民福祉，符合社会公德和伦理。"

/-- 第29条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt29p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt29p1Q1Scope : LegalModel (List NvArt29p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 29) "1"
    "开展数据处理活动应当加强风险监测，发现数据安全缺陷、漏洞等风险时，应当立即采取补救措施；发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。").literalModel
    "对应第29条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt29p1Q1Mapping : LegalModel.EnumerationMapping nvArt29p1Q1Scope :=
  nvArt29p1Q1Scope.mapSingle "开展数据处理活动应当加强风险监测，发现数据安全缺陷、漏洞等风险时，应当立即采取补救措施；发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"

/-- 第29条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt29p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt29p1Q2Scope : LegalModel (List NvArt29p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 29) "1"
    "发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。").literalModel
    "对应第29条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt29p1Q2Mapping : LegalModel.EnumerationMapping nvArt29p1Q2Scope :=
  nvArt29p1Q2Scope.mapSingle "发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"

/-- 第30条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt30p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p1Q1Scope : LegalModel (List NvArt30p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 30) "1"
    "重要数据的处理者应当按照规定对其数据处理活动定期开展风险评估，并向有关主管部门报送风险评估报告。").literalModel
    "对应第30条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt30p1Q1Mapping : LegalModel.EnumerationMapping nvArt30p1Q1Scope :=
  nvArt30p1Q1Scope.mapSingle "重要数据的处理者应当按照规定对其数据处理活动定期开展风险评估，并向有关主管部门报送风险评估报告。"

/-- 第30条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt30p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt30p2Q1Scope : LegalModel (List NvArt30p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 30) "2"
    "风险评估报告应当包括处理的重要数据的种类、数量，开展数据处理活动的情况，面临的数据安全风险及其应对措施等。").literalModel
    "对应第30条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt30p2Q1Mapping : LegalModel.EnumerationMapping nvArt30p2Q1Scope :=
  nvArt30p2Q1Scope.mapSingle "风险评估报告应当包括处理的重要数据的种类、数量，开展数据处理活动的情况，面临的数据安全风险及其应对措施等。"

/-- 第31条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt31p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt31p1Q1Scope : LegalModel (List NvArt31p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 31) "1"
    "关键信息基础设施的运营者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理，适用《中华人民共和国网络安全法》的规定；其他数据处理者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理办法，由国家网信部门会同国务院有关部门制定。").literalModel
    "对应第31条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt31p1Q1Mapping : LegalModel.EnumerationMapping nvArt31p1Q1Scope :=
  nvArt31p1Q1Scope.mapSingle "关键信息基础设施的运营者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理，适用《中华人民共和国网络安全法》的规定；其他数据处理者在中华人民共和国境内运营中收集和产生的重要数据的出境安全管理办法，由国家网信部门会同国务院有关部门制定。"

/-- 第32条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt32p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt32p1Q1Scope : LegalModel (List NvArt32p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 32) "1"
    "任何组织、个人收集数据，应当采取合法、正当的方式，不得窃取或者以其他非法方式获取数据。").literalModel
    "对应第32条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt32p1Q1Mapping : LegalModel.EnumerationMapping nvArt32p1Q1Scope :=
  nvArt32p1Q1Scope.mapSingle "任何组织、个人收集数据，应当采取合法、正当的方式，不得窃取或者以其他非法方式获取数据。"

/-- 第32条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt32p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt32p2Q1Scope : LegalModel (List NvArt32p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 32) "2"
    "法律、行政法规对收集、使用数据的目的、范围有规定的，应当在法律、行政法规规定的目的和范围内收集、使用数据。").literalModel
    "对应第32条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt32p2Q1Mapping : LegalModel.EnumerationMapping nvArt32p2Q1Scope :=
  nvArt32p2Q1Scope.mapSingle "法律、行政法规对收集、使用数据的目的、范围有规定的，应当在法律、行政法规规定的目的和范围内收集、使用数据。"

/-- 第33条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt33p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt33p1Q1Scope : LegalModel (List NvArt33p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 33) "1"
    "从事数据交易中介服务的机构提供服务，应当要求数据提供方说明数据来源，审核交易双方的身份，并留存审核、交易记录。").literalModel
    "对应第33条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt33p1Q1Mapping : LegalModel.EnumerationMapping nvArt33p1Q1Scope :=
  nvArt33p1Q1Scope.mapSingle "从事数据交易中介服务的机构提供服务，应当要求数据提供方说明数据来源，审核交易双方的身份，并留存审核、交易记录。"

/-- 第34条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt34p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt34p1Q1Scope : LegalModel (List NvArt34p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 34) "1"
    "法律、行政法规规定提供数据处理相关服务应当取得行政许可的，服务提供者应当依法取得许可。").literalModel
    "对应第34条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt34p1Q1Mapping : LegalModel.EnumerationMapping nvArt34p1Q1Scope :=
  nvArt34p1Q1Scope.mapSingle "法律、行政法规规定提供数据处理相关服务应当取得行政许可的，服务提供者应当依法取得许可。"

/-- 第35条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt35p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt35p1Q1Scope : LegalModel (List NvArt35p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 35) "1"
    "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪的需要调取数据，应当按照国家有关规定，经过严格的批准手续，依法进行，有关组织、个人应当予以配合。").literalModel
    "对应第35条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt35p1Q1Mapping : LegalModel.EnumerationMapping nvArt35p1Q1Scope :=
  nvArt35p1Q1Scope.mapSingle "公安机关、国家安全机关因依法维护国家安全或者侦查犯罪的需要调取数据，应当按照国家有关规定，经过严格的批准手续，依法进行，有关组织、个人应当予以配合。"

/-- 第36条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt36p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt36p1Q1Scope : LegalModel (List NvArt36p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 36) "1"
    "中华人民共和国主管机关根据有关法律和中华人民共和国缔结或者参加的国际条约、协定，或者按照平等互惠原则，处理外国司法或者执法机构关于提供数据的请求。非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。").literalModel
    "对应第36条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt36p1Q1Mapping : LegalModel.EnumerationMapping nvArt36p1Q1Scope :=
  nvArt36p1Q1Scope.mapSingle "中华人民共和国主管机关根据有关法律和中华人民共和国缔结或者参加的国际条约、协定，或者按照平等互惠原则，处理外国司法或者执法机构关于提供数据的请求。非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。"

/-- 第36条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt36p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt36p1Q2Scope : LegalModel (List NvArt36p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 36) "1"
    "非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。").literalModel
    "对应第36条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt36p1Q2Mapping : LegalModel.EnumerationMapping nvArt36p1Q2Scope :=
  nvArt36p1Q2Scope.mapSingle "非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。"

/-- 第37条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt37p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt37p1Q1Scope : LegalModel (List NvArt37p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 37) "1"
    "国家大力推进电子政务建设，提高政务数据的科学性、准确性、时效性，提升运用数据服务经济社会发展的能力。").literalModel
    "对应第37条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt37p1Q1Mapping : LegalModel.EnumerationMapping nvArt37p1Q1Scope :=
  nvArt37p1Q1Scope.mapSingle "国家大力推进电子政务建设，提高政务数据的科学性、准确性、时效性，提升运用数据服务经济社会发展的能力。"

/-- 第38条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt38p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt38p1Q1Scope : LegalModel (List NvArt38p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 38) "1"
    "国家机关为履行法定职责的需要收集、使用数据，应当在其履行法定职责的范围内依照法律、行政法规规定的条件和程序进行；对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。").literalModel
    "对应第38条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt38p1Q1Mapping : LegalModel.EnumerationMapping nvArt38p1Q1Scope :=
  nvArt38p1Q1Scope.mapSingle "国家机关为履行法定职责的需要收集、使用数据，应当在其履行法定职责的范围内依照法律、行政法规规定的条件和程序进行；对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。"

/-- 第38条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt38p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt38p1Q2Scope : LegalModel (List NvArt38p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 38) "1"
    "对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。").literalModel
    "对应第38条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt38p1Q2Mapping : LegalModel.EnumerationMapping nvArt38p1Q2Scope :=
  nvArt38p1Q2Scope.mapSingle "对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。"

/-- 第39条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt39p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt39p1Q1Scope : LegalModel (List NvArt39p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 39) "1"
    "国家机关应当依照法律、行政法规的规定，建立健全数据安全管理制度，落实数据安全保护责任，保障政务数据安全。").literalModel
    "对应第39条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt39p1Q1Mapping : LegalModel.EnumerationMapping nvArt39p1Q1Scope :=
  nvArt39p1Q1Scope.mapSingle "国家机关应当依照法律、行政法规的规定，建立健全数据安全管理制度，落实数据安全保护责任，保障政务数据安全。"

/-- 第40条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt40p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt40p1Q1Scope : LegalModel (List NvArt40p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 40) "1"
    "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行相应的数据安全保护义务。受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。").literalModel
    "对应第40条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt40p1Q1Mapping : LegalModel.EnumerationMapping nvArt40p1Q1Scope :=
  nvArt40p1Q1Scope.mapSingle "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行相应的数据安全保护义务。受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。"

/-- 第40条引文片段 2 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt40p1Q2Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt40p1Q2Scope : LegalModel (List NvArt40p1Q2Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 40) "1"
    "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行相应的数据安全保护义务。").literalModel
    "对应第40条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt40p1Q2Mapping : LegalModel.EnumerationMapping nvArt40p1Q2Scope :=
  nvArt40p1Q2Scope.mapSingle "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行相应的数据安全保护义务。"

/-- 第40条引文片段 3 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt40p1Q3Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt40p1Q3Scope : LegalModel (List NvArt40p1Q3Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 40) "1"
    "受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。").literalModel
    "对应第40条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt40p1Q3Mapping : LegalModel.EnumerationMapping nvArt40p1Q3Scope :=
  nvArt40p1Q3Scope.mapSingle "受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。"

/-- 第41条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt41p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt41p1Q1Scope : LegalModel (List NvArt41p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 41) "1"
    "国家机关应当遵循公正、公平、便民的原则，按照规定及时、准确地公开政务数据。依法不予公开的除外。").literalModel
    "对应第41条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt41p1Q1Mapping : LegalModel.EnumerationMapping nvArt41p1Q1Scope :=
  nvArt41p1Q1Scope.mapSingle "国家机关应当遵循公正、公平、便民的原则，按照规定及时、准确地公开政务数据。依法不予公开的除外。"

/-- 第42条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt42p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt42p1Q1Scope : LegalModel (List NvArt42p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 42) "1"
    "国家制定政务数据开放目录，构建统一规范、互联互通、安全可控的政务数据开放平台，推动政务数据开放利用。").literalModel
    "对应第42条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt42p1Q1Mapping : LegalModel.EnumerationMapping nvArt42p1Q1Scope :=
  nvArt42p1Q1Scope.mapSingle "国家制定政务数据开放目录，构建统一规范、互联互通、安全可控的政务数据开放平台，推动政务数据开放利用。"

/-- 第43条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt43p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt43p1Q1Scope : LegalModel (List NvArt43p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 43) "1"
    "法律、法规授权的具有管理公共事务职能的组织为履行法定职责开展数据处理活动，适用本章规定。").literalModel
    "对应第43条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt43p1Q1Mapping : LegalModel.EnumerationMapping nvArt43p1Q1Scope :=
  nvArt43p1Q1Scope.mapSingle "法律、法规授权的具有管理公共事务职能的组织为履行法定职责开展数据处理活动，适用本章规定。"

/-- 第44条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt44p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt44p1Q1Scope : LegalModel (List NvArt44p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 44) "1"
    "有关主管部门在履行数据安全监管职责中，发现数据处理活动存在较大安全风险的，可以按照规定的权限和程序对有关组织、个人进行约谈，并要求有关组织、个人采取措施进行整改，消除隐患。").literalModel
    "对应第44条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt44p1Q1Mapping : LegalModel.EnumerationMapping nvArt44p1Q1Scope :=
  nvArt44p1Q1Scope.mapSingle "有关主管部门在履行数据安全监管职责中，发现数据处理活动存在较大安全风险的，可以按照规定的权限和程序对有关组织、个人进行约谈，并要求有关组织、个人采取措施进行整改，消除隐患。"

/-- 第45条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt45p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt45p1Q1Scope : LegalModel (List NvArt45p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 45) "1"
    "开展数据处理活动的组织、个人不履行本法第二十七条、第二十九条、第三十条规定的数据安全保护义务的，由有关主管部门责令改正，给予警告，可以并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；拒不改正或者造成大量数据泄露等严重后果的，处五十万元以上二百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上二十万元以下罚款。").literalModel
    "对应第45条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt45p1Q1Mapping : LegalModel.EnumerationMapping nvArt45p1Q1Scope :=
  nvArt45p1Q1Scope.mapSingle "开展数据处理活动的组织、个人不履行本法第二十七条、第二十九条、第三十条规定的数据安全保护义务的，由有关主管部门责令改正，给予警告，可以并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；拒不改正或者造成大量数据泄露等严重后果的，处五十万元以上二百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上二十万元以下罚款。"

/-- 第45条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt45p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt45p2Q1Scope : LegalModel (List NvArt45p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 45) "2"
    "违反国家核心数据管理制度，危害国家主权、安全和发展利益的，由有关主管部门处二百万元以上一千万元以下罚款，并根据情况责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；构成犯罪的，依法追究刑事责任。").literalModel
    "对应第45条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt45p2Q1Mapping : LegalModel.EnumerationMapping nvArt45p2Q1Scope :=
  nvArt45p2Q1Scope.mapSingle "违反国家核心数据管理制度，危害国家主权、安全和发展利益的，由有关主管部门处二百万元以上一千万元以下罚款，并根据情况责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；构成犯罪的，依法追究刑事责任。"

/-- 第46条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt46p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt46p1Q1Scope : LegalModel (List NvArt46p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 46) "1"
    "违反本法第三十一条规定，向境外提供重要数据的，由有关主管部门责令改正，给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；情节严重的，处一百万元以上一千万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款。").literalModel
    "对应第46条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt46p1Q1Mapping : LegalModel.EnumerationMapping nvArt46p1Q1Scope :=
  nvArt46p1Q1Scope.mapSingle "违反本法第三十一条规定，向境外提供重要数据的，由有关主管部门责令改正，给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；情节严重的，处一百万元以上一千万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款。"

/-- 第47条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt47p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt47p1Q1Scope : LegalModel (List NvArt47p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 47) "1"
    "从事数据交易中介服务的机构未履行本法第三十三条规定的义务的，由有关主管部门责令改正，没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足十万元的，处十万元以上一百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。").literalModel
    "对应第47条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt47p1Q1Mapping : LegalModel.EnumerationMapping nvArt47p1Q1Scope :=
  nvArt47p1Q1Scope.mapSingle "从事数据交易中介服务的机构未履行本法第三十三条规定的义务的，由有关主管部门责令改正，没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足十万元的，处十万元以上一百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"

/-- 第48条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt48p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt48p1Q1Scope : LegalModel (List NvArt48p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 48) "1"
    "违反本法第三十五条规定，拒不配合数据调取的，由有关主管部门责令改正，给予警告，并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。").literalModel
    "对应第48条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt48p1Q1Mapping : LegalModel.EnumerationMapping nvArt48p1Q1Scope :=
  nvArt48p1Q1Scope.mapSingle "违反本法第三十五条规定，拒不配合数据调取的，由有关主管部门责令改正，给予警告，并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"

/-- 第48条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt48p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt48p2Q1Scope : LegalModel (List NvArt48p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 48) "2"
    "违反本法第三十六条规定，未经主管机关批准向外国司法或者执法机构提供数据的，由有关主管部门给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；造成严重后果的，处一百万元以上五百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上五十万元以下罚款。").literalModel
    "对应第48条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt48p2Q1Mapping : LegalModel.EnumerationMapping nvArt48p2Q1Scope :=
  nvArt48p2Q1Scope.mapSingle "违反本法第三十六条规定，未经主管机关批准向外国司法或者执法机构提供数据的，由有关主管部门给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；造成严重后果的，处一百万元以上五百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上五十万元以下罚款。"

/-- 第49条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt49p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt49p1Q1Scope : LegalModel (List NvArt49p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 49) "1"
    "国家机关不履行本法规定的数据安全保护义务的，对直接负责的主管人员和其他直接责任人员依法给予处分。").literalModel
    "对应第49条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt49p1Q1Mapping : LegalModel.EnumerationMapping nvArt49p1Q1Scope :=
  nvArt49p1Q1Scope.mapSingle "国家机关不履行本法规定的数据安全保护义务的，对直接负责的主管人员和其他直接责任人员依法给予处分。"

/-- 第50条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt50p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt50p1Q1Scope : LegalModel (List NvArt50p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 50) "1"
    "履行数据安全监管职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分。").literalModel
    "对应第50条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt50p1Q1Mapping : LegalModel.EnumerationMapping nvArt50p1Q1Scope :=
  nvArt50p1Q1Scope.mapSingle "履行数据安全监管职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分。"

/-- 第51条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt51p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt51p1Q1Scope : LegalModel (List NvArt51p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 51) "1"
    "窃取或者以其他非法方式获取数据，开展数据处理活动排除、限制竞争，或者损害个人、组织合法权益的，依照有关法律、行政法规的规定处罚。").literalModel
    "对应第51条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt51p1Q1Mapping : LegalModel.EnumerationMapping nvArt51p1Q1Scope :=
  nvArt51p1Q1Scope.mapSingle "窃取或者以其他非法方式获取数据，开展数据处理活动排除、限制竞争，或者损害个人、组织合法权益的，依照有关法律、行政法规的规定处罚。"

/-- 第52条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt52p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt52p1Q1Scope : LegalModel (List NvArt52p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 52) "1"
    "违反本法规定，给他人造成损害的，依法承担民事责任。").literalModel
    "对应第52条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt52p1Q1Mapping : LegalModel.EnumerationMapping nvArt52p1Q1Scope :=
  nvArt52p1Q1Scope.mapSingle "违反本法规定，给他人造成损害的，依法承担民事责任。"

/-- 第52条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt52p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt52p2Q1Scope : LegalModel (List NvArt52p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 52) "2"
    "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。").literalModel
    "对应第52条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt52p2Q1Mapping : LegalModel.EnumerationMapping nvArt52p2Q1Scope :=
  nvArt52p2Q1Scope.mapSingle "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

/-- 第53条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt53p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt53p1Q1Scope : LegalModel (List NvArt53p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 53) "1"
    "开展涉及国家秘密的数据处理活动，适用《中华人民共和国保守国家秘密法》等法律、行政法规的规定。").literalModel
    "对应第53条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt53p1Q1Mapping : LegalModel.EnumerationMapping nvArt53p1Q1Scope :=
  nvArt53p1Q1Scope.mapSingle "开展涉及国家秘密的数据处理活动，适用《中华人民共和国保守国家秘密法》等法律、行政法规的规定。"

/-- 第53条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt53p2Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt53p2Q1Scope : LegalModel (List NvArt53p2Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 53) "2"
    "在统计、档案工作中开展数据处理活动，开展涉及个人信息的数据处理活动，还应当遵守有关法律、行政法规的规定。").literalModel
    "对应第53条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt53p2Q1Mapping : LegalModel.EnumerationMapping nvArt53p2Q1Scope :=
  nvArt53p2Q1Scope.mapSingle "在统计、档案工作中开展数据处理活动，开展涉及个人信息的数据处理活动，还应当遵守有关法律、行政法规的规定。"

/-- 第54条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt54p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt54p1Q1Scope : LegalModel (List NvArt54p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 54) "1"
    "军事数据安全保护的办法，由中央军事委员会依据本法另行制定。").literalModel
    "对应第54条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt54p1Q1Mapping : LegalModel.EnumerationMapping nvArt54p1Q1Scope :=
  nvArt54p1Q1Scope.mapSingle "军事数据安全保护的办法，由中央军事委员会依据本法另行制定。"

/-- 第55条引文片段 1 的原文字符映射。 -/
@[legal_model, legal_non_action] inductive NvArt55p1Q1Clause where
  | mappedText
  deriving DecidableEq, Repr

@[legal_model] def nvArt55p1Q1Scope : LegalModel (List NvArt55p1Q1Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_061", "2021-06-10"⟩ (.ordinary 55) "1"
    "本法自2021年9月1日起施行。").literalModel
    "对应第55条引文片段原文字符映射。"
    "仅补齐原文实质字符映射，不伪造上游未抽取记录的投影。"
    [.mappedText]

@[legal_model] def nvArt55p1Q1Mapping : LegalModel.EnumerationMapping nvArt55p1Q1Scope :=
  nvArt55p1Q1Scope.mapSingle "本法自2021年9月1日起施行。"

end CnLaw.Semantics.Economic.DataSecurity.NormProjection
