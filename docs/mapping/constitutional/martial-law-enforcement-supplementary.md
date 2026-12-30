## 《中华人民共和国戒严法》重点警卫、执勤职权与附则（第18—20、22、24—25、27、29—32条）

模块 `CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary`，命名空间 `CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary`。

《中华人民共和国戒严法》（`cn_02_028`，1996年3月1日通过、公布并施行，版别 `1996-03-01`），全部引文逐字核对自仓内固定全文 `corpus/national/cn_02_028/articles/`。本分片覆盖第三章剩余条文（第18—20条）、第四章剩余条文（第22、24—25、27、29—30条）以及第五章附则（第31—32条），共 11 条。

| 条款 | 规则与边界 | 定理 |
| --- | --- | --- |
| 第18条 | 戒严期间对戒严地区明列七类重点单位、场所及经核定需要加强警卫的其他单位、场所采取措施加强警卫。 | `strengthenGuardDue_iff` |
| 第19条 | 为保障戒严地区内人民基本生活必需品供应，戒严实施机关可对基本生活必需品的生产、运输、供应、价格采取特别管理措施。 | `necessitySpecialControlAllowed_iff` |
| 第20条 | 依法采取的需要公众遵守的实施戒严令措施和办法应当公布；实施过程中不再需要继续实施的应当及时公布停止实施。 | `measurePublishDue_iff`、`cessationPublishDue_iff` |
| 第22条 | 戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路或其他公共场所内人员的证件、车辆、物品进行检查。 | `publicAreaCheckAllowed_iff` |
| 第24条 | 戒严执勤人员依照戒严实施机关的规定，有权对符合四类法定情形之一的人员立即予以拘留。 | `immediateDetentionAllowed_iff`、`immediateDetentionAllowed_negated_iff` |
| 第25条 | 戒严执勤人员依照戒严实施机关的规定，有权对被拘留人员人身及犯罪嫌疑分子住所、涉嫌藏匿相关人员或危险物品场所进行搜查。 | `martialSearchAllowed_iff` |
| 第27条 | 对依法拘留人员应当及时登记和讯问，不需要继续拘留的立即释放；戒严期间拘留、逮捕程序和期限可不受刑事诉讼法有关限制，但逮捕仍绝对须经人民检察院批准或决定。 | `detaineeRegisterAndQuestionDue_iff`、`detaineeImmediateReleaseDue_iff`、`martialCustodyProcedurePermitted_iff`、`art27_arrest_requires_procuratorate` |
| 第29条 | 戒严执勤人员负有守法遵规、服从命令、履行职责、尊重当地民族风俗习惯及不得侵犯损害公民合法权益五项并列义务。 | `dutyDisciplineSatisfied_iff` |
| 第30条 | 戒严执勤人员依法执行任务的行为受法律保护；违反本法规定滥用职权侵犯和损害公民合法权益的依法追究法律责任。 | `lawfulDutyProtected_iff`、`dutyAbuseLiabilityTriggered_iff` |
| 第31条 | 未作出戒严决定时，个别县、市局部突发严重骚乱，当地省级人民政府报经国务院批准可组织警察实施管制、检查、驱散、带离、搜查、拘留；警力不足时可报请国务院向中央军委提出由中央军委决定派出人民解放军协助。 | `localRiotPoliceControlAllowed_iff`、`localRiotPlaAssistAllowed_iff` |
| 第32条 | 本法自公布之日起（含公布当日）施行；采用精确公历日期比较，公布日缺失或非法日期失败关闭返回未核定。 | `art32_commencement_boundary`、`art32_enacted_1996_03_01_boundaries` |

**逐条原文—规则机器核验（NormVerify）说明**：第18—20、22、24—25、27、29—30、32条均已绑定真实类型化投影并通过原文覆盖核验。第31条上游全国库抽取记录命中早期 220 字截断上限（句中截断于“可以报请国务院向”，遗漏后段45字及警力不足前提），故保留完整三值规则与逐字原文映射，不对截断记录伪造投影。
