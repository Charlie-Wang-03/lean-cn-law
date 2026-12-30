## 深海海底区域资源勘探开发法 · 总则、环境保护、科研调查、监督与附则

[《中华人民共和国深海海底区域资源勘探开发法》](http://www.npc.gov.cn/npc/c2/c10134/201905/t20190521_290521.html)（2016-02-26 第十二届全国人大常委会第十九次会议通过，2016-05-01 施行，权威版别键 `2016-02-26`，现行唯一版本，未修正；与固定镜像 `lexifina/china-law@8cfb75cf` 逐字核对一致）。模块 [`CnLaw.Semantics.Ecology.DeepSeabed.GeneralAndResearch`](../../../CnLaw/Semantics/Ecology/DeepSeabed/GeneralAndResearch.lean)，命名空间 `CnLaw.Semantics.DeepSeabed.GeneralAndResearch`。

| 条款 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| 第1条 | 规范勘探开发、推进科研调查、保护海洋环境、促进资源可持续利用与维护人类共同利益五项立法目标逐项三值核查。 | `legislativePurpose_iff` |
| 第2条 | 须同时位于中华人民共和国和其他国家管辖范围以外且属海床、洋底或底土方为法定深海海底区域；中国公民、法人或其他组织在深海海底区域从事五类法定活动之一适用本法；位于我国或他国管辖范围内即排除适用。 | `isDeepSeabedArea_iff`、`statuteApplies_iff`、`domestic_or_foreign_jurisdiction_excluded` |
| 第3条 | 勘探、开发活动须同时坚持和平利用、合作共享、保护环境、维护人类共同利益四项原则；国家保护从事勘探、开发和资源调查活动的中国公民、法人或其他组织的正当权益；证明第2条第1款（五类活动）与第3条第2款（明列三类活动）的法定范围差异。 | `principlesComplied_iff`、`legitimateRightsProtected_iff`、`art2_vs_art3_activity_scope_gap` |
| 第4条 | 国家制定勘探开发规划、采取经济与技术政策措施、鼓励科研调查并提升勘探开发与海洋环保能力五要件齐备判定。 | `statePlanningAndPolicy_iff` |
| 第5条 | 国务院海洋主管部门负责深海勘探、开发和资源调查活动的监督管理；国务院其他有关部门以国务院规定的职责为边界负责相关管理工作。 | `oceanAuthoritySupervision_iff`、`otherDepartmentsManagement_iff` |
| 第6条 | 国家鼓励和支持在勘探、开发、相关环境保护、资源调查、科学技术研究、教育培训及其他相关方面开展国际合作。 | `intlCooperationSupported_iff` |
| 第12条 | 承包者在合理、可行范围内利用可获得先进技术采取必要措施防止、减少、控制海洋环境污染和其他危害；承包者身份未核定时保持未决。 | `pollutionPrevention_iff` |
| 第14条 | 承包者从事勘探、开发活动时须采取必要措施保护稀有或脆弱生态系统、受威胁物种及其他海洋生物生存环境、海洋生物多样性并维护海洋资源可持续利用。 | `biodiversityProtection_iff` |
| 第15条 | 国家支持深海科研与人才培养、列入优先领域并鼓励相关产业合作研究（第1款）；支持企业开展深海科研或技术装备研发（第2款）。 | `sciTechAndTalentSupport_iff`、`enterpriseRdSupport_iff` |
| 第16条 | 国家支持深海公共平台建设运行、建立共享合作机制、提供科研调查专业服务并促进交流合作与成果共享。 | `publicPlatformSupport_iff` |
| 第17条 | 国家鼓励单位和个人通过开放科考船舶、实验室、陈列室及其他场地设施、举办讲座或提供咨询等多种方式开展深海科学普及活动。 | `popularScienceEncouraged_iff` |
| 第19条 | 国务院海洋主管部门对承包者勘探、开发活动负有法定监督检查职责。 | `supervisionDuty_iff` |
| 第27条 | 分别界定深海海底区域内勘探、开发（须以商业目的收回并选取资源或建造操作产销系统）与资源调查三项法定用语，并证明非商业目的样品回收不构成法定开发而可构成资源调查。 | `qualifiesAsExploration_iff`、`qualifiesAsDevelopment_iff`、`qualifiesAsResourceSurvey_iff`、`non_commercial_survey_not_development` |
| 第28条 | 深海海底区域资源开发活动涉税事项依照我国税收法律、行政法规执行；非开发活动（如单纯资源调查）不落入本条转致范围。 | `developmentTaxRule_iff`、`art28_non_development_out_of_scope` |
| 第29条 | 本法自2016年5月1日（含当日）起施行；采用精确公历日期比较，通过日（2016-02-26）与施行前日（2016-04-30）未施行，2016-05-01 当日已施行，非法公历日期返回未决。 | `art29_commencement_boundary`、`art29_exact_dates` |

本模块全部 15 条均已完成逐条原文—规则机器核验投影（共 22 条规范记录），并与同目录 `Activities.lean`、`PermitAndLiability.lean` 共同实现《深海海底区域资源勘探开发法》全法 29 条覆盖。第2条与第3条明列活动清单差异（第3条第2款未单列相关环境保护与科学技术研究）留待法学复核确认立法分工或解释口径。
