---

## 家庭、公共场馆和校外教育

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 49 至 53 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。分别判断适用范围与履行缺口。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.CommunityLearning`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第49条 | 学校及其他教育机构在不影响正常教育教学时应积极参加当地社会公益活动，影响未明时保留待定。 | `public_duty_iff`、`disruption_matters` |
| 第50条第1款 | 父母或其他监护人未为其未成年子女或其他被监护人受教育提供必要条件的情形。 | `conditions_gap_iff` |
| 第50条第2款 | 即使条件已提供，仍要核对父母或其他监护人是否配合学校及其他教育机构教育该未成年人。 | `cooperation_gap_iff`、`conditions_do_not_settle_cooperation` |
| 第50条第3款 | 学校、教师可以为学生家长提供家庭教育指导。 | `guidance_iff` |
| 第51条第1款 | 社会公共文化体育设施、历史文化古迹和革命纪念馆（地）应当对教师、学生实行优待。 | `venue_iff`、`preference_iff` |
| 第51条第1款 | 同一场馆还应当为受教育者接受教育提供便利。已提供优待不能当然排除便利缺口。 | `convenience_iff`、`venue_gap_iff`、`gap_decisive` |
| 第51条第1款 | 比较学生在古迹接受教育和教师到革命纪念场所普通参观两种情形。 | `preference_is_not_enough`、`teacher_without_study` |
| 第51条第2款 | 核查广播、电视台站是否开设教育节目，不量化节目成效。 | `programme_iff` |
| 第52条第1款 | 国家、社会建立和发展对未成年人进行校外教育的设施。 | `facility_iff` |
| 第52条第2款 | 学校及其他教育机构同基层群众性自治组织、企业事业组织或社会团体相互配合，加强未成年人校外教育。 | `joint_iff` |
| 第53、52条 | 国家鼓励社会团体、社会文化机构及其他社会组织和个人开展有益于受教育者身心健康的社会文化教育活动。个人身份不等于前条所列组织。 | `culture_iff`、`individual_organizer` |
| 第49至53条 | 核对各判断的法律、版本、条和款。 | `community_sources` |
