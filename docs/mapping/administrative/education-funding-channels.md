---

## 教育费附加、地方附加费与教育筹资

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 58 至 60、62、63 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。逐笔核对教育费附加。地方附加费的开征权限和专款专用分开判断。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.EducationFundingChannels`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第58条第1款 | 比较同一笔的核定应征额与实际征收额，分别保留短收和超出金额。 | `difference_iff`、`reconcile` |
| 第58条第1款 | 金额相符还须税务机关身份和其他合法性条件成立，金额缺失单独处理。 | `collection_iff`、`missing_account` |
| 第58条第1款 | 总额相等时，不同征收对象的短收和多收仍然存在。 | `opposite_balances` |
| 第58条第1款 | 教育行政部门统筹管理，主要用于实施义务教育。 | `management_iff` |
| 第58条第2款 | 省、自治区、直辖市人民政府根据国务院有关规定，可以决定开征用于教育的地方附加费。 | `local_iff`、`local_authority` |
| 第58条第2款 | 逐笔核对地方附加费的专项用途，教育费附加的主要用途判断不能替代此项。 | `earmark_iff`、`use_rules_separate` |
| 第59条 | 国家采取优惠措施鼓励、扶持学校开展勤工俭学、社会服务和兴办校办产业，以不影响正常教育教学为前提。 | `activity_iff` |
| 第60条 | 国家鼓励境内、境外社会组织和个人捐资助学。 | `donation_iff`、`overseas_gift` |
| 第62条 | 国家鼓励运用金融、信贷手段支持教育事业发展。 | `finance_iff` |
| 第63条 | 各级人民政府及其教育行政部门应当加强学校及其他教育机构的教育经费监督管理，提高教育投资效益。 | `supervision_iff` |
| 第58至60、62、63条 | 逐项固定法律、版本、条、款。 | `funding_sources` |
