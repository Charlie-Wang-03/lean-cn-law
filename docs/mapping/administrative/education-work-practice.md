---

## 单位职工学习、终身教育与学生实习

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 41、42、47、48 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。各条分别核对权利、义务、鼓励及许可。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.WorkAndPractice`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第41条第1款 | 从业人员依法接受职业培训和继续教育，兼有权利和义务。 | `worker_learning_iff` |
| 第41条第2款 | 国家机关、企业事业组织和其他社会组织应为本单位职工的学习、培训提供条件和便利，缺一项即有缺口。 | `staff_duty_iff`、`staff_gap_iff` |
| 第42条 | 国家鼓励学校及其他教育机构、社会组织采取措施，为公民接受终身教育创造条件。 | `lifelong_iff` |
| 第47条第1款 | 国家鼓励企业事业组织、社会团体及其他社会组织同高校、中职学校在教学、科研、技术开发和推广等领域合作。 | `cooperation_iff` |
| 第47条第2款 | 相关组织和个人可以适当形式支持学校建设、参与管理。个人可以落入本款而不属于前款明列的组织。 | `permission_iff`、`individual_support` |
| 第48条 | 国家机关、军队、企业事业组织及其他社会组织应为学校组织的学生实习、社会实践提供帮助和便利。 | `practice_duty_iff`、`practice_gap_iff` |
| 第48、41条 | 学生不是本单位职工，学校组织的实习仍可属于协助范围。 | `practice_without_employment` |
| 第48条 | 清单内任一项明确缺失即可确认，整体排除则必须清单完整且逐项排除。 | `gap_witness`、`clear_inventory`、`incomplete_review` |
| 第48条 | 不得把一项活动的学校组织事实与另一项缺少帮助的事实拼接。 | `separate_events` |
| 第41、42、47、48条 | 固定每项判断的法律、版本、条和款。 | `practice_sources` |
