---

## 教师及其他教育工作者的岗位制度

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 33 至 36 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。[教师法第 2、7、8、10、16、17、24、41 条](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/tnull_1314.html)涉及适用对象、权利义务、资格、职务、聘任、考核和参照适用。[教师资格条例第 2 条](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyxzfg/202204/t20220422_620496.html)就中国公民在学校和其他教育机构中专门从事教育教学工作规定资格要求。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.StaffAppointments`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第33条 | 分项核对教师的法定权利、义务及忠诚于人民教育事业的要求。 | `teacher_right`、`teacher_duty` |
| 第34条第1款 | 国家保护教师合法权益，改善工作条件和生活条件，提高社会地位。 | `interest_protection`、`improvement_scope` |
| 第34条第2款 | 工资报酬与福利待遇应依照法律、法规办理。核实同一待遇所适用的规定及其遵循情况。 | `pay_scope`、`pay_gap`、`welfare_evidence` |
| 第35条 | 国家实行教师资格、职务和聘任制度，不能据此推定个人已经获聘。 | `systems_scope` |
| 第35条 | 考核、奖励、培养、培训是提高教师素质和加强队伍建设的手段。 | `development_measures` |
| 第36条第1款 | 学校和其他教育机构的管理人员适用教育职员制度。不得从另一机构借用管理身份。 | `staff_regime`、`management_gap`、`no_role_transfer` |
| 第36条第2款 | 教学辅助人员或其他专业技术人员适用专业技术职务聘任制度。另查本岗落实情况。 | `technical_regime`、`technical_gap` |
| 第36条第1、2款 | 同一机构兼具管理与教辅或其他专业技术角色时，分别确认制度及执行缺口。 | `dual_role`、`independent_records` |
| 第36、33条 | 教辅岗位本身不能证明教师身份，法定教师权利须单独核实。 | `support_role_alone` |
| 第33、34、35、36条 | 固定各判断引用的法源、版本、条款。 | `staff_sources` |
