---

## 平等受教育、资助与特别保障

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 37 至 40 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。按同一人、同一事项、同一所问主体逐条判断。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.AccessAndSupport`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第37条第1款 | 受教育者在入学、升学、就业等方面依法享有平等权利，其他事项留有入口。 | `learner_iff` |
| 第37条第2款 | 学校及有关行政部门须依规保障女子在入学、升学、就业、授予学位、派出留学等方面同男子享有平等权利。 | `women_duty_iff` |
| 第37条第2款 | 核实是否依法保障同等权利，未获学位本身不能证明保障缺失。 | `equality_gap_iff`、`degree_and_outcome` |
| 第38条 | 国家、社会资助符合入学条件、家庭经济困难的儿童、少年、青年。 | `recipient_iff`、`aid_iff` |
| 第38、39条 | 固定其他事实后，改变家庭经济困难的证据，可改变资助判断，不改变残疾人教育便利缺口。 | `independent_support` |
| 第39条 | 国家、社会、学校及其他教育机构应当根据残疾人身心特性和需要实施教育，并提供帮助和便利。 | `disability_duty_iff`、`disability_gap_iff` |
| 第39条 | 便利待核时，已确认缺少帮助仍足以识别缺口。 | `unresolved_convenience` |
| 第40条 | 国家、社会、家庭、学校及其他教育机构应为有违法或犯罪行为的未成年人接受教育创造条件。 | `minor_duty_iff`、`minor_gap_iff` |
| 第40、39条 | 家庭作为明列主体的范围有别。违法行为已查明时，无须再确认犯罪。 | `family_role` |
| 第37至40条 | 固定各模型引用的法源、版本、条款。 | `support_sources` |
