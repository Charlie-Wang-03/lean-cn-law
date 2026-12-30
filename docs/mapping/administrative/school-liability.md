## 核验《民办教育促进法》第61至64条学校、主管部门与擅自办学者责任

[《中华人民共和国民办教育促进法》](https://www.cnts.gov.cn/jmtssjyj/gkmlpt/content/2/2197/mmpost_2197768.html)（cn_04_040，版别 2018-12-29，施行日 2018-12-29）

模块 `CnLaw/Semantics/Administrative/PrivateEducation/Liability.lean`，命名空间 `CnLaw.Semantics.PrivateEducation.Liability`。

本章分别核对民办学校、县级以上有关部门、擅自举办民办学校的举办者。每个输入限同一事件。对未拆开的法定项，以该项全部要件作为取证单位。缺证保留待核，未触发一个责任途径不妨碍其他条款适用。

| 条款 | 模型与定理 | 核对内容 |
|---|---|---|
| 第61条 | `referral`、`separate_referrals` | 民办学校在教育活动中违反教育法、教师法规定时，按相应法律分别转致。具体处罚另核 |
| 第62条 | `schoolGround`、`school`、`school_routes` | 八项择一。第三项保留虚假招生材料与骗取钱财，第五项保留管理混乱、严重影响教育教学和恶劣社会影响。责令限期改正并警告，其他后果各自核对 |
| 第63条 | `agencyGround`、`agency`、`agency_routes` | 部门六项择一。逾期不答复须已受理，疏于管理须造成严重后果。上级责令改正、直接责任人员处分、赔偿、刑责分别输出 |
| 第64条 | `organizer`、`organizer_routes`、`positive_fine`、`missing_vs_zero` | 地方教育或人社部门会同同级有关部门处理。擅自举办且违反国家规定时停止办学、退费，对举办者按违法所得一至五倍罚款。治安与刑事责任另核 |

第62条有违法所得时，退还所收费用后没收违法所得。情节严重触发停止招生及吊销许可证，刑事责任独立取证。第63条的经济损失赔偿无须以人员处分为前提。

`multiplier` 以整数分计算闭区间。违法所得 101 分时，101 至 505 分均计入，100、506 分排除。未查明基数为 `none`，正额方案待核。基数确为零时字面两端同为零，没有可落入的正额方案。该对照不推定免罚、另设兜底数额或认定立法缺陷。

### 复验

```sh
lake env lean CnLaw/Semantics/Administrative/PrivateEducation/Liability.lean
python scripts/normverify_fast.py --module CnLaw.Semantics.Administrative.PrivateEducation.Liability --articles 61 62 63 64 --require-complete
python scripts/semantic_coverage.py --law-id cn_04_040
```
