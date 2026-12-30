---

## 教育法 · 国家教育考试作弊与扰乱考试秩序

[《中华人民共和国教育法》全国人大常委会公报](https://wb.flk.npc.gov.cn/flfg/PDF/ba429593bd6a484e8ef5638ef89ab9e5.pdf)（`cn_04_024`，2021年4月29日第三次修正，[修改决定](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)自4月30日起施行）。第79、80条引文与固定镜像 `lexifina/china-law@8cfb75cf` 逐项核对，除标题和排版换行外文字、标点一致。

模块 `CnLaw.Semantics.Administrative.Education.Examinations`，定理前缀 `CnLaw.Semantics.Education.Examinations`。每次核对同一行为人。事实分成立、否定和待定。请人替考与代人应考分属第79条第4项和第80条第3项，分别核定，不预设两条互斥。

两条各五项分别由 `candidateActMapping`、`orderActMapping` 对照原文，三值析取读取各自绑定的名单。共享动作标签不能单独认定行为。边界回归采用匿名 `example`，末列仅列公开定理。

| 条款 | 规则与合成回归 | 定理 |
| --- | --- | --- |
| 第79条第1至5项 | 国家教育考试考生任一项成立，组考机构工作人员须现场制止并终止其继续参考，机构可取消相关资格或成绩。情节严重时教育行政部门责令停止参加相关国家教育考试。整年提案 1、3 合档，0、4 越界。严重性待定不影响前两项。 | `candidate_iff` |
| 第80条第1至5项 | 组织或个人任一项成立即命中行为条件。仅第4项要求在考试结束前泄露、传播试题或答案。恰在结束时不命中此项，第5项单独核定。 | `disruption_iff` |
| 第80条财产处罚 | 公安机关没收违法所得，并处 1 至 5 倍罚款。确认所得为 0 不启动该档，有无及金额均待核时不能确认合档。所得 1 分时罚 1、5 分合档，0、6 分越界；所得 2 分时罚 1 分不足。 | `monetary_iff`、`unknown_gain` |
| 第80条拘留 | 对个人按严重情节单独核对，无所得也可命中。5、15 日合档，4、16 日越界。不将组织行为自动归责于负责人。 | `detention_iff` |
| 第77条第2至4款（补登记） | [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `CnLaw.Findings.NationalAudit.Administrative` 用 0 表示第4款未列禁考，与串通者 1–3 年、直接顶替者 2–5 年比较。第二项定理仅检验假设补丁的下限。 | `education_art77_organizer_lighter_than_lender`、`education_art77_patched_organizer_at_least_lender` |

| 条款 | 三态判断 | 定理 |
| --- | --- | --- |
| 第80条 | 违法所得未明时已排除扰乱行为则两项均否定，零罚款也不能满足并罚 | `monetary_status` |

第77条既有线索 `61ef340a68b7` 待复核，不能从单项禁考比较推出整体责任轻重。另核对[教育部令第33号所附《国家教育考试违规处理办法》](https://www.moe.gov.cn/jyb_xxgk/xxgk/zhengce/guizhang/202112/t20211206_585123.html)（2012年修正）第9条。成绩无效、停考范围与第79条的权限如何衔接，留待法学复核。未将规章条件写入本法，未处理治安管理处罚转介、刑责、工作人员处分、个案减免或合并执行。未认定新增缺陷。
