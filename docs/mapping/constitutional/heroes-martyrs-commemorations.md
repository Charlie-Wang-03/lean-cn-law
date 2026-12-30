## 9月30日谁应办纪念活动，清明学校办活动还要邀请遗属代表吗？

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.Commemorations`，命名空间 `CnLaw.Semantics.HeroesMartyrs.Commemorations`。

[《中华人民共和国英雄烈士保护法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f01f57e84ad14981bb095cc865946bd5.html)第5、6条，2018年4月27日通过，依第30条自2018年5月1日起施行。[截至2026年8月28日的现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)列2018年通过版。[11月6日修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。固定语料取 `corpus/national/cn_02_045/source.json`，版别键为通过日。

假设学校确认在清明举行英雄烈士纪念活动，未邀请遗属代表。第6条要求结合实际情况安排。按第5条第3款所写的活动性质核对，会标出漏邀。如果把前款的日期限制带入第三款，则在9月30日以外不标出。两种读法的差异可复验，模型不裁定哪种解释有约束力。仅知无人到场，邀请情况仍待核。

| 条款与投影 | 可核验的判断 | 公开定理 |
| --- | --- | --- |
| 5(1) `annualProjection` | 每年9月30日。国家应在首都北京天安门广场人民英雄纪念碑前举行缅怀英雄烈士的纪念仪式。日期无效待核，仪式或地点任一明确不符即可确认当日缺项。 | `annual_iff`、`invalid_pending`、`state_gap_iff` |
| 5(2) `mandatoryProjection` | 县级以上地方政府含县级，军队有关部门独立触发。已确认的地方政府按低于、等于、高于县级输入。漏办不能同时算作同场活动漏邀。 | `grade_iff`、`duty_iff`、`local_omission_iff`、`local_omission_negated_iff`、`local_omission_roles_equivalent`、`distinct_omissions` |
| 5(3) `guestProjection` | 按实际举行和邀请事实查漏邀。抽取主体“举行英雄烈士纪念活动的主办方”为归纳语，按固定字段核对。 | `invitation_iff`、`day_only_complete`、`reading_split` |
| 6(1) `contextualProjection` | 清明节或重要纪念日，七类主体任一命中即进入结合实际安排的范围。军队有关单位若又是有关部门，当日义务仍独立成立。 | `assessment_iff`、`assessment_negated_iff`、`occasion_pending`、`concurrent` |

第6条保留抽取关系 `permission` 和条件“根据实际情况”。清明节、重要纪念日、身份和实际举办情况由外部核实，未核或矛盾的单项事实记未定。已知另一项足以决定时仍可得确定结果。未命中不推出免责。模型不评价制裁、人数或其他法律义务。

第5条第2款在末项主体后补回当日举行义务，第3款在邀请行为前补回举行活动的条件。第6条首项带日期，末项带连词、实际情况和组织行为。先拆主体字段，再补日期，避免把“清明节和重要纪念日”中的“和”误作主体分隔符。

复现时先运行 `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_02_045 --articles 5 6`，再运行 `lake env lean CnLaw/Semantics/Constitutional/HeroesMartyrs/Commemorations.lean` 检查定理和文末算例。

`local_omission_roles_equivalent` 证明：地方政府路径排除军队部门身份时，其余身份无论三态取值如何都不改变漏办结果；这不影响其他路径对多重身份的判断。
