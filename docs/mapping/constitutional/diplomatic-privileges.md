## 使馆行政技术人员及家属何时能援用管辖和执行豁免？

[《中华人民共和国外交特权与豁免条例》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml)于1986年9月5日通过、公布并施行。[Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Immunity.lean)核对第20条第2款首句转引的民事、行政管辖抗辩和判决执行豁免。另按第一款核对外交代表家属的资格。已知事实不足以肯定或否定时保留未定。

模块 `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Immunity`，命名空间 `CnLaw.Semantics.DiplomaticPrivileges`。

| 条款 | 公开定理 | 规则与边界 |
|---|---|---|
| 第20条第1款 | `diplomatFamilyEligible_iff`、`diplomatFamilyEligible_negated_iff` | 外交代表的配偶或未成年子女须与其共同生活且非中国公民。第二款的永久居留限制不能移用于此。 |
| 第20条第2款 | `eligible_iff`、`eligible_negated_iff` | 行政技术人员本人或与其共同生活的配偶、未成年子女。请求者须非中国公民且不在中国永久居留。 |
| 第25条第3项、第14条第2款 | `prohibited_iff`、`prohibited_negated_iff`、`listed_iff`、`listed_negated_iff` | 私人身份继承诉讼独立成项。另一项要求诉涉在中国境内为私人利益从事的公务范围外职业或商业活动。 |
| 第15条第1、2款、第20条第2款 | `canInvoke_iff`、`canInvoke_negated_iff` | 仅公务行为可能援用。派遣国政府明示放弃、主动起诉后遭直接相关反诉均阻却援用。 |
| 第14条第3款、第15条第3款 | `executionImmune_iff`、`executionImmune_negated_iff`、`execution_unresolved` | 列举诉讼中须人身、寓所均不受侵犯才触发执行例外。管辖放弃不含执行放弃。合资格者在非列举案件中，另行明示放弃未查明时结果未定。 |
| 第20条第2款与第14、15条 | `private_unlisted_split` | 合资格者的非公务行为未落入列举诉讼且未另行明示放弃执行豁免时，不能援用管辖豁免，仍享有执行豁免。 |
| 第14条第2、3款、第15条第3款、第20条第2款、第25条第3项 | `private_gain_split` | 对已确认的非公务行为，私人利益是否查明会影响列举例外及执行豁免的判断。 |

### 私人利益尚未查明时，哪些结论可以确定？

设请求人符合第20条第2款的身份条件。诉讼涉及在中国境内从事的非公务职业或商业活动，已经排除私人身份继承诉讼。拟议执行既不侵犯人身也不侵犯寓所，且未另行明示放弃执行豁免。依[第14条](../../../corpus/national/cn_02_011/articles/第014条.md)与[第25条第3项](../../../corpus/national/cn_02_011/articles/第025条.md)，仅改变私人利益这一事实，模型得出下列结果。

| 为私人利益 | 落入列举例外 | 可援用管辖豁免 | 享有执行豁免 |
| --- | --- | --- | --- |
| 成立 | 成立 | 否 | 否 |
| 未查明 | 未定 | 否 | 未定 |
| 已排除 | 否 | 否 | 是 |

第20条第2款的公务限制已足以阻却援用管辖豁免。即便执行豁免被排除，仍须另行判断具体执行措施是否合法。

**复核线索**　[初筛 76ab3bf5ec4e](../../../reports/national_300_semantic_audit/all_screened.jsonl#L220) 的私人租房例中，改为私人身份继承诉讼且执行不侵犯人身、寓所，执行豁免即被排除。再改为侵犯寓所，豁免保留。隔离测试删除寓所条件后，全称定理和算例均失败。

第20条第2款但书只列民事、行政管辖豁免，未列执行豁免。初筛将这一点归入“立法有意留白”。这项分类尚待法学复核，不能据此认定立法意图。请结合[《维也纳外交关系公约》](https://www.mfa.gov.cn/web/wjb_673085/zfxxgk_674865/gknrlb/tywj/tyqk/200404/t20040408_7949263.shtml)第31、32、37条复核第20条但书的范围。模型未裁定第26、27条的对等措施、条约、保留或双边协议适用，也不判断其他身份、实际管辖权或执行措施合法性。
