---

## 网络安全法 · 关键设备与专用产品准入、关基采购安全审查与罚则

[国家网信办发布的《中华人民共和国网络安全法》全文](https://www.cac.gov.cn/2025-12/29/c_1768735112911946.htm)（2016-11-07 通过，根据 2025-10-28 第十四届全国人大常委会第十八次会议《关于修改〈中华人民共和国网络安全法〉的决定》〔中华人民共和国主席令第六十一号〕修正，2026-01-01 施行，`cn_05_048`；与固定镜像 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 逐字核对，本专题所涉第25、37、63、67、70、73、79、80条正文及标点完全一致，无异文）。
新模块 `CnLaw.Semantics.Economic.Cybersecurity.SupplyChainReview`，定理命名空间 `CnLaw.Semantics.Cybersecurity.SupplyChainReview`。金额以整数人民币“分”（`Nat`）计量，事实条件采用强 Kleene 三值逻辑（`established` / `negated` / `undetermined`）。

| 条款 | 可核验规则与关键边界 | 定理 |
| --- | --- | --- |
| 第79、80条 | 一般网络与存储、处理国家秘密信息的网络均须遵守本法（第79条叠加保密法律、行政法规，并非豁免）；军事网络由中央军委另行规定（第80条排除）。 | `scope_iff`、`stateSecret_cumulative`、`military_excluded`、`requires_secrecy_law_too_status` |
| 第25条 | 列入目录的网络关键设备和网络安全专用产品，按强制性国标由具备资格机构“安全认证合格或者安全检测符合要求”择一即满足准入，无需重复两项。 | `art25_clearance_iff`、`art25_single_path_suffices`、`art25_supplyCleared_iff`、`art25_supply_cleared_status` |
| 第63条 | 须先排除“法律、行政法规另有规定”但书（未查明保持未定）。基本3项措施与情节严重4项附加措施分列；违法所得不足10万元（`< 10,000,000` 分，含0分）处2万—10万元，10万元以上处1—5倍，上下限单调不减且在 `9,999,999` 分与 `10,000,000` 分间存在下限+8万元、上限+40万元的1分钱切档跳跃（10万元为两侧唯一共同合法额）。 | `art63_applicable_iff`、`art63_specialLaw_displaces`、`art63_specialLaw_unknown_pending`、`art63_measure_iff`、`art63_fineAllowed_iff`、`art63_fineBand_wellFormed`、`art63_threshold_cliff`、`art63_fineBand_monotone`、`art63_applicable_status` |
| 第37、67条 | 第37条在“采购”可能影响国家安全的产品/服务时要求通过国家安全审查；第67条要求实际“使用”未经审查或未通过审查的产品/服务才触发处罚，已采购未使用的情形落入要件落差。单位罚款为采购金额1—10倍，直接负责主管人员和其他直接责任人员均为1万—10万元；采购金额为0分时单位罚款退化为仅允许0分而个人罚款仍为1万—10万元。 | `art37_reviewRequired_iff`、`art37_art67_procured_unused_gap`、`art67_penalty_iff`、`art67_entityFine_iff`、`art67_personFine_iff`、`art67_zero_procurement_collapse`、`art67_positive_procurement_positive_fine`、`review_deficient_status`、`art37_review_required_status`、`art37_duty_breached_status`、`art67_penalty_triggered_status` |
| 第73条 | 2025年新增转致条款：违反本法且具有《行政处罚法》从轻、减轻或不予处罚情形的，依其规定处理；无违法行为时不进入转致。 | `art73_referral_iff`、`art73_no_violation_negated`、`art73_referral_applies_status` |
| 第70条第1款（补登记） | [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 已核验网络运营者拒绝、阻碍监督检查或拒不提供技术支持和协助，拒不改正或情节严重时单位处5万—50万元、责任人员处1万—10万元（`[5,000,000, 10,000,000]` 分为两档公共正数区间）。 | `CnLaw.Semantics.FixedFine.NetworkOversight.admissible_iff`、`CnLaw.Semantics.FixedFine.NetworkOversight.edges1`、`CnLaw.Semantics.FixedFine.NetworkOversight.edges2`、`CnLaw.Semantics.FixedFine.NetworkOversight.common_positive_iff` |

**配套规范与跨法衔接**　核查了《关键信息基础设施安全保护条例》（国务院令第745号，2021-09-01 施行）、《网络安全审查办法》（国家网信办等13部门令第8号，2022-02-15 施行）、《网络关键设备和网络安全专用产品目录》及相关认证检测联合公告，以及《中华人民共和国密码法》第26条关于商用密码产品列入上述目录避免重复检测认证的转致（仓库已有跨法对照见 `CnLaw/Semantics/Administrative/Cryptography/AdditionalFines.lean`；另《英雄烈士保护法》映射见 `docs/mapping/constitutional/heroes-martyrs.md`）。模型未将部门规章或标准条款直接替代法律明文要件。

**待法学复核边界（不预先定性为立法缺陷）**
1. **第37条“采购”与第67条“使用”落差**（`art37_art67_procured_unused_gap`）：关基运营者已签订合同完成采购但尚未上线使用时，是否仅能依监督检查或行政指导介入，抑或可由“使用”的广义解释涵盖，留待法学复核。
2. **第67条零对价采购基数**（`art67_zero_procurement_collapse`）：免费、开源或赠与的网络产品/服务是否落入第37条“采购”范畴，以及若落入时第67条“采购金额”能否按市场公允价值或同类价格认定（待补解释空白 候选），留待法学复核。
3. **第63条10万元切档跳跃**（`art63_threshold_cliff`）：全国300部法律初筛编号 `9df5f2ec82b7` 已初步归类为立法分档裁量（立法有意留白），本模型仅精确证出1分钱临界点上+8万元下限/+40万元上限的数学跳跃与单调性，供结合第73条《行政处罚法》过罚相当原则复核。
4. **独立 Norm 对照状态**：本专题尚无 `CnLawNormVerify` 独立 Norm 对照记录，所有模型绑定均属结构性法源—解释关联，不代表法学解释终局定论。
