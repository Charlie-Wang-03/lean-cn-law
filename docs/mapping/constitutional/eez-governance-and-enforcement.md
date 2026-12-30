## 专属经济区和大陆架的立法目的、人工岛屿管辖与安全地带、海洋环保、执法紧追与附则

《中华人民共和国专属经济区和大陆架法》 · cn_02_032 · 1998-06-26 通过、公布并施行

模块 `CnLaw.Semantics.Constitutional.EEZContinentalShelf.GovernanceAndEnforcement`，命名空间 `CnLaw.Semantics.Constitutional.EEZContinentalShelf.GovernanceAndEnforcement`。

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 制度解释与实施须同时契合保障中华人民共和国对专属经济区和大陆架行使主权权利和管辖权、维护国家海洋权益两项法定目的；任一目的被否定时整体否定。 | `art1_purpose_iff` |
| 8 | 在专属经济区或大陆架建造、操作和使用人工岛屿、设施和结构属中国专属权利，须由中国直接建造或经中国授权管理，未经中国建造或授权管理的第三国设施为否定；中国对上述人工岛屿、设施和结构行使专属管辖权，除海关、财政、卫生、安全、出境入境五类明列领域外，“包括”引导下的其他人工设施管辖事项同样落入专属管辖权；主管机关在设施周围设置安全地带的权限与在已设安全地带内采取确保航行及设施安全适当措施的权限分两阶段独立核验，地带外行为不触发地带内措施权。 | `art8_construction_iff`, `art8_unauthorized_third_party_facility_negated`, `art8_jurisdiction_iff`, `art8_jurisdiction_non_exhaustive`, `art8_establish_safety_zone_iff`, `art8_take_measures_in_zone_iff`, `art8_safety_zone_stage_separation` |
| 10 | 中国主管机关为保护和保全专属经济区或大陆架海洋环境，针对防止、减少或控制海洋环境污染任一治理环节，有权采取必要措施；主体、海域、必要性、污染防治环节或保护保全目的任一被否定则不适用本条。 | `art10_environment_authority_iff` |
| 12 | 第1款限于在专属经济区行使生物资源勘查、开发、养护和管理主权权利时，为确保中国法律法规得到遵守，可采取登临、检查、逮捕、扣留、进行司法程序或其他必要措施；第2款覆盖在专属经济区和大陆架违反中国法律法规的一切行为，中国有权采取必要措施、依法追究法律责任并可以行使紧追权。二百海里外大陆架上的非生物资源违法行为不触发第1款生物资源执法，但独立触发第2款追责与紧追权。 | `art12_bio_enforcement_iff`, `art12_violation_response_iff`, `art12_shelf_beyond_eez_contrast` |
| 13 | 中国在专属经济区和大陆架享有的权利，仅在“本法未作规定”时依国际法和中国其他有关法律、法规行使；本法已有明文规定的事项直接适用本法对应条款，不走第13条补充通道。 | `art13_residual_right_iff`, `art13_expressly_provided_excluded` |
| 14 | 本法规定不影响中国享有的历史性权利：无论本法条款是否被援引或适用，历史性权利存续状态恒保持不变；任何援引本法规定主张减损中国已享有历史性权利的主张均被本条阻断。 | `art14_effective_historic_right_iff`, `art14_curtailment_barred_iff`, `art14_historic_right_invariance` |
| 15 | 授权中华人民共和国政府根据本法制定有关规定；非中华人民共和国政府或缺乏本法依据时不享有本条直接授权。 | `art15_rulemaking_iff`, `art15_other_body_excluded` |
| 16 | 本法自公布之日起（含公布当日）施行：公布公历日期与查询公历日期均合法时，查询日早于公布日为未施行（如 1998-06-25），公布当日及之后为已施行（如 1998-06-26）；公布日未核定或公历日期非法（如 1998-02-30）时失败关闭保持待核。 | `art16_commencement_boundary`, `art16_enacted_1998_06_26_boundaries` |

所引原文逐字核对仓库固定官方全文（1998-06-26 公布施行版）。本模块与同目录下的 `ExtentAndRights`（第2、3、4、6、11条）和 `Approval`（第5、7、9条）共同覆盖《中华人民共和国专属经济区和大陆架法》全部 16 条；对第8条第3款“航行安全”目标及第12条第1款“为确保中华人民共和国的法律、法规得到遵守”目的要件在上游结构化规范记录中的省略，可执行规则与定理均按完整原文约束建模，逐条原文—规则机器核验（NormVerify）投影严格限定于已抽取区间并保留遗漏分句可见。
