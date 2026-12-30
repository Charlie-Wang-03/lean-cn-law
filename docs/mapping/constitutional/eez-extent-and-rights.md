## 专属经济区和大陆架的海域范围、主权权利与管辖列举、种群养护及航行飞越自由

《中华人民共和国专属经济区和大陆架法》 · cn_02_032 · 1998-06-26 通过、公布并施行

模块 `CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights`，命名空间 `CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights`。

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2 | 专属经济区为领海以外并邻接领海、从测算领海宽度基线量起延至二百海里的区域：距基线超过二百海里恒不在专属经济区内，二百海里以内由“在领海以外并邻接领海”的外部事实三态决定，待核保留待核；距离为负属非法输入。 | `eezStatus_none_iff`, `eezStatus_established_iff`, `eezStatus_negated_iff`, `eezStatus_undetermined_iff`, `eezStatus_boundaries` |
| 2 | 大陆架扩展到大陆边外缘，基线至大陆边外缘不足二百海里则扩展至二百海里：外缘距基线恒不小于二百海里，不足时为二百海里，达到或超过时即大陆边外缘，且随大陆边外缘距离单调不减；条文未设外缘上限，不引入条文之外的封顶数值。 | `shelfOuterLimit_none_iff`, `shelfOuterLimit_ge_200`, `shelfOuterLimit_eq_200_iff`, `shelfOuterLimit_eq_edge_iff`, `shelfOuterLimit_mono`, `shelfOuterLimit_boundaries` |
| 2 | 与海岸相邻或者相向国家关于专属经济区和大陆架的主张重叠时，划定界限须同时满足海岸相邻或相向关系、主张重叠、在国际法基础上、按照公平原则以及以协议划定；未经协议的单方划界主张不满足本款。 | `overlappingDelimitation_established_iff`, `overlappingDelimitation_negated_iff`, `overlappingDelimitation_without_agreement_negated` |
| 3 | 在专属经济区为自然资源的勘查、开发、养护、管理或者进行其他经济性开发和勘查（如利用海水、海流和风力生产能等）任一活动，中华人民共和国享有主权权利；专属经济区自然资源包括生物资源和非生物资源两类；对专属经济区与大陆架的人工岛屿设施结构建造使用、海洋科学研究、海洋环境保护和保全三类事项行使管辖权。 | `eezSovereignRight_established_iff`, `eezSovereignRight_negated_iff`, `eezResourceKinds_count_nodup`, `jurisdictionMatters_count_nodup`, `zoneJurisdiction_iff` |
| 4 | 对大陆架为勘查大陆架或开发其自然资源行使主权权利，并拥有授权和管理为一切目的在大陆架上进行钻探的专属权利（非资源目的钻探不触发资源开发主权权利，但独立触发钻探专属权利）；大陆架自然资源包括矿物、其他非生物资源与定居种生物三项，定居种须满足可捕捞阶段在海床上或海床下不能移动或者躯体须与海床或底土保持接触才能移动。 | `shelfSovereignRight_iff`, `shelfExclusiveDrillingRight_iff`, `shelf_non_resource_drilling_distinction`, `shelfResourceKinds_count_nodup`, `sedentarySpecies_iff` |
| 6 | 主管机关在专属经济区内对跨界种群、高度洄游鱼种、海洋哺乳动物、源自中国河流的溯河产卵种群、在中国水域内度过大部分生命周期的降河产卵鱼种五类对象行使养护和管理权；中国对源自本国河流的溯河产卵种群享有主要利益，即使该种群洄游至专属经济区以外该主要利益仍然成立。 | `managedSpecies_count_nodup`, `managedSpecies_anadromous_mem`, `speciesGovernance_authority_iff`, `speciesGovernance_primaryInterest_iff`, `anadromous_primary_interest_beyond_eez` |
| 11 | 任何国家在遵守国际法和中华人民共和国法律、法规的前提下，在专属经济区享有航行、飞越自由：两项守法任一被否定即不按本条享有，无被否定而有未定则未定。铺设海底电缆和管道另须路线经主管机关同意：三要件任一被否定即不成立（任一守法被否定时不论路线同意成立、否定或未定均为否定），无被否定而有未定才未定——路线同意未定仅在两项守法均未被否定时使整体未定；路线同意不门控航行飞越自由。 | `freedom_iff`, `freedom_negated_of_any_negated`, `freedom_undetermined_propagates`, `cableRoute_iff`, `cableRoute_consent_negated_blocks`, `cableRoute_compliance_negated_blocks`, `cableRoute_negated_iff`, `cableRoute_undetermined_iff`, `cableRoute_undetermined_propagates`, `freedom_without_route_consent` |

所引原文逐字核对仓库固定官方全文与逐条规范层。第5、7、9条涉外审批与第1、8、10、12至16条人工设施、海洋环保、执法紧追及附则分别在同目录相邻模块建模；对上游结构化规范记录中省略或概括的法定限定（如第2条第3款主张重叠海域客体、第3条第1款空间分层与其他经济性开发勘查活动、第4条第4款定居种生物法定判准、第6条第1款河流起源与水域生命周期连结点、第11条其他合法使用海洋便利与明列自由的关联限定），可执行规则与定理均按完整原文约束建模，逐条原文—规则机器核验（NormVerify）投影则严格收窄至已抽取区间并保留遗漏分句可见。距离与事实认定由外部测绘核定，领海宽度按《领海及毗连区法》核定，本模型不跨法预设下限数值。
