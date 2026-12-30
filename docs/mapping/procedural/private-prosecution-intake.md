# 刑事自诉的受理审查与救济（部分稿）

模块 `CnLaw.Semantics.Procedural.CriminalProcedure.PrivateProsecutionIntake`，命名空间 `CnLaw.Semantics.Procedural.CriminalProcedure.PrivateProsecutionIntake`。法源为《最高人民法院关于适用〈中华人民共和国刑事诉讼法〉的解释》法释〔2021〕1号，2021年3月1日起施行，使用仓内待登记标识 `spc-criminal-procedure-2021`，不作为全国法律覆盖登记。

- `intake`：第320条第二款九项劝撤和坚持不撤时不予受理；`intake_grounds_spec` 和 `intake_refusal_spec` 分别刻画。
- `postFiling`：第321条立案后劝撤或驳回的选择及新证据再诉；`post_filing_spec`、`renewed_spec` 分别刻画。此前撤回或驳回是否属于该条所述情形须外部认定。
- `policeLink`：第1条第一款第二项中的告知报案或移送的选择，`police_spec` 刻画触发，不选定具体方式。
- `appeal`：第322条上诉可能和二审发现错误后两种不同指令，分别由 `appeal_allowed_spec`、`appeal_refusal_spec`、`appeal_dismissal_spec` 刻画；指令须同时撤销原裁定。

事实由外部认定，三态输入的待核不是否定。此稿未建模第316、317条、320条第一款和十五日审查期限，新增的 `intake_all_statuses`、`postFiling_all_statuses`、`policeLink_all_statuses`、`appeal_all_statuses` 对全体三态输入给出结果等式；这些等式不是独立逐项真值表或法学正确性的证明；公安衔接与劝撤的适用顺序未作判断。模型和条文版本须独立法学复核后再用于送审。

各模型的 `*_source_location` 和 `appeal_supporting_location` 固定待登记标识、完整法名、通过日、条号与款项；这只是位置一致性证明，不证明语料已固定或现行效力。二审的两个输出各代表撤销原裁定与相应指令构成的整组规范触发，不证明法院已实施撤销或其同时性。
