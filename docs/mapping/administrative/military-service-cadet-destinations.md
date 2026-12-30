## 军校学员何时可以回父母现户口所在地？

模块 `CnLaw.Semantics.Administrative.MilitaryService.CadetDestinations`，命名空间 `CnLaw.Semantics.MilitaryService.CadetDestinations`。

《中华人民共和国兵役法》[第38至42条、第65条](https://bva.jinan.gov.cn/col44190/art/2021/art_44190_4764752.html)，[主席令第九十五号](https://www.mod.gov.cn/gfbw/qwfb/yw_214049/4892463.html)。2021年8月20日修订，2021年10月1日施行。2026年12月26日核对固定语料 `cn_04_006`（镜像 `8cfb75cfc5`）。

一名学员未达培养目标，父母已在其就读期间办好迁户手续。若院校安排他回入学前户口所在地，他可以改选父母现户口所在地。改走其他分流途径，第40条的选择权就失去依据。若他又被开除学籍，第41条可独立提供这一选择。选择父母现户口地后，第40条写的是接收安置，第41条只写办理。两条所列政府均为县、自治县、不设区的市、市辖区人民政府，依国家有关规定履职。

| 条款与抽取记录 | 查询与边界 | 定理 |
| --- | --- | --- |
| 39 第1款 i_63[0–1] | `diploma`、`officerOrNco` 共用完成学业且达标。院校发毕业证书，按规定任命为现役军官或者军士。第二记录主体“院校”仅供核对抽取，原文后句未单列任命机关。 | `issue_established_iff`、`concurrent_assessments` |
| 40 第1款 i_64[0–2] | `certificateAndDiversion` 由未达标或不符合要求触发，院校依国家和军队规定发相应证书并多途径分流。`diversionOption` 还要回籍分流和在读期间父母已办迁户。`reception` 查询已选父母处的接收安置。 | `issue_negated_iff`、`option_union`、`both_local_matters_iff` |
| 41 第1款 i_65[0–2] | `expulsionDefault` 以开除为回原籍依据。`expulsionOption` 同样核迁户，不要求分流。`processing` 查询已选父母处的办理。 | `original_destination_criteria`、`separate_local_matters`、`choice_and_transfer` |
| 42 第1款 i_66[0] | `soldierExtension` 核从现役士兵中招收。前三条各项输出与青年学生来源一致。 | `intake_equivalence` |
| 39–42 各第1款 | 对任意输入，依次确定毕业、分流、回籍和适用范围四个组合模型的输出及分量顺序；保留肯定、否定和待核三态。登记以首个结论所涉第39条为入口，并不局限于该条。 | `combined_models_expected` |

第38条说明青年学生来源，第42条把前三条适用于从现役士兵中招收的学员。这里的“原籍”专指入学前户口所在地。

`combined_models_expected` 对全部输入锁定四个组合模型的返回值和分量顺序；`combined_model_sources` 核对主法源和辅助法源的条号及顺序。前者与逐项判据一起保留肯定、否定和待核三种状态。

`applies` 逐项判断。每项同名的 `Model`、`Map`、`Projection` 对应同款节录。`parentsOption` 合并选择依据，`originalDestination` 计算两条路径下选择后的原籍去向。回籍依据成立时，若学员表示要去父母处，迁户手续的办理时间待核则选择资格和去向均待核，确认不在就读期间办理则仍回入学前户口所在地。若手续符合条件但学员明确不选，选择资格仍成立，去向也仍是入学前户口所在地。

培养评定、开除、迁户时间和选择由外部核实。两项培养判断独立输入，模型展示并存时的条文触发，不裁断现实中能否并存、效力顺位、具体职别、原籍政府责任或救济。条文没有在这些情形中规定申诉期限。

### 复现

```sh
python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_006 --articles 39-42
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_04_006 --articles 39-42 --file CnLaw/Semantics/Administrative/MilitaryService/CadetDestinations.lean
lake env lean CnLaw/Semantics/Administrative/MilitaryService/CadetDestinations.lean
```
