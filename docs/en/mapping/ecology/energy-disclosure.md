---

## Energy Law · Information duties and fines for refusal to rectify

[Energy Law of the PRC](https://www.nea.gov.cn/2024-11/09/c_1310787187.htm) (NPC text republished by the National Energy Administration), adopted 2024-11-08, effective 2025-01-01 under Art. 80. Law `cn_07_024`, module `CnLaw.Semantics.Ecology.Energy.Disclosure`, theorem prefix `CnLaw.Semantics.Energy`. The text and punctuation of each paragraph in Arts. 36, 43, 45, 65, 71–73 and 80 match `lexifina/china-law@8cfb75cf`.

| Provisions | Test | Theorem |
| --- | --- | --- |
| Art. 36(1)–(2) → Art. 72(i) | Even full disclosure by an energy supplier leaves a breach if public inquiry services are missing. Completeness is assessed externally and the list remains open. Full disclosure with unknown public query service leaves breach open. | `supply_iff`, `supply_status` |
| Art. 43(2) → Art. 72(ii) | A network operator must disclose both access and transmission capacity information and operational information as prescribed. Either omission suffices regardless of economic loss. | `network_iff` |
| Art. 45(2), last sentence → Art. 72(iii) | For a covered energy enterprise, late, untruthful or inaccurate data fail the test even if supplied. Applicability and deadlines require separate findings. | `costs_iff` |
| Art. 65(2) → Art. 72(iv) | A unit reported to the energy authority alone. If reporting to other relevant departments was required, unnecessary or unresolved, the breach is established, negated or unresolved respectively. | `reporting_iff` |
| Art. 72 | Any listed breach triggers an order to rectify plus a warning or public criticism by the competent energy authority or other relevant department at county level or above. | `initial_iff` |
| Art. 72 | Refusal to rectify the same matter triggers a CNY 100,000–200,000 fine. In fen, 9,999,999 and 20,000,001 fall outside, while 10,000,000 and 20,000,000 qualify. With a proven breach but unresolved refusal, in-band amounts remain unresolved. | `fine_iff`, `refusal_pending` |

Art. 65 uses “and” to list recipients. Art. 72 uses “or” for omissions. Check each prescribed duty separately without assuming universal dual filing or free choice. Review the applicable reporting rules and how data quality defects affect penalties. The model covers the ordinary statutory range where this law applies directly. Jurisdiction in a particular case, mitigation, exemptions and cumulative penalties remain outside scope. No new defect is asserted.

**Existing proofs registered without source changes**

| Provision | Existing result | Theorems |
| --- | --- | --- |
| [Art. 71](https://github.com/lean-cn-law/lean-cn-law/pull/1718) | Twice zero loss permits no positive fine. A floor on the cap is a research proposal only. Existing review item #06 remains open for assessment. | `CnLaw.Findings.NationalAudit.Ecological.energyLaw_art71_zero_loss_no_positive_fine` |
| [Art. 73](https://github.com/lean-cn-law/lean-cn-law/pull/1771) | For a listed emergency breach followed by refusal, the individual and entity bands of CNY 10,000–50,000 and 100,000–500,000 share no positive amount. Discretionary suspension and licence revocation are outside these proofs. | `CnLaw.Semantics.FixedFine.EnergyEmergency.admissible_iff`, `CnLaw.Semantics.FixedFine.EnergyEmergency.edges1`, `CnLaw.Semantics.FixedFine.EnergyEmergency.edges2`, `CnLaw.Semantics.FixedFine.EnergyEmergency.common_positive_iff` |
