---

## Private Economy Promotion Law · Payment obligations and liability

[PRC Private Economy Promotion Law](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202506/t20250609_1960123.html), adopted on 2025-04-30 and effective from 2025-05-20 under Art. 78. All four quoted paragraphs match `lexifina/china-law@8cfb75cf` including punctuation. Module `CnLaw.Semantics.Economic.PrivateEconomy.Payments`, theorem prefix `CnLaw.Semantics.PrivateEconomy`.

| Provision | Tests for a single account payable | Theorems |
| --- | --- | --- |
| Art. 67(1) | State organs, public institutions and state-owned enterprises owe duties to private economic organizations regardless of size. Personnel changes and internal procedures cannot justify refusal or delay. Check the agreement separately for completion acceptance approval and final accounts audit. Unverified terms remain unresolved. | `public_account_iff`, `barred_reason_iff`, `process_always_barred`, `audit_wait_contract` |
| Art. 67(1) | Compulsory settlement based on audit results has a separate exception under laws or administrative regulations. Agreement alone cannot establish it. | `forced_audit_iff` |
| Art. 68(1) | A large enterprise procuring goods, works, services or other covered items from a small or medium-sized private economic organization breaches the prohibition by conditioning payment on third-party payment, even before arrears arise. | `third_party_iff` |
| Art. 73(1), payment branch | Refusal or delay in violation of law, administrative regulations or contract triggers correction by a competent authority. Resulting loss triggers compensation. Adverse consequences or impact independently trigger discipline for responsible leaders and directly responsible personnel. | `independent_breach`, `correction_iff`, `consequences_iff`, `payment_breach_status` |
| Art. 73(2) and overlap | A large state-owned enterprise delaying payment to a small or medium-sized private economic organization on internal process grounds can meet both paragraphs. Changing only the creditor’s size can leave paragraph 1 applicable alone. Neither payment branch applies without refusal or delay. | `large_liability_iff`, `soe_overlap`, `no_refusal_or_delay` |

The model assumes this edition applies. Art. 77 status, size, other covered items, other grounds of breach and causation require external findings. A negative result excludes only the tested route. Audit oversight, court procedure, government commitments, specific deadlines and compensation amounts are outside scope. Overlap does not imply double recovery. Coordination of remedies awaits legal review. See also the [SME payment regulations](https://www.miit.gov.cn/xwfb/gxdt/sjdt/art/2025/art_2610a93b60554b9c81d6e37c2bc8232f.html) and the [SPC reply on third-party payment conditions](https://www.court.gov.cn/zixun/xiangqing/441281.html). SME status alone does not establish private status, and the model draws no conclusion on contract validity from the prohibition alone.
