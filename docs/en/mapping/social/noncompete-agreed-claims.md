# Reciprocal non-compete claims where compensation was agreed

Module `CnLaw.Semantics.Social.Labor.NoncompeteAgreedClaims`, namespace `CnLaw.Semantics.Labor.NoncompeteAgreedClaims`.

[Supreme People's Court Interpretation (I)](https://www.court.gov.cn/zixun/xiangqing/282121.html), Fa Shi [2020] No. 26, adopted 25 December and issued 29 December 2020, effective 1 January 2021, Article 37 addresses an employer's request for performance and a worker's request for compensation after performance, where both restriction and compensation were agreed and the employment contract is rescinded, subject to a different agreement. Unlike neighboring Articles 36 and 38, Article 37 does not expressly include expiry or other termination.

[Interpretation (II), Article 21](https://www.court.gov.cn/zixun/xiangqing/472691.html) ([full text, p. 8](https://www.ssf.gov.cn/portal/rootfiles/2025/09/01/1758444945387751-1758444945395746.pdf#page=8)), effective 1 September 2025, expressly repeals Article 32(1) of Interpretation (I) and gives Interpretation (II) priority over inconsistent earlier interpretations. Its Articles 13 and 15 also concern validity, reasonable scope and breach. Article 37 is not expressly repealed by Article 21; temporal and individual applicability still require separate assessment.

The model uses the registered corpus identity `labor_dispute_interp1` for Article 37(1); it does not claim registration as a national statute or complete text-to-rule verification. `claims` returns three-valued results for each request: established means the modeled default support conditions hold; negated means that default does not establish support, not that the claim must be dismissed; undetermined preserves uncertainty. The existence, validity, content and relevance of a different agreement require external determination for each request. The model does not decide its substantive effect or calculate compensation.

`claims_iff` characterizes each component and `both_iff` characterizes simultaneous support. `employer_independent` and `worker_independent` show that the other party's request or performance is not an additional prerequisite. `unknown_exception` preserves an unresolved exception; examples check performance, nonperformance, exceptions and source mismatches. These theorems do not establish facts or resolve disputed legal validity.

| Provision | Scope and limits | Theorems |
| --- | --- | --- |
| Article 37 | Characterizes each request and their joint default support conditions, independent paths, and unresolved exceptions. | `claims_iff`, `both_iff`, `employer_independent`, `worker_independent`, `unknown_exception`, `claims_negated_iff`, `claims_undetermined_iff`, `restriction_unknown_witness`, `source_text_lock` |

`claims_negated_iff` and `claims_undetermined_iff` characterize both actual outputs for every fact combination, including unresolved agreements and exceptions. `restriction_unknown_witness` rules out treating an unresolved restriction agreement as absent. `source_text_lock` fixes the quotation; the existing source checks fix identity, article, paragraph and edition.

[Labor Contract Law, Articles 23–24](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html), as amended in 2012, governs compensation, covered persons and the maximum restriction period; these requirements remain subject to separate assessment.
