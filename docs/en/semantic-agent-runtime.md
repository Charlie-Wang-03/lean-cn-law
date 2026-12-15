# Semantic agent runtime and held-out evaluation

[中文](../semantic-agent-runtime.md) · [Runtime](../../scripts/semantic_agent_runtime.py) · [Workload and verifier](../../scripts/semantic_boundary.py) · [Frozen plan](../../scripts/tests/fixtures/semantic_agent/plan.json)

Which inputs satisfy an existing Boolean rule? A local model or a bisection policy proposes a threshold. Lean proves the claim or returns a checked counterexample to the proposer. Every turn can be checked without starting a model.

## Offline replay

Use a trusted checkout of this commit with the project's Lean 4.36.0 and Python environment. Provision build dependencies first. Run from the repository root.

~~~sh
lake build CnLaw.Semantics.CivilCommercial.Company.CompanyDeregistration \
  CnLaw.Semantics.Administrative.AdministrativePenalty.LateSurcharge \
  CnLaw.Semantics.Social.WorkInjury.FortyEightHours \
  CnLaw.Semantics.CivilCommercial.Contracts.ContractorPaymentRetention \
  CnLaw.Semantics.Social.WagePayment.ListCreditRepair \
  CnLaw.Semantics.Social.LaborContract.OvertimeHoursCap \
  CnLaw.Semantics.Social.Pension.ShanghaiResidentPensionDeath \
  CnLaw.Semantics.Social.Pension.PensionFifteenYearThreshold
python -m unittest discover -s scripts/tests -p test_semantic_agent_runtime.py
python scripts/evaluate_semantic_agents.py
~~~

The [evaluator](../../scripts/evaluate_semantic_agents.py) checks the plan digest and all three runs. It reconstructs observations, prompt digests, counterexamples and proofs in order before aggregating results. Missing tasks, excess turns, protocol drift, mismatched verdicts and Lean failures abort scoring. Routine unit tests cover structure and recovery. Run full replay separately.

The original plan and three traces retain protocol `921417e1`. Upstream turned `scripts/verify.py` into a forwarding entry point without changing the audit function's source. The new protocol pins the actual audit function source alongside task sources, runtime, proof templates and toolchain declaration. The runner reads structured Lean diagnostics and accepts one information result alongside deprecated-module warnings. Errors and other warnings stop the run. Sources, prompts and proof templates are unchanged from main. Only the offline suite accepts this specific pair of full digests, from the frozen plan to `67ada3ba`. It reconstructs the configuration in memory and leaves the records intact. Ordinary `evaluate` and resume still require an exact match. Use commit `8c0e2568` to replay individual legacy traces.

## Conditions and results

Development used `reviewOnTime` and `capReached`. Both models copied a numeric example during development. The final prompt removes that number and derives the direction and feasible interval from observations. Pause and resume were exercised on this split. Six other modules were held out from prompt tuning and are disjoint from the eight modules of [#1915](https://github.com/lean-cn-law/lean-cn-law/pull/1915). The author inspected source and used known answers and counterexamples to test the verifier. The plan was fixed locally before any model calls on the six tasks. There was no third-party blind evaluation or public preregistration.

Each task starts fresh with four turns and observations at zero and powers of two from 1 through 4096. Models see anonymous observations, corrections, direction and inclusive bounds, and return a proposal such as `{"op":"ge","cut":180}`. Bisection takes the floor of the midpoint of the same interval. Malformed, repeated, failed and interrupted calls consume turns. Both success rates use all six tasks.

| Proposer | First turn | Final | Attempts | Proved counterexamples | Input / output tokens | Total request time |
|---|---:|---:|---:|---:|---:|---:|
| Coder 1.5B | 1/6 | 6/6 | 15 | 9 | 2792 / 342 | 12.757 s |
| General 0.5B | 1/6 | 6/6 | 14 | 8 | 2575 / 319 | 6.895 s |
| Bisection | 1/6 | 6/6 | 15 | 9 | 0 / 0 | No model calls |

For `meetsFifteenYearRequirement`, Coder proposed minimum contributions of 256, 150 and 180 months. Lean established that 180 qualifies and 179 fails, then proved the equivalence at 180 for every natural number. The search preferentially exposes disagreements near actual transitions, giving strong feedback. The runs contain 26 proved counterexamples and 18 universal proof successes across six distinct targets. Neither model improved the success rate over bisection. One run per policy does not establish a model ranking or legal accuracy.

## Running, resuming and trust boundaries

~~~sh
mkdir -p .cache
rt=scripts/semantic_agent_runtime.py
fp=$(python "$rt" freeze)
python "$rt" run .cache/bisect.json --protocol "$fp" --split dev --adapter midpoint --model midpoint
python "$rt" run .cache/local.json --protocol "$fp" --split dev --model coder-1.5b --port 18763 --stop-after 1
python "$rt" run .cache/local.json --protocol "$fp" --split dev --model coder-1.5b --port 18763
python "$rt" evaluate .cache/local.json
~~~

The two live commands demonstrate pause and resume with the same file and require a local server. The measured setup used llama.cpp b13171 on CPU, `llama-server -m FILE -a ALIAS --host 127.0.0.1 --port 18763 -c 4096 -t 8 -np 1 --no-webui`, temperature zero and a 64-token output cap. See the plan for weight digests.

- `coder-1.5b` · [Qwen2.5-Coder-1.5B-Instruct Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-Coder-1.5B-Instruct-GGUF/tree/f86cb2c1fa58255f8052cc32aeede1b7482d4361)
- `general-0.5b` · [Qwen2.5-0.5B-Instruct Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67)

- Both models used the OpenAI-compatible adapter. Tests use mock responses for `--adapter ollama`. Calls use loopback only and reject redirects. Use public aliases and fresh paths for new runs. Keep the server and weights unchanged when resuming.
- Persist a reservation, a normalized answer and then a verdict. A SQLite lock excludes concurrent writers to the same path. Atomic replacement publishes each checkpoint. Resume rechecks prior verdicts and reuses saved answers. A reservation without an answer counts as interrupted. Client time excludes Lean. Missing token counts appear under `unknown_usage`. Checksums detect corruption. Replay cannot authenticate model identity, timing, usage or provenance.
- Only checked operators and natural numbers enter fixed Lean templates. Failure to find a discrepancy in 0 through 4096 still requires a proof over all natural numbers. Each verdict appends a regenerated proof to the current module source and audits its axioms. Saved proof text is never executed. Run only on trusted checkouts. This experiment leaves legal models, public theorems and CI unchanged and provides no doctrinal review.
