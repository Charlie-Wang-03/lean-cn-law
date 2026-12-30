# Which Lean verification jobs should run again?

[中文](../../tooling/declaration-impact.md) · [LeanLawBench tasks and records](../leanlawbench.md)

Predict which jobs to rerun from compiled declarations, then run the full workload independently to check the predictions. This offline experiment grants no cache reuse and makes no decision about legal applicability or prior reviews. Use only trusted checkouts. Lake and Lean execute project code.

## Trace a change to a job

Use Python 3.11+ and the pinned Lean 4.36.0 at the repository root. This Bash example uses the royalty rounding module. Each stable job ID maps to one or more fully qualified declarations. For a control, repeat on the same tree and expect an empty `selected` list. For a revision pair, generate the second snapshot in another clean checkout using the same tools and output directory.

```sh
OUT=$(mktemp -d)
MOD=CnLaw.Examples.IncomeTaxRoyaltyRounding
printf '{"gap":["%s.tax_gap"]}\n' "$MOD" > "$OUT/jobs.json"
python scripts/declaration_impact.py snapshot "$MOD" > "$OUT/before.json"
# For a no-change control, repeat against the same checkout.
python scripts/declaration_impact.py snapshot "$MOD" > "$OUT/after.json"
python scripts/declaration_impact.py diff "$OUT/before.json" "$OUT/after.json" "$OUT/jobs.json"
python -m unittest discover -s scripts/tests -p test_declaration_impact.py
python scripts/tests/declaration_impact_e2e.py
```

The fixed-commit coverage check triggers these end-to-end tests by changed path. The audit imports the extractor alongside other verification modules. Only a single extraction run creates a command-line entry point. The rerun plan never skips CI checks.

Read `paths.before` and `paths.after` from each job root towards a changed declaration. An edge gives the caller, reference kind and callee. An empty path means the root itself changed. Each side retains one shortest witness per affected root. For example, the proof of `tax_gap` uses `taxable_gap` and `tax_step`. Both edges carry the label `proof`. The existing legal review extractor continues to follow propositions and definitions only.

- A snapshot tracks references in types, definitions and proofs within the project. Indexed subexpressions preserve sharing. Encoding discards source metadata and local binder names but keeps binder visibility, constants, literals and constructor order. Fingerprints measure compiled structure. They do not decide semantic equivalence.
- `delta` separates additions, deletions and same-name changes. An added declaration with the same fingerprints and edges in the same module is only a rename candidate. Multiple matches are possible. Both names remain in the analysis.
- Checksums detect local drift without authenticating the producer. The revision digest covers source modules in the graph. Record Git revisions separately. Toolchain, Lake input, extractor or scope drift, corrupt snapshots and dangling references trigger full selection. Jobs without resolvable roots stay selected. Discard the plan if building or collection fails.
- The graph cannot capture every effect of parsing, macros, instance search, attributes or compiler behavior. Absence of a path never waives required checks.

An end-to-end control keeps the statement `3 ≤ 4` fixed. Only the proof uses `limit`. Changing it from 4 to 2 breaks the consumer. With the proof edge present the planner selects that file. Removing the edge misses the failure. Changing an unrelated definition in the same module leaves the consumer unselected and compiling successfully. This synthetic control is separate from historical workloads.

## 32 mutations

Use a clean checkout on a native Linux or WSL2 filesystem with sources matching the Git index. Execution is serial by default. These two commands reverse the arm order to expose warm-up effects.

```sh
python scripts/benchmark_declaration_shadow.py --workers 3 --full-first > "$OUT/full-first.json"
python scripts/benchmark_declaration_shadow.py --workers 3 > "$OUT/shadow-first.json"
```

The two arms share the dependency build and original checks. Each compiles every mutant afresh. The incremental arm overlays the newly compiled target on the old graph, using existing consumer edges to predict direct importers before recompiling them. Standalone scripts without library roots remain selected. The full arm compiles every planned consumer, including the suffix after the first rejection. Count this separately from the direct-import collector, which stops on first rejection. Tasks with no direct importer still run locally.

One decision covers a mutant and a direct consumer. A positive requires a passing original and a downstream proof rejection on the mutant. Both arms must agree on classification, declarations and line for selected calls. Unconfirmed target loading, environment errors or a failing original abort the measurement.

## Six frozen tasks

Use a trusted repository containing the historical commits below. The three pairs exercise a shared dependency change, a single-task dependency change and an unrelated change. Each pair uses the same three public proposal traces.

```sh
for rev in 635c0004 991d56a1 778fd15a 46558977 e4124c09 f22dbdf7; do
  mkdir "$OUT/$rev"
  git archive "$rev" CnLaw lean-toolchain lakefile.toml lake-manifest.json | tar -x -C "$OUT/$rev"
done
for pair in 635c0004:991d56a1 778fd15a:46558977 e4124c09:f22dbdf7; do
  python scripts/benchmark_declaration_holdout.py "$OUT/${pair%:*}" "$OUT/${pair#*:}" > "$OUT/${pair#*:}.json"
done
```

Recheck the earlier version against the frozen records. Select proposals on the later version using paths from the target functions in both snapshots. Independently rerun everything on the later version and compare complete proofs or counterexamples to the earlier run. Count each proposal once. Repeated proposals belong to the same task. Reject changes to task sources or the pinned protocol. Keep this workload separate from mutations.

If all verdicts stay the same, even an empty selection misses nothing. Use the actual rejection cases and the proof-edge control above to test detection.

## Reading the report

- `miss_rate` divides missed changes by all observed changes. `false_positive_rate` divides selected unchanged calls by all unchanged calls. Conservative fallbacks count as selections. `fallback_rate` divides fallback calls by all calls. Empty denominators yield `null`. A miss preserves the report and returns a nonzero exit status.
- `prepared_ns` measures common preparation. This includes planning, building and original calls for mutations, or building both versions and replaying the earlier one for frozen tasks. `full_ns` and `incremental_ns` time each arm separately, including extraction and selection in the latter. Each `*_total_ns` adds preparation once and measures wall time through arm completion, excluding interpreter startup and final serialization. Adding both totals double counts preparation.
- Keep reports, logs and build artifacts local. Order, load and toolchain warm-up affect timings. Fewer calls need not translate into proportional wall-time savings.
