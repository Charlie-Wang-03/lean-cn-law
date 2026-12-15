"""Score the entire frozen suite offline. No endpoint, credentials or model needed."""
from __future__ import annotations

from pathlib import Path

import semantic_agent_runtime as runtime

SUITE = Path(__file__).resolve().parent / "tests/fixtures/semantic_agent"
PLAN_SHA256 = "12e0be169fa4c37ff55e31f6b6ab4756f885bce42df75fd16422b6ed370c7c08"
# Only this historical plan may cross the verifier relocation and dev-only import migration. Both endpoints
# are fixed. A new source, prompt or audit policy requires a fresh evaluation.
FROZEN_PROTOCOL = "921417e1c9dceacd8e7649b31f4ecfdc4a0603f417f135ceaee187c20a772aa3"
REPLAY_PROTOCOL = "b9d213e7dd59ba68e900d04ca30eca51e1767c4083052464a79ced74907d93c7"


def traces():
    raw = (SUITE / "plan.json").read_text(encoding="utf-8")
    runtime.require(runtime.digest(raw) == PLAN_SHA256, "changed evaluation plan")
    plan = runtime.decode(raw)
    for run in plan["runs"]:
        model = run["model"]
        state = runtime.read(SUITE / (model + ".json"))
        expected = {k: plan[k] for k in ("protocol", "split", "tasks", "rounds")}
        expected.update(adapter=run["adapter"], model=model)
        runtime.require(runtime.encode(state["plan"]) == runtime.encode(expected), "wrong run")
        yield model, state


def score():
    runtime.require(runtime.protocol() == REPLAY_PROTOCOL, "changed replay inputs")
    reports = {}
    for model, state in traces():
        runtime.require(state["plan"]["protocol"] == FROZEN_PROTOCOL, "unknown frozen protocol")
        # In-memory only. Never migrate live checkpoints or edit the evidence.
        replay = dict(state, plan=dict(state["plan"], protocol=REPLAY_PROTOCOL))
        runtime.walk(replay)  # No client or writer. Re-derive prompts, witnesses and proofs.
        reports[model] = runtime.metrics(state)
    return reports


if __name__ == "__main__":
    print(runtime.encode(score()))
