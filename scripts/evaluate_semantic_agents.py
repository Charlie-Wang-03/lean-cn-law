"""Score the entire frozen suite offline. No endpoint, credentials or model needed."""
from __future__ import annotations

from pathlib import Path

import semantic_agent_runtime as runtime

SUITE = Path(__file__).resolve().parent / "tests/fixtures/semantic_agent"
PLAN_SHA256 = "12e0be169fa4c37ff55e31f6b6ab4756f885bce42df75fd16422b6ed370c7c08"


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
    reports = {}
    for model, state in traces():
        runtime.walk(state)  # No client or writer. Re-derive prompts, witnesses and proofs.
        reports[model] = runtime.metrics(state)
    return reports


if __name__ == "__main__":
    print(runtime.encode(score()))
