"""Compile independent evidence-boundary examples against their production imports."""
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
TOPICS = ("Residents", "Fisheries", "Tourism", "FarmerBurden", "Relic", "Donation")


class EvidenceBoundaryTests(unittest.TestCase):
    def test_separate_topics(self):
        imports_by_topic: dict[str, list[str]] = {}
        paths: dict[str, Path] = {}
        for topic in TOPICS:
            with self.subTest(topic=topic):
                path = Path("tests/semantics") / f"{topic}Evidence.lean"
                paths[topic] = path
                lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
                imports = [line.removeprefix("import ") for line in lines
                           if line.startswith("import CnLaw.Semantics.")]
                self.assertTrue(imports, topic)
                imports_by_topic[topic] = imports
        merged_imports = sorted({imp for values in imports_by_topic.values() for imp in values})
        if merged_imports:
            with self.subTest(topic="merged-build"):
                subprocess.run(["lake", "build", *merged_imports], cwd=ROOT, check=True)
        for topic in TOPICS:
            with self.subTest(topic=topic):
                subprocess.run(["lake", "env", "lean", str(paths[topic])], cwd=ROOT, check=True)
