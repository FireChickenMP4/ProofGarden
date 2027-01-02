"""小型本地回归。完整留出验证由 python3 pilot.py 独立执行。"""
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import pilot


def fixture():
    size = {"calls": 28, "dag": 40, "tree": 60}
    changed = {"size": {"calls": 8, "dag": 41, "tree": 35}, "raw": 1, "uses": [1] + [0] * 7}
    same = {"size": size, "raw": 0, "uses": [0] * 8}
    return {
        "row": [
            {"root": "A", "name": "x", "paired": True, "base": size, "support": same, "frequency": changed},
            {"root": "A", "name": "y", "paired": False, "base": size, "support": same, "frequency": same},
        ],
        "family": [{"root": "A", "targets": 2, "total": 3}],
        "helper": [{"arm": arm, "pair": pair, "axioms": [],
                    "body": {"calls": 2, "dag": 3, "tree": 6}, "type": {"calls": 0, "dag": 2, "tree": 3}}
                   for arm, pairs in pilot.selection().items() for pair in pairs],
    }


class PilotTests(unittest.TestCase):
    def test_session_timeout_separate_from_search_budget(self):
        with patch.object(pilot.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "", "")) as call:
            pilot.invoke({}, "--stdin")
            self.assertEqual(call.call_args.kwargs["timeout"], 600)
            pilot.invoke({}, "--stdin", timeout=3 * 3600)
            self.assertEqual(call.call_args.kwargs["timeout"], 3 * 3600)

    def test_diagnostics_survive_large_record_output(self):
        records = "PILOT carry " + "x" * 3000 + "\n"
        err = "<stdin>:8:1: error: missing reference"
        with patch.object(pilot.subprocess, "run", return_value=subprocess.CompletedProcess(
                [], 1, err + "\n" + records, "")):
            with self.assertRaisesRegex(RuntimeError, "missing reference") as result:
                pilot.invoke({}, "--stdin")
            self.assertNotIn("PILOT carry", str(result.exception))

    def test_keep_unmatched_targets_and_charge_once(self):
        report = pilot.summarize(fixture(), ("A",))
        total = report["all"]
        self.assertEqual((total["targets"], total["paired"]), (2, 1))
        self.assertEqual(total["frequency"]["net"], {"calls": 4, "dag": -41, "tree": -47})
        self.assertEqual(total["frequency"]["larger_dag"], 1)
        self.assertEqual(total["support"]["net"]["calls"], -16)
        self.assertEqual(report["omit_one"], {"name": "x", "support": -16, "frequency": -16})

    def test_cannot_drop_duplicate_or_swap(self):
        for mutation in ("drop", "duplicate", "reorder", "axiom"):
            events = fixture()
            if mutation == "drop":
                events["row"].pop()
            elif mutation == "duplicate":
                events["row"][1]["name"] = "x"
            elif mutation == "reorder":
                helpers = events["helper"]
                helpers[0], helpers[1] = helpers[1], helpers[0]
            else:
                events["helper"][0]["axioms"] = ["sorryAx"]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                pilot.summarize(events, ("A",))

    def test_fingerprint_excludes_measurements_only(self):
        events = fixture()
        digest = pilot.fingerprint(events)
        events["timing"] = [{"kernelNs": [10, 12, 15]}]
        self.assertEqual(digest, pilot.fingerprint(events))
        events["row"][0]["frequency"]["raw"] += 1
        self.assertNotEqual(digest, pilot.fingerprint(events))

    def test_kernel_and_round_trip(self):
        run = subprocess.run([sys.executable, str(pilot.ROOT / "scripts/search/pilot.py"), "--smoke"], cwd=pilot.ROOT,
                             capture_output=True, encoding="utf-8", timeout=120)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
        self.assertIn("[完成]", run.stdout)
