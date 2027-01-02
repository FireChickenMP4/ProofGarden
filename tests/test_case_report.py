"""分别计量普通搜索、完整分类、超深合成和未完成的局部使用。"""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import case_report
import cases


class CaseReportTests(unittest.TestCase):
    def setUp(self):
        miss = {"status": "budget", "probes": 256, "retrieved": []}
        yes = {"status": "solved", "probes": 1, "used": [], "retrieved": []}
        part = dict(yes, used=["a"], retrieved=["a"])
        empty = {"status": "exhausted", "probes": 6, "retrieved": []}
        failed = {"status": "incomplete", "probes": 77, "parts": [empty, empty]}
        self.row = {"name": "t", "round": 2, "base": miss, "growing": miss,
                    "pivots": [{"slot": 0, "family": "Bool"}, {"slot": 2, "family": "Nat"}],
                    "children": [{}, {}], "prefix": {"status": "budget", "probes": 64},
                    "parent": failed, "local": failed,
                    "reuse": {"status": "solved", "probes": 67, "parts": [part, part], "used": ["a"]}}
        self.early = {"name": "skip", "root": "Other", "pivots": [], "base": yes, "growing": miss}
        self.partial = dict(self.row, name="partial", reuse=dict(failed, parts=[part, empty], probes=72))

    def test_only_count_complete_transfers(self):
        rows = [self.row, self.early, self.partial]
        stats = case_report.summarize(rows, {2: [{"name": "a"}]})
        self.assertEqual(stats["active"], 2)
        self.assertEqual(stats["sites"], 4)
        self.assertEqual(stats["transfers"], ["t"])
        self.assertEqual(stats["strict_transfers"], ["t"])
        self.assertEqual(stats["partial"], ["partial"])
        self.assertEqual(stats["branches"]["reuse"]["used_sites"], 3)
        self.assertEqual(stats["branches"]["reuse"]["solved_with_retrieval"], 3)
        self.assertEqual(stats["branches"]["reuse"]["completed_with_use"], 1)
        self.assertEqual(stats["pairs"]["local_to_reuse"], {"gain": 1, "loss": 0, "neither": 1, "both": 1})
        self.assertEqual(stats["arms"]["reuse"], {"solved": 2, "probes": 140})

    def test_retrieved_is_not_used(self):
        old = dict(self.early, growing=dict(self.early["base"], retrieved=["a"]))
        self.row["reuse"]["parts"] = [dict(p, used=[]) for p in self.row["reuse"]["parts"]]
        self.row["reuse"]["used"] = []
        stats = case_report.summarize([self.row, old], {2: [{"name": "a"}]})
        self.assertEqual(stats["growing_changes"], 1)
        self.assertEqual(stats["growing_uses"], 0)
        self.assertEqual(stats["branches"]["reuse"]["solved_with_retrieval"], 2)
        self.assertEqual(stats["branches"]["reuse"]["used_sites"], 0)
        self.assertEqual(stats["transfers"], [])

    def test_depth_and_empty_module(self):
        blocked = dict(self.row, reuse=dict(self.row["reuse"], status="depth", depth=4))
        result = case_report.summarize([blocked], {2: [{"name": "a"}]})
        self.assertEqual(result["branches"]["reuse"]["targets"]["depth"], 1)
        self.assertEqual(result["arms"]["reuse"]["solved"], 0)
        self.assertEqual(result["transfers"], [])
        summary = case_report.breakdown([self.early], {"none": ["Else"], "old": ["Other"]})
        self.assertEqual(summary["none"]["targets"], 0)
        self.assertEqual(summary["old"]["targets"], 1)

    def test_one_path_per_completed_branch(self):
        left = {"name": "t", "ctor": "Bool.false"}
        right = {"name": "t", "ctor": "Bool.true"}
        row = dict(self.row, children=[left, right],
                   local={"parts": [{"status": "solved", "trace": ["of_eq_true", "Eq.refl"]},
                                    {"status": "budget"}]})
        stats = case_report.direct_paths([row, self.early], [left, left, right])
        self.assertEqual(stats, {"of_eq_true -> Eq.refl": 1, "unsolved": 1})
        with self.assertRaises(ValueError):
            case_report.direct_paths([row], [dict(left, name="other")])

    def test_variable_pairing(self):
        rows = [self.row, self.early]
        other = [dict(self.partial, name="t"), self.early]
        last = case_report.sensitivity(rows, other)
        self.assertEqual(last["switches"], 1)
        self.assertEqual(last["family_changes"], 1)
        self.assertEqual(last["first_to_last"]["reuse"]["loss"], 1)
        self.assertEqual(last["first_to_last"]["reuse"]["gain"], 0)
        with self.assertRaises(ValueError):
            case_report.sensitivity(rows, other[::-1])
        with self.assertRaises(ValueError):
            cases.alternative(rows, [], {})

    def test_last_keeps_original_prefix_and_choices(self):
        early = {"status": "solved", "probes": 1, "wave": 0, "trace": ["Eq.refl"],
                 "proofHash": 1, "expandedHash": 1, "used": []}
        ordinary = dict(early, retrieved=[])
        alt = {"name": "t", "prefix": early, "pivots": self.row["pivots"]}
        row = dict(alt, base=ordinary, growing=ordinary, keys=[], round=2)
        with patch.object(cases.archive, "raw", return_value={"bank": {}, "targets": {}}):
            self.assertEqual(cases.alternative([row], [alt], {2: []}), [row])
            for bad in (dict(alt, prefix=dict(early, probes=2)), dict(alt, base=ordinary),
                        dict(alt, pivots=alt["pivots"][::-1]), dict(alt, children=[])):
                with self.subTest(changes=bad), self.assertRaises(ValueError):
                    cases.alternative([row], [bad], {2: []})


if __name__ == "__main__":
    unittest.main()
