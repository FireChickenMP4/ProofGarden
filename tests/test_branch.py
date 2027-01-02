"""分叉记录需要独立核对菜单位置、共享预算和完整路径。"""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import branch


class BranchTests(unittest.TestCase):
    def setUp(self):
        self.past = [{"name": "earlier"}]
        base = {"status": "budget", "wave": 3, "probes": 256, "retrieved": []}
        self.old = [{"name": "goal", "base": base}]
        self.point = {
            "wave": 2, "slots": 1, "before": 8, "visits": [[3, 2, 42]],
            "path": ["split"], "queue": 2, "holes": True,
            "base": {"decisions": "XX", "probes": 2, "matches": []},
            "stored": {"decisions": "m", "probes": 2, "matches": [
                {"index": 0, "status": "solved", "trace": ["split", "Search.Carried.0", "@0"],
                 "probes": 2, "pending": 0, "proofHash": 5, "expandedHash": 8}]},
        }
        self.row = {"name": "goal", "outcome": deepcopy(base), "direct": ["@0"],
                    "steps": ["split"], "nodes": [self.point]}

    def validate(self, row):
        with patch.object(branch, "base_menu", return_value=["@0", "split"]):
            branch.validate([row], self.past, self.old)

    def test_scope_and_visit_checks(self):
        self.validate(self.row)
        for key, value in [("before", 256), ("slots", 0), ("visits", [[2, 1, 42]]),
                           ("visits", [[3, 1, 42]]), ("path", ["@0"]), ("queue", 0)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(dict(self.row, nodes=[dict(self.point, **{key: value})]))
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, nodes=[self.point, dict(self.point, before=9)]))
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, outcome=dict(self.row["outcome"], probes=255)))

    def test_duplicate_or_unlogged_choices(self):
        for key, value in [("decisions", ""), ("decisions", "X"), ("decisions", "Mm"),
                           ("matches", []), ("probes", 3)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                row = deepcopy(self.row)
                row["nodes"][0]["stored"][key] = value
                self.validate(row)

    def test_new_alias_or_another_non_direct_step(self):
        for key, value in [("trace", ["split", "earlier"]), ("trace", ["split", "Search.Carried.1"]),
                           ("trace", ["split", "Search.Carried.0", "split"]), ("probes", 1),
                           ("status", "exhausted"), ("index", False)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                row = deepcopy(self.row)
                row["nodes"][0]["stored"]["matches"][0][key] = value
                self.validate(row)

    def test_direct_closer_does_not_consume_depth(self):
        child = deepcopy(self.point)
        child.update(path=["split", "@0"], before=12, visits=[[3, 2, 46]])
        child["stored"]["matches"][0]["trace"] = child["path"] + ["Search.Carried.0", "@0"]
        self.row["nodes"].append(child)
        self.validate(self.row)
        for missing in [[], [[3, 2, 47]]]:
            with self.subTest(visits=missing), self.assertRaises(ValueError):
                self.validate(dict(self.row, nodes=[dict(self.point, visits=missing), child]))
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, nodes=[child]))

    def test_last_goal_cannot_charge_a_continuation_after_closing(self):
        self.point["queue"] = 1
        with self.assertRaises(ValueError):
            self.validate(self.row)
        scan = self.point["stored"]
        scan["probes"] = 256
        scan["matches"] = [{"index": 0, "probes": 256, "pending": 0, "status": "budget"}]
        with self.assertRaises(ValueError):
            self.validate(self.row)
        scan["probes"] = 1
        scan["matches"][0].update(probes=1, status="exhausted")
        self.validate(self.row)

    def test_no_live_branch_stays_in_the_sample(self):
        self.validate(dict(self.row, nodes=[], direct=[], steps=[]))
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, nodes=[]))
