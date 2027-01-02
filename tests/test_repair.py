"""已知位置补全实验的名单、路径与计量边界。"""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import repair


class RepairTests(unittest.TestCase):
    def setUp(self):
        self.pools = {2: [{"name": "old"}]}
        self.signatures = {"bank": {"b": ["B"], "a": ["A"], "unused": []},
                           "targets": {"old": ["A", "B"], "future": ["A", "B"]}}
        old = {"round": 2, "base": {"retrieved": ["b"]}}
        self.pairs = {("test", "old"): (old, 7, True)}
        base = {"args": 1, "goalHash": 2, "keys": ["A", "B"], "status": "exhausted",
                "probes": 0, "wave": 3}
        parent = dict(base, retrieved=["b"])
        local = dict(base, retrieved=["a", "b"])
        grown = dict(base, retrieved=["old", "a", "b"], status="solved", probes=1,
                     wave=1, used=["old"], trace=["Search.Carried.0"])
        self.row = {"name": "test", "source": "old", "originalHash": 7,
                    "parent": {"sites": [parent], "complete": False, "proofHash": 7, "expandedHash": 7},
                    "local": {"sites": [local], "complete": False, "proofHash": 7, "expandedHash": 7},
                    "growing": {"sites": [grown], "complete": True, "proofHash": 8, "expandedHash": 9}}

    def validate(self, *rows):
        repair.validate(list(rows), self.pairs, self.pools, self.signatures)

    def test_frozen_order_and_retrieval(self):
        self.validate(self.row)
        for rows in [[], [self.row, self.row], [dict(self.row, source="other")],
                     [dict(self.row, originalHash=8)]]:
            with self.assertRaises(ValueError):
                self.validate(*rows)
        for arm, field, value in [("growing", "retrieved", ["future", "a", "b"]),
                                  ("local", "retrieved", ["b", "a"]), ("parent", "retrieved", ["a"]),
                                  ("local", "args", True), ("growing", "goalHash", 3),
                                  ("parent", "keys", ["B", "A"])]:
            row = deepcopy(self.row)
            row[arm]["sites"][0][field] = value
            with self.subTest(arm=arm, field=field), self.assertRaises(ValueError):
                self.validate(row)

    def test_alias_usage_and_attempt_limits(self):
        for field, value in [("trace", ["old"]), ("trace", ["Search.Carried.1"]),
                             ("used", []), ("used", ["old", "old"]), ("wave", True), ("wave", 0),
                             ("probes", 0), ("probes", 257), ("status", "exhausted")]:
            row = deepcopy(self.row)
            row["growing"]["sites"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.validate(row)
        row = deepcopy(self.row)
        row["parent"]["sites"][0].update(status="budget", wave=2, probes=256)
        self.validate(row)
        row["parent"]["sites"][0]["probes"] = 255
        with self.assertRaises(ValueError):
            self.validate(row)

    def test_partial_pair(self):
        row = deepcopy(self.row)
        for arm in repair.ARMS:
            sites = row[arm]["sites"]
            sites.append(dict(sites[0], goalHash=3))
            if arm == "growing":
                sites[1].update(status="budget", probes=256)
                del sites[1]["trace"], sites[1]["used"]
        with self.assertRaises(ValueError):
            self.validate(row)
        row["growing"]["complete"] = False
        self.validate(row)
        stats = repair.summarize([(row, 2), (self.row, 2)], self.pools)
        self.assertEqual(stats["sites"], 3)
        self.assertEqual(stats["growing"]["complete"], 1)
        self.assertEqual(stats["growing"]["solved"], 2)
        self.assertEqual(stats["growing"]["used_source"], 2)
        self.assertEqual(stats["local_to_growing"], {"gained": 1, "lost": 0})
        row["growing"]["sites"].pop()
        with self.assertRaises(ValueError):
            self.validate(row)


if __name__ == "__main__":
    unittest.main()
