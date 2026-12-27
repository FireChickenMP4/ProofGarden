"""题单分割与搜索记录的低成本一致性检查。"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pilot
import search


class Split(unittest.TestCase):
    @staticmethod
    def fixture():
        roots = pilot.HELD
        return {"bank": 2644, "excluded": ["old"],
                "signatures": [[f"test{i}", [], "True", 0] for i in range(3004)],
                "eligible": [[roots[i % len(roots)], f"test{i}"] for i in range(3004)]}

    def test_permutation(self):
        data = self.fixture()
        a, snap = search.partition(data, pilot.HELD)
        data["eligible"].reverse()
        self.assertEqual((a, snap), search.partition(data, pilot.HELD))
        self.assertEqual(len(a["pilot"]), 256)
        self.assertEqual(len({n for group in a.values() for _, n in group}), 3004)

    def test_duplicate_or_tainted_target(self):
        data = self.fixture()
        data["excluded"] = [data["eligible"][0][1]]
        with self.assertRaises(ValueError):
            search.partition(data, pilot.HELD)
        data = self.fixture()
        data["eligible"].pop()
        with self.assertRaises(ValueError):
            search.partition(data, pilot.HELD)

    def test_changed_proposition_or_level(self):
        data = self.fixture()
        _, original = search.partition(data, pilot.HELD)
        data["signatures"][0][2] = "False"
        _, altered = search.partition(data, pilot.HELD)
        self.assertNotEqual(original, altered)
        data["signatures"][0][1] = ["u"]
        self.assertNotEqual(altered, search.partition(data, pilot.HELD)[1])
        data["signatures"].pop()
        with self.assertRaises(ValueError):
            search.partition(data, pilot.HELD)


def outcome(probes, solved=False):
    result = {"wave": 3, "status": "budget" if probes == 1024 else "exhausted",
              "stats": {"probes": probes, "helperProbes": 0, "helperMatches": 0}}
    if solved:
        result.update(status="solved", trace=["@0"], helpers=[], proofHash=1, expandedHash=1)
    return result


class SearchResults(unittest.TestCase):
    def setUp(self):
        self.rows = [dict(name=n, root="group", retrieved=[],
                          **{a: outcome(1024) for a in search.ARMS}) for n in ["x", "y"]]
        self.expected = [("group", "x"), ("group", "y")]
        x, y = self.rows
        x["base"] = outcome(257, True)
        hit = x["support"] = outcome(256, True)
        hit.update(trace=["Search.Learned.support.0"], helpers=[0], expandedHash=3)
        hit["stats"].update(helperProbes=5, helperMatches=2)
        y["base"] = outcome(64, True)
        y["support"] = outcome(23)

    def test_matched_prefixes(self):
        search.validate(self.rows, self.expected)
        summary = search.summary(self.rows)
        self.assertEqual(summary["64"]["support"]["gained"], [])
        self.assertEqual(summary["256"]["support"]["gained"], ["x"])
        self.assertEqual(summary["256"]["support"]["lost"], ["y"])
        self.assertEqual(summary["256"]["support"]["probes"], 279)
        self.assertEqual(summary["1024"]["support"]["shared"], 1)
        self.assertEqual(summary["1024"]["support"]["using"], 1)

    def test_fail_closed(self):
        for key, bad in [("helpers", []), ("trace", ["Search.Learned.frequency.0"]),
                         ("wave", 4), ("status", "exhausted")]:
            hit = self.rows[0]["support"]
            old, hit[key] = hit[key], bad
            with self.assertRaises(ValueError):
                search.validate(self.rows, self.expected)
            hit[key] = old
        with self.assertRaises(ValueError):
            search.validate(self.rows[::-1], self.expected)
        self.rows[0]["base"]["stats"]["helperProbes"] = 1
        with self.assertRaises(ValueError):
            search.validate(self.rows, self.expected)

    def test_independent_cap(self):
        row = self.rows[0]
        for arm in search.ARMS:
            row[arm] = outcome(64, True)
        search.validate([row], self.expected[:1], 64)
        with self.assertRaises(ValueError):
            search.validate([row], self.expected[:1], 63)
        row["frequency"] = outcome(64)
        with self.assertRaises(ValueError):
            search.validate([row], self.expected[:1], 64)
        row["frequency"]["status"] = "budget"
        search.validate([row], self.expected[:1], 64)
