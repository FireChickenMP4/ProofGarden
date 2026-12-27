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
