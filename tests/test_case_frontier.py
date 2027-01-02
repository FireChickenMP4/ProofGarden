"""自主拆题的扩展题单只由直接导入和旧题面决定。"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import case_frontier
import carry


class FrontierTests(unittest.TestCase):
    def test_one_general_layer_then_one_data_layer(self):
        seen = {"Init", "Mathlib.Data.Old"}
        edges = [
            ["Mathlib/Data/Third.lean", ["Mathlib.Data.Next"]],
            ["Mathlib/Order/Second.lean", ["Mathlib.Order.First"]],
            ["Mathlib/Data/Next.lean", ["Mathlib.Order.First"]],
            ["Mathlib/Data/Old.lean", ["Init"]],
            ["Mathlib/Data/Blocked.lean", ["Mathlib.Tactic.Excluded"]],
            ["Mathlib/Order/First.lean", ["Init", "Mathlib.Data.Old"]],
            ["Mathlib/Logic/Test.lean", ["Init"]],
        ]
        edges.extend([f"Mathlib/{prefix}/Excluded.lean", ["Init"]] for prefix in case_frontier.SKIP)
        self.assertEqual(case_frontier.layers(seen, edges),
                         (["Mathlib.Logic.Test", "Mathlib.Order.First"], ["Mathlib.Data.Next"]))
        self.assertEqual(seen, {"Init", "Mathlib.Data.Old"})

    def test_pinned_counts_and_boundaries(self):
        data = carry.read("frontier.json")
        first, extra = data["first"], data["extra"]
        self.assertEqual((len(first), len(extra)), (33, 5))
        roots = set(first + extra)
        self.assertEqual(len(roots), 38)
        self.assertEqual(roots, set(data["imports"]))
        self.assertEqual(roots, set(data["parts"]["layer"]["groups"]))
        for module, parents in data["imports"].items():
            self.assertEqual(bool(roots.intersection(parents)), module in extra)
            self.assertFalse(set(extra).intersection(parents))
        self.assertEqual(data["parts"]["layer"]["count"], 1254)
        self.assertEqual(len({name for name, _ in data["overlap"]}), 57)
        self.assertEqual(data["retained"], 1197)


if __name__ == "__main__":
    unittest.main()
