"""引用统计按目标与来源去重，区分原题、解答和重建记录。"""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import citations
import lab
import search


class CitationTests(unittest.TestCase):
    def setUp(self):
        self.catalog = [["A", "old"], ["A", "excluded"], ["A", "typeOnly"],
                        ["B", "hidden"], ["C", "unsolved"], ["D", "sibling"],
                        ["D", "goal"], ["E", "future"]]
        self.data = {"catalog": self.catalog,
                     "imports": {"A": [], "B": [], "C": ["A"], "D": ["C"], "E": ["D"]}}
        self.groups = []
        for modules in (["A", "B"], ["C"], ["D"], ["E"]):
            part = sorted((p for p in self.catalog if p[0] in modules),
                          key=lambda p: (lab.digest(search.PREFIX + p[1]), p[1]))
            layer = {"count": len(part), "sha256": lab.digest(lab.dump(part))}
            self.groups.append({"modules": modules, "parts": {"layer": layer}})
        self.context = citations.inventory(self.data, self.groups)
        self.stored = {"old", "typeOnly", "hidden"}
        self.row = {"name": "goal", "value": ["excluded", "old", "sibling", "unsolved"],
                    "type": ["typeOnly", "unsolved"], "replaced": ["old"],
                    "originalHash": 10, "aliasHash": 12, "expandedHash": 13}

    def check(self, row):
        citations.check_row(row, "D", *self.context, self.stored)

    def test_graph_and_inventory(self):
        self.assertEqual(self.context[1]["D"], {"A", "C"})
        edges = [("A.lean", ["Init"]), ("D.lean", ["C", "Other"]), ("Other.lean", ["Init"])]
        self.assertEqual(citations.imports_in_graph(edges, {"D", "A", "C"}), {"A": [], "D": ["C"]})
        for deps in [["E"], ["D"], ["C", "C"], ["Unknown"]]:
            broken = deepcopy(self.data)
            broken["imports"]["D"] = deps
            with self.subTest(deps=deps), self.assertRaises(ValueError):
                citations.inventory(broken, self.groups)
        for extra in [[], [["B", "old"]], [["C", "new"]], [["F", "unknown"]]]:
            broken = dict(self.data, catalog=self.catalog[:-1] + extra)
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                citations.inventory(broken, self.groups)

    def test_invalid_sources_and_missing_substitutions(self):
        self.check(self.row)
        for field in ("value", "type"):
            for refs in [["hidden"], ["goal"], ["future"], ["unknown"], ["old", "old"], ["old", "excluded"]]:
                with self.subTest(field=field, refs=refs), self.assertRaises(ValueError):
                    self.check(dict(self.row, **{field: refs}))
        for key, value in [("replaced", []), ("replaced", ["old", "typeOnly"]),
                           ("replaced", ["excluded", "old"]), ("originalHash", False),
                           ("aliasHash", None), ("expandedHash", 1.2)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(dict(self.row, **{key: value}))

    def test_type_only_does_not_trigger_substitution(self):
        row = {"name": "goal", "value": ["unsolved"], "type": ["typeOnly"],
               "replaced": [], "originalHash": 10}
        self.check(row)
        with self.assertRaises(ValueError):
            self.check(dict(row, aliasHash=12, expandedHash=13))

    def test_intersections_and_denominators(self):
        old = {"name": "goal", "root": "D", "round": 3, "base": {"status": "budget"},
               "growing": {"retrieved": ["old", "hidden", "other"]}}

        def classify(target, matched):
            return citations.classify(target, self.row, {"excluded"}, matched, *self.context, {3: self.stored})

        first = classify(old, {"typeOnly"})
        self.assertTrue(first["missed"])
        self.assertEqual(first["pool"]["visible_retrieved"], {"old"})
        self.assertEqual(first["value"]["overlap"], {"excluded"})
        self.assertEqual(first["value"]["same_round"], {"sibling"})
        self.assertEqual(first["value"]["unreconstructed"], {"unsolved"})
        self.assertEqual(first["value"]["retrieved"], {"old"})
        self.assertEqual(first["value"]["matched"], set())
        self.assertEqual(first["both"]["representative"], {"unsolved"})
        self.assertEqual(first["type"]["matched"], {"typeOnly"})
        second = classify(dict(old, name="another", base={"status": "solved"}), set())
        self.assertFalse(second["missed"])
        counts = citations.summarize([first, second])
        self.assertEqual(counts["value"]["earlier"], {"targets": 2, "sources": 3, "pairs": 6})
        self.assertEqual(counts["value"]["stored"], {"targets": 2, "sources": 1, "pairs": 2})
        self.assertEqual(counts["type"]["matched"], {"targets": 1, "sources": 1, "pairs": 1})
        with self.assertRaises(ValueError):
            classify(old, {"unsolved"})


if __name__ == "__main__":
    unittest.main()
