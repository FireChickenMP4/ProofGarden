"""分类实验要求所有分支共享整题预算，排序只读取题面。"""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import branch
import cases


class CaseTests(unittest.TestCase):
    def setUp(self):
        self.aliases = {"old": "Search.Carried.0"}
        sig = {"bank": {"foo": ["Head"], "bar": ["Goal"]}, "targets": {"old": ["Alt"]}}
        self.index = cases.index_for(sig, self.aliases)
        self.fixed = branch.fixed_menu()
        common = {"direct": cases.LEAVES, "functions": [], "typeHash": 8}
        before = {"status": "budget", "probes": 64, "wave": 2}
        root = {"status": "budget", "probes": 256, "wave": 3, "retrieved": ["foo"]}
        ok = {"probes": 1, "status": "solved", "wave": 0, "trace": ["Eq.refl"], "proofHash": 2,
              "expandedHash": 2, "used": [], "budget": 96}
        fail = {"probes": 95, "wave": 1, "status": "budget", "budget": 95}
        last = dict(ok, budget=95, retrieved=["old"], wave=1, trace=["Search.Carried.0"],
                    expandedHash=4, used=["old"])
        self.row = {
            "base": root, "growing": root, "keys": ["Head"], "prefix": before,
            "pivots": [{"slot": 0, "family": "Bool"}, {"slot": 2, "family": "Option"}],
            "children": [dict(common, ctor="Bool.false", keys=["Goal"]), dict(common, ctor="Bool.true", keys=["Alt"])],
            "parent": {"status": "incomplete", "probes": 161,
                       "parts": [dict(ok, retrieved=["foo"]), dict(fail, retrieved=["foo"])]},
            "local": {"status": "incomplete", "probes": 161,
                      "parts": [dict(ok, retrieved=["bar"]), dict(fail, retrieved=[])]},
            "reuse": {"status": "solved", "probes": 67, "depth": 2, "used": ["old"],
                      "proofHash": 3, "expandedHash": 4, "parts": [dict(ok, retrieved=["bar"]), last]},
        }

    def check(self, row):
        cases.check_row(row, self.index, self.aliases, self.fixed)

    def reject(self, path, value):
        row = deepcopy(self.row)
        obj = row
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = value
        with self.subTest(path=path), self.assertRaises(ValueError):
            self.check(row)

    def test_split_choice_and_child_queries(self):
        self.check(self.row)
        self.reject(["pivots"], self.row["pivots"][::-1])
        self.reject(["pivots", 0, "slot"], False)
        self.reject(["pivots", 0, "family"], "Option")
        self.reject(["children"], self.row["children"][::-1])
        self.reject(["parent", "parts", 0, "retrieved"], ["bar"])
        self.reject(["reuse", "parts", 1, "retrieved"], ["foo"])
        self.reject(["local", "parts", 1, "retrieved"], ["old"])
        self.reject(["reuse", "parts", 1, "trace"], ["old"])
        self.reject(["reuse", "used"], [])

    def test_charge_the_prefix_split_and_both_children(self):
        self.reject(["prefix", "probes"], 63)
        self.reject(["reuse", "parts", 0, "budget"], 95)
        self.reject(["reuse", "parts", 1, "budget"], 96)
        self.reject(["parent", "parts"], self.row["parent"]["parts"][:1])
        self.reject(["local", "probes"], 160)
        self.reject(["local", "status"], "solved")
        self.reject(["parent", "parts", 1, "probes"], 96)
        self.reject(["reuse", "depth"], 1)
        self.reject(["reuse", "parts", 1, "wave"], 0)
        self.reject(["reuse", "parts", 0, "trace"], ["@0"])

    def test_combined_depth(self):
        row = deepcopy(self.row)
        arm = row["reuse"]
        arm["parts"][1].update(trace=["Eq.symm", "Search.Carried.0"], wave=2, probes=2)
        arm.update(depth=3, probes=68)
        self.check(row)
        for a in ("local", "reuse"):
            row[a]["parts"][0].update(trace=["bar"], wave=1)
        arm["depth"] = 4
        with self.assertRaises(ValueError):
            self.check(row)
        arm["status"] = "depth"
        self.check(row)

    def test_no_split_and_early_success(self):
        row = {k: self.row[k] for k in ("base", "growing", "keys")}
        self.check(dict(row, pivots=[]))
        self.reject(["pivots"], [])
        early = {"status": "solved", "probes": 64, "wave": 1, "trace": ["foo"],
                 "proofHash": 1, "expandedHash": 1, "used": []}
        row.update(pivots=self.row["pivots"], prefix=early, base=dict(early, retrieved=["foo"]))
        with self.assertRaises(ValueError):
            self.check(row)
        row["growing"] = dict(row["base"])
        self.check(row)
        with self.assertRaises(ValueError):
            self.check(dict(row, children=self.row["children"]))
        with self.assertRaises(ValueError):
            self.check(dict(row, prefix=dict(early, probes=63)))

    def test_rank_only_admitted_and_deterministic(self):
        self.assertEqual(cases.rank(self.index, ["Alt", "Goal", "Head"], self.aliases),
                         (["bar", "foo"], ["bar", "foo", "old"]))
        with self.assertRaises(ValueError):
            cases.rank(self.index, ["Goal", "Goal"], self.aliases)

    def test_select_last(self):
        self.reject(["children", 0, "ctor"], "Option.none")
        row = deepcopy(self.row)
        for c, name in zip(row["children"], ("Option.none", "Option.some"), strict=True):
            c["ctor"] = name
        cases.check_row(row, self.index, self.aliases, self.fixed, last=True)
        with self.assertRaises(ValueError):
            cases.check_row(self.row, self.index, self.aliases, self.fixed, last=True)



if __name__ == "__main__":
    unittest.main()
