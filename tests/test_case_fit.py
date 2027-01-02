"""一条旧证明的应用可能合一成功，仍有未填的数据或证明目标。"""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import case_fit


class FitTests(unittest.TestCase):
    def setUp(self):
        self.pair = {"parent": "old", "passesHead": True, "probes": 1, "wave": 1,
                     "pending": 0, "status": "solved", "trace": ["Search.Carried.0"],
                     "proofHash": 2, "expandedHash": 3}
        self.bare = {k: v for k, v in self.pair.items() if k not in ("trace", "proofHash", "expandedHash")}

    def test_one_application(self):
        def check(p):
            case_fit.check_pair(p, "old", "Search.Carried.0")
        check(self.pair)
        check(dict(self.bare, pending=None, status="rejected"))
        for k in (0, 1, 3):
            check(dict(self.bare, pending=k, status="budget"))
        for fields in (dict(pending=None), dict(pending=1), dict(pending=False), dict(wave=2),
                       dict(probes=2), dict(parent="other"), dict(trace=["other"]),
                       dict(status="budget"), dict(passesHead=1)):
            with self.subTest(change=fields), self.assertRaises(ValueError):
                check(dict(self.pair, **fields))

    def test_count_pairs_and_sites_separately(self):
        pools = {5: [{"name": "old"}, {"name": "second"}]}
        kids = [{"ctor": "List.nil", "typeHash": 5}, {"ctor": "List.cons", "typeHash": 8}]
        failed = {"status": "budget", "retrieved": ["second"]}
        row = {"name": "t", "round": 5, "children": kids,
               "local": {"parts": [failed, failed]}, "reuse": {"parts": [failed, failed]}}
        miss = dict(self.bare, status="budget")
        fit = {"name": "t", "children": [
            dict(kids[0], pairs=[self.pair, dict(self.pair, parent="second", trace=["Search.Carried.1"])]),
            dict(kids[1], pairs=[miss, dict(miss, parent="second", pending=None, status="rejected")])]}
        result = case_fit.summarize([row], pools, [fit])
        self.assertEqual(result["counts"], {
            "children": 2, "pairs": 4, "head_passes": 4, "matches": 3, "matched_children": 2,
            "direct_pairs": 2, "direct_children": 1, "local_misses": 2, "matched_on_miss": 2,
            "direct_on_miss": 1, "unresolved_sibling": 1, "outside_pairs": 0})
        self.assertEqual([p["top_eight"] for p in result["proofs"]], [False, True])
        for key, bad in (("pairs", [self.pair]), ("typeHash", 7), ("ctor", "List.cons")):
            changed = deepcopy(fit)
            changed["children"][0][key] = bad
            with self.subTest(change=key), self.assertRaises(ValueError):
                case_fit.summarize([row], pools, [changed])

    def test_inferred_dependency_outside_scope(self):
        # List.getLast_tail 的空分支中，合一给参数赋值时引入了额外的等式证明。
        parent = "Opposite.unop_op"
        extra = ["List.getLast.proof_3"]
        pair = dict(self.bare, parent=parent, status="outside", outside=extra)
        child = {"ctor": "List.nil", "typeHash": 17}
        local = {"status": "solved", "retrieved": [], "used": []}
        row = {"name": "List.getLast_tail", "round": 2, "children": [child],
               "local": {"parts": [local]}, "reuse": {"parts": [local]}}
        fit = {"name": row["name"], "children": [dict(child, pairs=[pair])]}
        result = case_fit.summarize([row], {2: [{"name": parent}]}, [fit])
        self.assertEqual(result["counts"]["matches"], 1)
        self.assertEqual(result["counts"]["outside_pairs"], 1)
        self.assertEqual(result["counts"]["direct_pairs"], 0)
        self.assertEqual(result["proofs"], [])
        self.assertEqual(result["outside"], [{"name": row["name"], "ctor": "List.nil",
                                             "parent": parent, "outside": extra}])
        for fields in (dict(outside=[]), dict(outside=[""]), dict(outside=extra * 2), dict(pending=1),
                       dict(proofHash=0), dict(status="budget"), dict(status="rejected", pending=None)):
            with self.subTest(change=fields), self.assertRaises(ValueError):
                case_fit.check_pair(dict(pair, **fields), parent, "Search.Carried.0")
        with self.assertRaises(ValueError):
            case_fit.check_pair(dict(self.pair, outside=extra), "old", "Search.Carried.0")


if __name__ == "__main__":
    unittest.main()
