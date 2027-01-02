from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import arena
import arena_compare
import arena_filter
import arena_report
import forge
import lab


class ReportTest(unittest.TestCase):
    def test_within_group_changes(self):
        def record(key, short, long):
            return {"id": key, "short":{"solved":short}, "long":{"solved":long}}
        a = [record("x",0,1),record("y",1,1),record("z",0,0)]
        b = [record("x",1,1),record("y",0,0),record("z",0,1)]
        m = arena_compare.changes(a, b)
        self.assertEqual(m["short"], {"gain":["x"],"loss":["y"]})
        self.assertEqual(m["long"], {"gain":["z"],"loss":["y"]})
        with self.assertRaises(ValueError):
            arena_compare.changes(a, list(reversed(b)))

    def test_normalization_keeps_backtracking(self):
        event = {"depth":0,"step":"apply Garden.chain","error":"failed"}
        a = {"events":[{"found":["Garden.chain","Garden.packed_rsxx"]},event]}
        b = {"events":[{"found":["Garden.chain"],"screen":[1,1]},event]}
        self.assertEqual(arena_filter.normalize(a),arena_filter.normalize(b))
        b["events"][-1] = {**event,"error":None}
        self.assertNotEqual(arena_filter.normalize(a),arena_filter.normalize(b))

    def test_ceiling_and_actual_count(self):
        def records(durations):
            return [{"id":str(i), "long":{"solved":int(n <= 96), "cost":min(96,n)}}
                    for i,n in enumerate(durations)]
        # 首组在第 3 格一次跨过最低覆盖门槛，仍须报告多出的成功和全部失败开销。
        data = {"a":records([3,3,3,80]), "b":records([2,104,121,10])}
        result = arena_report.coverage(data)
        self.assertEqual(result["target"], 2)
        self.assertEqual(result["common"], ["0","3"])
        self.assertEqual(result["groups"]["a"],
                         {"budget":3,"solved":3,"cost":12,"commonCost":83,"commonBudget":80})
        self.assertEqual(result["groups"]["b"]["cost"],32)

    def test_search_anchor(self):
        src = (lab.ROOT/"Reuse/Search.lean").read_text(encoding="utf-8")
        with self.assertRaises(ValueError):
            arena_filter.engine(src + src)
        with self.assertRaises(ValueError):
            arena_filter.engine(src.replace("let hits := retrieve", "let hits := skip"))
        self.assertIn("Garden.Match.check", arena_filter.engine(src))


class FilterTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        arena_filter.build(lab.ROOT/".runs"/"test-match")

    def test_type_patterns_agree_with_independent_tree_matching(self):
        cases = arena.cases()
        data = cases[:2] + cases[20::24]
        # 一格只做检索。用固定语法中的树匹配独立核对 Lean 按定理类型识别出的集合。
        source = arena.experiment("smallFirst",data,1).replace("import Reuse.Search","import Arena.Filtered")
        rows = lab.lean(source)
        arena.validate("smallFirst",data,1,rows)
        matched = set()
        for item, row in zip(data,rows,strict=True):
            tree = forge.parse(item["word"])
            expected = {"Garden.packed_"+key for key in arena.GROUPS["smallFirst"]
                        if forge.match(forge.parse(key),tree,[],[])}
            event = row["events"][0]
            received = {n for n in event["found"] if n.startswith("Garden.packed_")}
            self.assertEqual(received,expected)
            matched.update(expected)
            checks, visits = event["screen"]
            self.assertLessEqual(checks, visits)
            self.assertGreater(checks, 0)
        self.assertGreaterEqual(len(matched), 6)

    def test_early_prefix_conformance(self):
        data = arena.cases()[:2]
        rows = arena_filter.paired("early",data)
        lab.verify_proofs(arena.replay("early",data,rows),rows)
        for r in rows:
            self.assertIsNotNone(r["audit"])
            report = arena_filter.compact(r)
            self.assertLessEqual(report["short"]["visits"],report["long"]["visits"])


if __name__ == "__main__":
    unittest.main()
