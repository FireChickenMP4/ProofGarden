from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import census
import forge
import lab


class CensusTest(unittest.TestCase):
    def test_goal_local_deduplication(self):
        # 同文同题合并，两个不同目标保留两个声明。
        t = forge.parse("rsxx")
        batch = [(f"fresh_stats_4_{i}", f"theorem fresh_stats_4_{i} : Test", t,
                  {2:"hit_ok",3:"miss_ok"}) for i in range(2)]
        src, expected, owners = census.generate(batch, [{}, {"rsxx":t}, {"rsxx":t}])
        self.assertEqual(len(expected), 4)
        self.assertEqual(src.count("#count_proof "), 4)
        self.assertEqual(owners[1], owners[2])
        self.assertNotEqual(owners[0], owners[1])
        self.assertEqual([q[0] for q in owners[1]], [1, 3])

    def test_inconsistent_audit(self):
        expected = [("sample", 3, ["rsxx"], 24)]
        valid = {"name":"sample","footprint":{"calls":3,"packed":1,"nodes":40},
                 "audit":{"axioms":[],"dependencies":["Garden.packed_rsxx"]}}
        self.assertEqual(census.verify(expected, [valid])[0]["bytes"], 24)
        for group, key, value in [("audit","dependencies",["Garden.packed_srxrx"]),
                                  ("audit","axioms",["sorryAx"]), ("footprint","calls",4),
                                  ("footprint","packed",0)]:
            row = deepcopy(valid)
            row[group][key] = value
            with self.assertRaises(ValueError):
                census.verify(expected,[row])
        with self.assertRaises(ValueError):
            census.verify(expected, [])

    def test_stale_batch(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "batch"
            old = {"n": 4}
            digest = lab.digest("abc:0:" + lab.dump(old))
            lab.atomic(path,lab.dump({"hash":digest,"record":old}))
            self.assertEqual(census.cached(path,"abc:0:"), old)
            self.assertIsNone(census.cached(path,"abc:1:"))
            self.assertIsNone(census.cached(path,"xyz:0:"))
            lab.atomic(path,lab.dump({"hash":digest,"record":{"n":5}}))
            self.assertIsNone(census.cached(path,"abc:0:"))
            lab.atomic(path, "{")
            self.assertIsNone(census.cached(path,"abc:0:"))


if __name__ == "__main__":
    unittest.main()
