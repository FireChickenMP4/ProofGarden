from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import forge
import controls


class PatternTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # 在空构建目录也能独立重放，显式准备批次所导入的两个模块。
        forge.transfer.build()
        controls.compile_helper(forge.DIR/"evidence/Packed.lean", "Packed")

    def setUp(self):
        self.rules = {s: forge.parse(s) for s in ("rsxx", "srxrx")}

    def test_shapes_are_distinct(self):
        for size, expected in enumerate([1, 2, 6, 22, 90, 394, 1806, 8558]):
            seq = forge.shapes(size)
            self.assertEqual(len(seq), expected)
            self.assertEqual(len(set(seq)), expected)
            for code in seq:
                self.assertEqual(code.count("r")+code.count("s"), size)
                self.assertEqual(code.count("x"), code.count("s")+1)

    def test_best_cover_may_skip_available_outer_rule(self):
        # 在根上套“循环内两步”要五次调用，先处理内层的两个循环则只要四次。
        term = forge.parse("rsrxrx")
        leaves = {3:"proofF",5:"proofG"}
        self.assertEqual(forge.plan(term, leaves, {})[0], 6)
        used, expr = forge.plan(term, leaves, self.rules)
        self.assertEqual(used, 4)
        self.assertEqual(expr, "(repeat_ok n0 (packed_srxrx n2 n4 proofF proofG))")

    def test_occurrence_count_and_composition(self):
        term = forge.parse("srsxxrsxx")
        leaves = {i:"proof"+str(i) for op,i,_ in forge.subtree(term) if op == "x"}
        for library in ({}, self.rules):
            count, text = forge.plan(term, leaves, library)
            self.assertEqual(count, text.count("proof")+text.count("packed_")+
                             text.count("(chain ")+text.count("(repeat_ok "))

    def test_learning_from_checked_terms(self):
        trees, keys = forge.learn()
        self.assertEqual(len(trees), 12)
        self.assertEqual(set(keys), set(self.rules))
        self.assertTrue(all(len(s)-s.count("x") <= 3 for s in trees.values()))

    def test_damaged_and_displaced_checkpoint(self):
        gen = forge.targets()
        batch = [next(gen),next(gen)]
        other = [next(gen),next(gen)]
        with tempfile.TemporaryDirectory(dir=forge.ROOT/".lake") as tmp:
            path = Path(tmp)/"part.json"
            path.write_text("{",encoding="utf-8")
            self.assertIsNone(forge.read_checkpoint(path,batch,self.rules))
            record = forge.run_batch(batch,self.rules,False)
            forge.write_checkpoint(path,record)
            self.assertIsNotNone(forge.read_checkpoint(path,batch,self.rules))
            self.assertIsNone(forge.read_checkpoint(path,other,self.rules))
            path.write_text(path.read_text(encoding="utf-8").replace('"n":2','"n":9'),encoding="utf-8")
            self.assertIsNone(forge.read_checkpoint(path,batch,self.rules))


if __name__ == "__main__":
    unittest.main()
