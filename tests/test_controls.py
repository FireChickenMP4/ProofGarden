from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import controls
import forge


class ControlTest(unittest.TestCase):
    def test_input_changed_before_compile(self):
        with patch.object(controls,"fingerprint",side_effect=[{"x":"old"},{"x":"changed"}]), \
                patch.object(controls,"reference",return_value={"lean":"local"}), \
                patch.object(controls.lab,"execute",return_value="local"), \
                patch.object(controls,"comparison",return_value={
                    "learned":{"saved":1},"pairs":[{"saved":1}],"median":1,
                    "better":0,"tied":1,"worse":0}), \
                patch.object(controls,"make_rules",return_value={}), \
                patch.object(sys,"argv",["controls.py","--replay"]), \
                patch.object(controls.transfer,"build",side_effect=AssertionError("进入了新构建")):
            with self.assertRaisesRegex(ValueError, "变动"):
                controls.main()

    def test_prefix_holes(self):
        self.assertEqual(controls.holes("rsrxsxx", "rsxx"), ("rx","sxx"))
        self.assertEqual(controls.holes("srxrx", "srxrx"), ("x","x"))
        self.assertIsNone(controls.holes("rx", "rsxx"))

    def test_matched_menu_and_history(self):
        info = controls.reference()
        result = controls.comparison(info)
        libraries = result["pairs"]
        self.assertEqual(len(libraries), 132)
        self.assertEqual(len({tuple(v["patterns"]) for v in libraries}), 132)
        for pair in libraries:
            self.assertEqual([len(k)-k.count("x") for k in pair["patterns"]], [2,3])
            self.assertEqual(sum(pair["bySize"]), pair["saved"])
        same = [row for row in libraries if [k.count("r") for k in row["patterns"]]==[1,2]]
        self.assertEqual(len(same), 18)
        self.assertEqual(sum(row["saved"] > result["learned"]["saved"] for row in same),8)
        self.assertEqual(result["better"] + result["tied"] + result["worse"],132)

    def test_each_pair_against_small_tree_planner(self):
        # 全体候选库在两种最小的新树大小上，再分别对照原覆盖算法。
        keys = forge.shapes(2) + forge.shapes(3)
        table = controls.build_index(keys)
        for a in forge.shapes(2):
            for b in forge.shapes(3):
                rules = {p:forge.parse(p) for p in (a,b)}
                for word in ("rsxrsxx", "ssxxsrsxxx", "rsxsrxrx"):
                    tree = forge.parse(word)
                    actions = {i:"h" for op,i,_ in forge.subtree(tree) if op=="x"}
                    # 只保留本例需要的子表，控制单元测试耗时。
                    parts = {"".join(k for k,_,_ in forge.subtree(t)) for t in forge.subtree(tree)}
                    selected = {k:table[k] for k in sorted(parts-{"x"},key=len)}
                    expected = controls.costs(selected,rules)[word]
                    self.assertEqual(forge.plan(tree,actions,rules)[0],expected)


if __name__ == "__main__":
    unittest.main()
