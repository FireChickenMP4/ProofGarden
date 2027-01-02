from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import controls
import forge
import lab


class OptimalTest(unittest.TestCase):
    def test_lean_minima(self):
        source = (lab.ROOT / "Play/Optimal.lean").read_text(encoding="utf-8")
        # 每轮把已生成的各个规模与反向表配对，左右子树规模之和固定。
        source += """
open Garden.Optimal Shape

def levels : Nat → List (List Shape)
  | 0 => [[x]]
  | n+1 =>
    let rows := levels n
    let unary := (rows.getLast?.getD []).map r
    let binary := (rows.zip rows.reverse).bind fun (left, right) =>
      left.bind fun a => right.map (s a)
    rows ++ [unary ++ binary]

#eval ((levels 7).drop 4).map (fun row => row.map best)
"""
        result = lab.execute(["lean", "--stdin"], source=source)
        self.assertNotIn("sorryAx", result)
        self.assertNotIn("warning:", result)
        groups = json.loads(result[result.index("[["):])
        self.assertEqual(sum(map(len,groups)), 10848)
        keys = list(controls.reference()["construction"])
        predictions = controls.costs(controls.build_index(keys), keys)
        for size, computed in enumerate(groups, 4):
            self.assertEqual(computed, [predictions[code] for code in forge.shapes(size)])


if __name__ == "__main__":
    unittest.main()
