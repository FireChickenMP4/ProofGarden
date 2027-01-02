"""把自动机与直接匹配对照，检查权重分界的隔离、并列和拒绝路径。"""
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import controls
import distribution_d4 as d4
import envelope
import forge
import horizon
import ninth_rule_d3 as d3
import ninth_thresholds as thresholds


class PolynomialChecks(unittest.TestCase):
    def test_interval_substitution(self):
        row = [6, -4, 5, -2, 0]
        left, right = envelope.split(row)
        for x in [0, 1, Fraction(2, 3), 100]:
            self.assertEqual(thresholds.evaluate(left, x),
                             envelope.homogenize(row, x, 2+x))
            self.assertEqual(thresholds.evaluate(right, x),
                             thresholds.evaluate(row, 1+2*x))

    def test_identical_functions_and_point_tie(self):
        # c 与 a、b 只在 1 相切；分界两侧的胜者集合相同。
        self.assertEqual(envelope.envelope({"a":[3, 3, 3], "b":[3, 3, 3], "c":[4, 1, 4]}),
                         {"zero":["a", "b"], "first":["a", "b"],
                          "crossings":[{"interval":["1", "1"], "tie":["a", "b", "c"],
                                        "after":["a", "b"]}]})
        for bad in [{}, {"a":[]}, {"a":[1], "b":[1, 1]}, {"a":[0.5]}]:
            with self.assertRaises(ValueError):
                envelope.envelope(bad)
        # 无法通过二分分离的偶重根必须报错。
        with self.assertRaisesRegex(ValueError, "重根"):
            envelope.envelope({"a":[0, 4, 0], "b":[1, 0, 4]})

    def test_seven_requires_all_three_switches(self):
        _, table = d4.by_loops(d4.compute_costs(7), 7)
        costs = dict(zip("ABCDEFG", table.values(), strict=True))
        result = envelope.envelope(costs)
        self.assertEqual(result["zero"], list("ABCDEFG"))
        self.assertEqual(result["first"], ["F"])
        cuts = result["crossings"]
        self.assertEqual([x["after"] for x in cuts], [["A"], ["B"], ["F"]])
        for cut, pair, near in zip(cuts, ["FA", "AB", "BF"], ["0.03432", "0.30600", "0.75756"],
                                   strict=True):
            lo, hi = map(Fraction, cut["interval"])
            self.assertLess(hi - lo, Fraction(1, 10**10))
            self.assertLess(abs(lo - Fraction(near)), Fraction(1, 10**5))
            self.assertEqual(cut["tie"], sorted(pair))
            for x, winner in zip([lo, hi], pair, strict=True):
                score = {k: thresholds.evaluate(v, x) for k, v in costs.items()}
                self.assertEqual([k for k in score if score[k] == min(score.values())], [winner])


class CostChecks(unittest.TestCase):
    def test_small_shape_counts_and_mixed_libraries(self):
        for n in range(7):
            words = forge.shapes(n)
            self.assertEqual(horizon.multiplicities(n),
                             [sum(t.count("r") == r for t in words) for r in range(n+1)])
        for rules in [(), ("srxx", "ssxrxx"), ("rsxrx", "rrrx", "sxrx"), ("sssxxxx", "rrx")]:
            table = controls.costs(controls.build_index(rules), rules)
            machine = horizon.compile_rules(rules)
            expect = [d4.by_loops({"only": table}, n)[1]["only"] for n in range(8)]
            self.assertEqual(horizon.totals(machine, 7), expect)
            self.assertEqual(horizon.totals(machine.minimize(), 7), expect)

    def test_ninth_including_large_loop_weight(self):
        costs = {k: horizon.totals(horizon.compile_rules(rules).minimize(), 10)
                 for k, rules in horizon.ninth_libraries()}
        self.assertEqual(len(costs), 21)
        for n in [6, 8, 9, 10]:
            weights = {k: costs[k][n] for k in d3.candidates()}
            result = envelope.envelope(weights)
            expected = [["srxx", "sxrx"], ["rrx"], ["rrrx"]]
            if n in (6, 9):
                expected.insert(0, ["rssxxx", "rsxsxx"])
            self.assertEqual([result["first"]] + [c["after"] for c in result["crossings"]], expected)
            if n == 8:
                for cut, bracket in zip(result["crossings"], thresholds.BRACKETS, strict=True):
                    a, b = map(Fraction, bracket)
                    lo, hi = map(Fraction, cut["interval"])
                    self.assertTrue(a < lo <= hi < b)

    def test_invalid_inputs_and_altered_costs(self):
        for rule in ["", "x", "q", "sx", "rxx"]:
            with self.assertRaises(ValueError):
                horizon.compile_rules([rule])
        data = {"limit":0, "counts":[[1]], "costs":{k:[[1]] for k, _ in horizon.libraries()}}
        horizon.verify_small(data, 0)
        for k in ("G", "rrx", "base"):
            data["costs"][k][0][0] = 2
            with self.assertRaises(ValueError):
                horizon.verify_small(data, 0)
            data["costs"][k][0][0] = 1


if __name__ == "__main__":
    unittest.main()
