from pathlib import Path
import json
import sys
import unittest
from fractions import Fraction
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import distribution_d4 as d4
import controls
import forge


class DistributionD4Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = d4.compute_costs(8)

    def test_all_seven_match_exact_worst_through_size_8(self):
        d4.verify_worst(self.table, 8)
        self.assertEqual(len(d4.LIBRARIES_D4), 7)
        self.assertEqual(len({frozenset(rs) for _, rs in d4.LIBRARIES_D4}), 7)

    def test_no_mutation_of_shared_search_limit(self):
        match = controls.holes
        before = controls.END
        def observed(tree, rule):
            self.assertEqual(controls.END, before)
            return match(tree, rule)
        with patch.object(controls, "holes", observed):
            d4.compute_costs(1)

    def test_exact_totals_and_symmetry(self):
        expected = {
            "compact 0 2": 436976, "compact 1 1": 431123, "hybridL": 436060,
            "hybridR": 436060, "symTwo": 440462, "doubleLoopSmall": 429831,
            "doubleLoopBig": 436870,
        }
        values = d4.weighted_means(self.table, 8, (0, 1, 1e100))
        for lib, total in expected.items():
            self.assertEqual(sum(self.table[lib][w] for w in forge.shapes(8)), total)
            self.assertEqual(values[lib][1], total / 41586)
            self.assertEqual(values[lib][0], 16180 / 1430)
            self.assertTrue(1 <= values[lib][1e100] <= 12)
        self.assertEqual(values["hybridL"], values["hybridR"])
        self.assertEqual(d4.pairwise_wl(self.table, "doubleLoopSmall", "compact 1 1"),
                         (8356, 25382, 7848))

    def test_invalid_weights(self):
        for alpha in (-0.5, float("inf"), float("nan")):
            with self.subTest(alpha=alpha), self.assertRaises(ValueError):
                d4.weighted_means(self.table, 2, (alpha,))

    def test_rational_weights_preserve_precision(self):
        half = Fraction(1, 2)
        values = d4.weighted_means(self.table, 1, (half, 10**400))
        for row in values.values():
            self.assertEqual(row[half], Fraction(8, 3))
            self.assertEqual(row[10**400], 2.0)

    def test_size_eight_switches(self):
        _, totals = d4.by_loops(self.table, 8)
        a, b, f = (totals[name] for name in ("compact 0 2", "compact 1 1", "doubleLoopSmall"))
        for name in ("hybridL", "hybridR", "symTwo", "doubleLoopBig"):
            better = f if name == "doubleLoopBig" else b
            diff = [x - y for x, y in zip(totals[name], better, strict=True)]
            self.assertTrue(min(diff) >= 0 and max(diff) > 0)
        # 去掉公因子 alpha 后，先负后正的一次变号保证正根唯一。
        for left, right, cut, lower, upper in (
            (a, b, 1, "0.00763802", "0.00763803"),
            (b, f, 3, "0.81400631", "0.81400632"),
        ):
            coeffs = [x - y for x, y in zip(left, right, strict=True)]
            self.assertEqual(coeffs[0], 0)
            self.assertLess(max(coeffs[1:cut + 1]), 0)
            self.assertGreaterEqual(min(coeffs[cut + 1:]), 0)
            def value(point):
                return sum(c * Fraction(point) ** i for i, c in enumerate(coeffs))
            self.assertLess(value(lower), 0)
            self.assertGreater(value(upper), 0)

    def test_offline_reader_matches_exact_counts(self):
        html = (Path(__file__).resolve().parents[1] / "archive/exhibits/docs/choice.html").read_text(encoding="utf-8")
        data = html.split('<script id="census" type="application/json">')[1].split("</script>")[0]
        saved = json.loads(data)
        self.assertEqual(saved, json.loads(json.dumps(d4.census(self.table, 8))))
        self.assertEqual(list(saved["totals"]), [name for name, _ in d4.LIBRARIES_D4])

    def test_compact_1_1_beats_compact_0_2_on_uniform_4_to_8(self):
        means = d4.uniform_means(self.table, 8)
        for n in range(4, 9):
            self.assertLess(means["compact 1 1"][n], means["compact 0 2"][n])

    def test_loop_bias_crossover_between_compact_1_1_and_double_loop_small(self):
        wmeans = d4.weighted_means(self.table, size=8, alphas=(0.3, 1.0, 2.0))
        # 低循环密度下 compact 1 1 更优；均匀分布与高循环密度下 doubleLoopSmall 更优。
        self.assertLess(wmeans["compact 1 1"][0.3], wmeans["doubleLoopSmall"][0.3])
        self.assertLess(wmeans["doubleLoopSmall"][1.0], wmeans["compact 1 1"][1.0])
        self.assertLess(wmeans["doubleLoopSmall"][1.0], wmeans["compact 0 2"][1.0])
        self.assertLess(wmeans["doubleLoopSmall"][2.0], wmeans["compact 1 1"][2.0])

    def test_pairwise_both_directions_present(self):
        wa, t, wb = d4.pairwise_wl(self.table, "doubleLoopSmall", "compact 1 1", size=8)
        self.assertGreater(wa, 0)
        self.assertGreater(wb, 0)
        self.assertEqual(wa + t + wb, 41586)

    def test_two_sided_reverses_witnesses_from_open_problems(self):
        # 复核 open-problems.md 第 1 条的两个具体翻转样例。
        self.assertLess(self.table["compact 0 2"]["rsxsxx"], self.table["compact 1 1"]["rsxsxx"])
        self.assertLess(self.table["compact 1 1"]["srxx"], self.table["compact 0 2"]["srxx"])


if __name__ == "__main__":
    unittest.main()
