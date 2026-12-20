from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import distribution_d4 as d4


class DistributionD4Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.table = d4.compute_costs(8)

    def test_all_seven_match_exact_worst_through_size_8(self):
        d4.verify_worst(self.table, 8)
        self.assertEqual(len(d4.LIBRARIES_D4), 7)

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
