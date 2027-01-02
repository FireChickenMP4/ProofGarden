import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import controls
import forge
import ninth_rule_d3 as d3


class NinthRuleD3Checks(unittest.TestCase):
    def test_weight_keys_and_extremes(self):
        ranks = d3.analyze(4, (1.0, 1.0000001, 0.1))["biased_rankings_at_max_size"]
        self.assertEqual(set(ranks), {"1", "1.0000001", "0.1"})
        scores = {r["rule"]: r["mean_saved"] for r in ranks["0.1"]}
        self.assertEqual(scores["srxx"], scores["sxrx"])
        self.assertEqual(d3.analyze(4, (1e100,))["biased_rankings_at_max_size"]["1e+100"][0]["mean_saved"], 2)
        self.assertIn(str(10**400), d3.analyze(3, (10**400,))["biased_rankings_at_max_size"])
        for alpha in (float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                d3.analyze(4, (alpha,))

    def test_local_limit_during_matching(self):
        before, holes = controls.END, controls.holes
        def checked(*args):
            self.assertEqual(controls.END, before)
            return holes(*args)
        with patch.object(controls, "holes", checked):
            d3.analyze(4)

    def test_base_and_candidates_partition_capacity_three_pool(self):
        base = d3.base_eight()
        cands = d3.candidates()
        pool = set(forge.shapes(2) + forge.shapes(3))
        self.assertEqual(len(base), 8)
        self.assertEqual(len(cands), 20)
        self.assertIn("rsxx", base)
        self.assertTrue(set(base).isdisjoint(cands))
        self.assertEqual(set(base) | set(cands), pool)
        self.assertIn("rrx", cands)
        self.assertIn("srxx", cands)
        self.assertIn("sxrx", cands)

    def test_analyze_restores_controls_end_and_captures_reversals(self):
        before = controls.END
        result = d3.analyze(max_size=8, alphas=(0.0, 0.1, 0.5, 1.0, 2.0, 10.0, 20.0))
        self.assertEqual(controls.END, before)
        self.assertEqual(result["total_shapes"], 52465)
        self.assertEqual(result["base_total_cost"], 563610)

        rows = {r["rule"]: r for r in result["rows"]}
        # 等形状权重与等规模权重下 rrx 均为第一，srxx/sxrx 镜像并列第二。
        self.assertEqual(result["rows"][0]["rule"], "rrx")
        self.assertEqual([r["rule"] for r in result["rows"][1:3]], ["srxx", "sxrx"])
        by_eq_size = sorted(result["rows"], key=lambda r: (-r["equal_size_saved"], r["rule"]))
        self.assertEqual(by_eq_size[0]["rule"], "rrx")
        self.assertEqual([r["rule"] for r in by_eq_size[1:3]], ["srxx", "sxrx"])
        self.assertEqual(rows["rrx"]["total_saved"], 16617)
        self.assertEqual(rows["srxx"]["total_saved"], 12243)
        self.assertEqual(rows["sxrx"]["total_saved"], 12243)
        self.assertEqual(rows["rrx"]["saved_by_n"][2], 1)
        self.assertEqual(rows["rrx"]["saved_by_n"][3], 3)

        # 低循环权重下 srxx/sxrx 反超 rrx；极高循环权重下 rrrx 反超 rrx。
        biased = result["biased_rankings_at_max_size"]
        self.assertEqual(biased["0"][0]["mean_saved"], 0.0)
        self.assertEqual([r["rule"] for r in biased["0.5"][:2]], ["srxx", "sxrx"])
        self.assertEqual(biased["0.5"][0]["mean_saved"], biased["0.5"][1]["mean_saved"])
        self.assertGreater(biased["0.5"][0]["mean_saved"], next(r["mean_saved"] for r in biased["0.5"] if r["rule"] == "rrx"))
        self.assertEqual(biased["1"][0]["rule"], "rrx")
        self.assertEqual(biased["10"][0]["rule"], "rrx")
        self.assertEqual(biased["10"][1]["rule"], "rrrx")
        self.assertEqual(biased["20"][0]["rule"], "rrrx")
        self.assertEqual(biased["20"][1]["rule"], "rrx")

    def test_negative_alpha_and_small_max_size_rejected(self):
        with self.assertRaises(ValueError):
            d3.analyze(max_size=2)
        with self.assertRaises(ValueError):
            d3.analyze(max_size=4, alphas=(-1.0,))


if __name__ == "__main__":
    unittest.main()
