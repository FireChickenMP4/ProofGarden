"""用直接最小成本复核测试集见证，用篡改数据检查阈值验证器。"""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import ninth_rule_d3 as d3
import ninth_thresholds as thresholds
import small_suite as ss


class MinimumSuites(unittest.TestCase):
    def test_witnesses_match_the_symbolic_plans(self):
        for library in [frozenset(), ss.POOL, *ss.witnesses(), *ss.OPTIMA]:
            symbolic = {t for t in ss.TREES if not any(s <= library for s in ss.requirements(t))}
            self.assertEqual(symbolic, ss.failures(library))

    def test_minimum_and_mandatory(self):
        required, suites = ss.verify()
        self.assertEqual(len(ss.TREES), 121)
        self.assertEqual(len(required), 25)
        self.assertEqual(len(set(suites)), 9)
        self.assertEqual(frozenset.intersection(*suites), required | ss.PURE)
        self.assertEqual({len(s) for s in suites}, {29})
        self.assertTrue(all(not ss.failures(lib) for lib in ss.OPTIMA))
        self.assertEqual(len(ss.passing_bases(required)), 202)

    def test_reject_overlap(self):
        libraries = list(ss.witnesses())
        libraries[0] = libraries[1]
        with patch.object(ss, "witnesses", return_value=libraries), self.assertRaises(ValueError):
            ss.verify()


class Thresholds(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = d3.analyze(8, (), include_census=True)["census"]

    def test_winners_and_limits(self):
        cert = thresholds.certify(self.data)
        self.assertEqual(len(cert["dominated"]), 16)
        self.assertEqual([x["difference"] for x in cert["crossings"]], [
            [0, -1133, -476, 548, 2166, 1791, 550, 83, 4],
            [0, 0, -1380, -3246, -2622, -846, -62, 11, 0]])
        for x, best in [(Fraction(1, 2), {"srxx", "sxrx"}), (1, {"rrx"}), (10**30, {"rrrx"})]:
            scores = {k: thresholds.evaluate(row, x) for k, row in self.data["savings"].items()}
            self.assertEqual({k for k, v in scores.items() if v == max(scores.values())}, best)

    def test_reject_bad_coefficients_and_endpoints(self):
        for key in ("sxrx", "srrxx", "rrrx"):
            broken = deepcopy(self.data)
            broken["savings"][key][1] += 100000
            with self.assertRaises(ValueError):
                thresholds.certify(broken)
        with self.assertRaises(ValueError):
            thresholds.crossing([-1, 2, -1, 1], ("0", "2"))
        with self.assertRaises(ValueError):
            thresholds.certify(self.data, (("0.1", "0.2"), ("13", "14")))
        with self.assertRaises(ValueError):
            thresholds.certify(self.data, (("0.1", "10"), ("9", "14")))
