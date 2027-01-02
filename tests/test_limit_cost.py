"""用可手算的几何分布核对极限证书，并验证不可判定时会报错。"""
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import horizon
import limit_cost as cert


class LimitCosts(unittest.TestCase):
    def test_floor(self):
        s = 10**32
        for a in [Fraction(1, 100), 1, 3, 20, Fraction(677, 1000)]:
            u = cert.critical_floor(a, s)
            self.assertLessEqual(a*u*u + 2*u*s, s*s)
            self.assertGreater(a*(u+1)**2 + 2*(u+1)*s, s*s)

    def test_exact_geometric_runs(self):
        # a=3 时叶、循环、串联各占 1/3。连续循环长度呈几何分布。
        for rules, expected in [((), Fraction(3, 2)), (("rrx",), Fraction(11, 8)),
                                (("rrrx",), Fraction(37, 26))]:
            machine = horizon.compile_rules(rules).minimize()
            lo, hi = cert.limit_interval(machine, 3)
            self.assertLess(lo, expected)
            self.assertLess(expected, hi)
            self.assertLess(hi-lo, Fraction(1, 10**20))

    def test_irrational_root(self):
        lo, hi = cert.limit_interval(horizon.compile_rules(()), 1)
        self.assertGreater(lo, 1)
        self.assertLess(2*(lo-1)**2, 1)
        self.assertGreater(2*(hi-1)**2, 1)

    def test_undecided_is_not_a_tie(self):
        with self.assertRaises(ValueError):
            cert.strict_group({"A":(0, 2), "B":(1, 3), "F":(4, 5)})
        for alpha in [0, -2, 0.5]:
            with self.assertRaises(ValueError):
                cert.limit_interval(horizon.compile_rules(()), alpha)
        with self.assertRaises(ValueError):
            cert.limit_interval(horizon.compile_rules(()), 1, scale=1)


if __name__ == "__main__":
    unittest.main()
