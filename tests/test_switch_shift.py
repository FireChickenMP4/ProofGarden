"""用显式生成函数和离线转移表复核分界偏移。"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.layout import activate
activate()
import horizon
import switch_shift as shift


class Correction(unittest.TestCase):
    def test_closed_forms(self):
        # 所有增量为一时 H=U。仅连续两层循环收费时 H=p+q²z²U。
        constant = horizon.Automaton(((0, 1),), (((0, 1),),))
        pair = horizon.Automaton(((1, 0), (1, 1)), (((0, 0), (0, 0)),)*2)
        for p in (F(1, 8), F(3, 8)):
            h = F(1, 2**40)
            for machine in (constant, pair):
                v, e = shift.second(machine, p, h)
                for r in (p-h, p, p+h):
                    exact = 1/(2*r)
                    if machine is pair:
                        exact = (1-2*r)**2*(exact-2)
                    self.assertLessEqual(abs(v-exact), e)
                self.assertLess(e, F(1, 10**6))

    def test_all_three_switches(self):
        line = (ROOT/"archive/exhibits/docs/atlas-data.js").read_text(encoding="utf-8").splitlines()[1]
        data = json.loads(line.removeprefix("const atlasData = ").removesuffix(";"))
        machines = {k: horizon.Automaton(**t) for k, t in data["machines"].items()}
        compare = shift.Comparison(machines)
        for (a, b), floor in zip(shift.PAIRS, [1251840, -189021, -16394288], strict=True):
            lo, hi = compare.bracket(b, a)
            x, y = shift.shift(machines[a], machines[b], lo, hi)
            self.assertTrue(floor < x*10**6 <= y*10**6 < floor+1)

    def test_fail_closed(self):
        machine = horizon.compile_rules(()).minimize()
        for p, h in [(F(1, 3), F(0)), (F(1, 4), F(-1, 10)), (F(1, 4), F(1, 8))]:
            with self.assertRaises(ValueError):
                shift.second(machine, p, h)
        with self.assertRaises(ValueError):
            shift.shift(machine, machine, F(1, 4), F(1, 4) + F(1, 2**30))
