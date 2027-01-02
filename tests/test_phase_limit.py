"""独立核对全权重覆盖中的势、驻点误差、端点和分界。"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.layout import activate
activate()
import horizon
import phase_limit as phase
from limit_cost import limit_interval, mixing


def chart():
    line = (ROOT/"archive/exhibits/docs/atlas-data.js").read_text(encoding="utf-8").splitlines()[1]
    return json.loads(line.removeprefix("const atlasData = ").removesuffix(";"))


class WholeAxis(unittest.TestCase):
    def test_viewer_accepts_the_result_of_compute(self):
        # 使用单态机器，只检查接口，避免普通单测重建全部大表。
        machine = horizon.compile_rules(()).minimize()
        with patch.object(horizon, "canonical", return_value=machine), \
             patch.object(phase, "chart_limits", return_value={"test": 1}):
            snapshot = horizon.viewer_data(horizon.compute(1))
        self.assertIn('"limits":{"test":1}', snapshot)

    def test_reject_unbound_mirror_and_invalid_mixing_bounds(self):
        data = chart()["machines"]
        machines = {k:horizon.Automaton(**v) for k, v in data.items()}
        machines["sxrx"] = machines["rrrx"]
        with patch.object(phase.Comparison, "group", return_value=[]):
            with self.assertRaisesRegex(ValueError, "sxrx"):
                phase.verify(machines)
        with self.assertRaises(ValueError):
            mixing(horizon.compile_rules(()), [8], 4, 8)

    def test_constant_and_periodic_increments(self):
        machine = horizon.compile_rules(()).minimize()
        self.assertEqual(phase.loop_bound(machine), (1, 0, 0, 1, 1))
        estimate = phase.estimate(machine, F(1, 4), F(1, 40))
        self.assertEqual((estimate.value, estimate.slope), (1, 0))
        for rule, expected in [("rrx", F(1, 2)), ("rrrx", F(1, 3))]:
            mean = phase.loop_bound(horizon.compile_rules([rule]).minimize())[0]
            self.assertEqual(mean, expected)
        # 两个循环分量有不同的平均增量，不能沿用统一势。
        bad = horizon.Automaton(((0, 0), (1, 1)), ())
        with self.assertRaises(ValueError):
            phase.loop_bound(bad)

    def test_finite_tail_and_common_binary_states(self):
        machines = {k:horizon.Automaton(**v) for k, v in chart()["machines"].items()}
        for machine in machines.values():
            a, b = phase.binary_overlap(machine)
            self.assertEqual(b, a+1)
        self.assertEqual(phase.tail_cutoff(machines, "ABCDEFG", "F"), 2)
        self.assertEqual(phase.tail_cutoff(machines, phase.d3.candidates(), "rrrx"), 22)
        with self.assertRaises(ValueError):
            phase.tail_cutoff(machines, "ABCDEFG", "B")
        # 二叉节点数的奇偶状态不可能在相邻规模重合。
        parity = horizon.Automaton((), (((1, 0), (0, 0)), ((0, 0), (1, 0))))
        with self.assertRaises(ValueError):
            phase.binary_overlap(parity)

    def test_local_enclosures_at_rational_points(self):
        data = chart()
        for name, center in [("rrrx", F(1, 8)), ("B", F(3, 8)), ("F", F(7, 16))]:
            machine = horizon.Automaton(**data["machines"][name])
            h = F(1, 4096)
            box = phase.estimate(machine, center, h)
            self.assertIsNotNone(box)
            for t in [-h, F(0), h/2, h]:
                p = center + t
                a, b = limit_interval(machine, phase.alpha(p))
                value = box.value + t*box.slope
                self.assertLess(value-box.error, a*(1-p))
                self.assertLess(b*(1-p), value+box.error)

    def test_published_switches_have_the_stated_endpoints(self):
        data = chart()["limits"]
        for group, brackets in [
            ("four", ["0.5897317536"]),
            ("ninth", ["0.6787555103", "10.9847542256"]),
        ]:
            for cut, left in zip(data[group]["crossings"], brackets, strict=True):
                lo, hi = map(F, cut["interval"])
                self.assertTrue(F(left) < lo < hi < F(left) + F(1, 10**10))

    def test_fail_closed(self):
        with self.assertRaises(ValueError):
            phase.inverse([[1, 2], [2, 4]])
        with self.assertRaises(ValueError):
            phase.verify({})
        machine = horizon.compile_rules(("rrx",)).minimize()
        with self.assertRaises(ValueError):
            phase.estimate(machine, F(1, 3), F(1, 32))
        with self.assertRaises(ValueError):
            phase.estimate(machine, F(1, 2), F(1, 32))
        comparison = phase.Comparison({"a":machine, "b":machine})
        with self.assertRaises(ValueError):
            comparison.bracket("a", "b")
        with self.assertRaises(ValueError):
            comparison.cover("a", "b", F(1, 4), F(3, 8), depth=30)


if __name__ == "__main__":
    unittest.main()
