"""前缀调度只使用两条既定搜索轨迹，失败和重复尝试照常计费。"""
import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import search_report as report


def record(cost, success, helper=False):
    return {"stats": {"probes": cost}, "status": "solved" if success else "exhausted",
            "helpers": [7] if helper else [], "wave": 1}


class PrefixControl(unittest.TestCase):
    def test_every_cut_on_small_runs(self):
        # 穷举两条轨迹的成功、早停及预算之外的首次成功，逐次扣费作参照。
        outcomes = [record(n, ok) for n, ok in product(range(1, 7), (True, False))]
        cases = [{"base": a, "support": b} for a, b in product(outcomes, repeat=2)]
        for limit in range(1, 6):
            for rows in [[r] for r in cases] + [cases, cases[::17]]:
                counts = []
                for cut in range(limit+1):
                    spent = solved = 0
                    for row in rows:
                        remaining = limit
                        for arm, allowance in (("base", cut), ("support", limit)):
                            steps = row[arm]["stats"]["probes"]
                            taken = min(steps, allowance, remaining)
                            spent += taken
                            remaining -= taken
                            if steps == taken and row[arm]["status"] == "solved":
                                solved += 1
                                break
                    counts.append(solved)
                result = report.order(rows, limit)
                self.assertEqual(result["prefix"], counts[-1])
                self.assertEqual(result["probes"], spent)
                self.assertEqual(result["best"], max(counts))
                self.assertEqual([i for lo, hi in result["best_ranges"] for i in range(lo, hi+1)],
                                 [i for i, n in enumerate(counts) if n == max(counts)])

    def test_union_can_be_unattainable(self):
        rows = [{"base": record(60, True), "support": record(100, False)},
                {"base": record(100, False), "support": record(60, True)}]
        self.assertEqual(report.order(rows, 100),
                         {"union": 2, "best": 1, "best_ranges": [[0, 40], [60, 100]],
                          "prefix": 1, "gained": 0, "lost": 0, "probes": 160})
        result = report.order(rows, 120)
        self.assertEqual(result["best_ranges"], [[60, 60]])
        self.assertEqual(result["best"], 2)

    def test_prefix_stops_at_the_first_success(self):
        rows = [{"base": record(70, True), "support": record(100, False)},
                {"base": record(5, False), "support": record(70, True)}]
        self.assertEqual(report.order(rows, 75),
                         {"union": 2, "best": 2, "best_ranges": [[70, 75]],
                          "prefix": 1, "gained": 1, "lost": 1, "probes": 150})

    def test_exact_boundary(self):
        x = {"base": record(64, True), "support": record(1, True, True)}
        self.assertEqual(report.prefix(x), (64, False))
        x["base"] = record(65, True)
        self.assertEqual(report.prefix(x), (65, True))
        x["support"] = record(960, True, True)
        self.assertEqual(report.prefix(x), (1024, True))
        x["support"] = record(961, True, True)
        self.assertEqual(report.prefix(x), (None, False))

    def test_early_exhaustion(self):
        x = {"base": record(6, False), "support": record(50, True)}
        self.assertEqual(report.prefix(x), (56, False))
        x["support"] = record(4, False)
        self.assertEqual(report.prefix(x), (None, False))

    def test_old_pair_identity(self):
        helper = record(17, True, True)
        index = {"a": {"support": {"uses": [0]*7+[1]}},
                 "b": {"support": {"uses": [1]+[0]*7}}}
        rows = [{"name": n, "supportLast": helper} for n in index]
        self.assertEqual(report.compare(rows, index, "supportLast", 16)["found"], 0)
        self.assertEqual(report.compare(rows, index, "supportLast", 17),
                         {"foldable": 2, "found": 2, "foldable_found": 2,
                          "uses_helper": 2, "same_helper": ["a"]})
