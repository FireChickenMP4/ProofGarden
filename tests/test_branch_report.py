"""分叉窗口用实际费用截断，原题取所有路径的并集。"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import branch_report as report


def scan(steps, codes="M"):
    return {"matches": [{"index": i, "probes": n, "status": status, "pending": 0}
                        for i, n, status in steps],
            "decisions": codes, "probes": len(codes) + sum(n-1 for _, n, _ in steps)}


def item(name, pairs):
    row = {"name": name, "direct": ["Eq.refl"],
           "nodes": [{"path": ["split"], "visits": [[3, 2, 9]], "queue": 2, "holes": True,
                      "base": a, "stored": b} for a, b in pairs]}
    past = [{"name": x, "growing": {"trace": ["Eq.refl"]}} for x in ("a", "b")]
    return ({"base": {"probes": 256}, "growing": {"retrieved": ["a"]}}, row, past)


class ReportTests(unittest.TestCase):
    def test_partial_last_continuation_and_exact_cut(self):
        s = scan([(1, 252, "exhausted"), (3, 2, "solved"), (4, 1, "solved")], "XMXMM")
        self.assertEqual(report.measure(s, 255), {"full": True, "prefix": False, "prefix_probes": 255})
        self.assertEqual(report.measure(s, 256), {"full": True, "prefix": True, "prefix_probes": 256})
        self.assertEqual(report.measure(s, 999)["prefix_probes"], 256)
        self.assertEqual(report.measure(scan([], "xxx"), 8)["prefix_probes"], 3)

    def test_success_on_different_paths_and_no_path_denominator(self):
        a = scan([(0, 2, "solved")])
        b = scan([(0, 256, "budget"), (1, 1, "solved")], "Mm")
        miss = scan([], "X")
        result = report.summarize([item("goal", [(a, miss), (miss, b)]), item("stalled", [])])
        full = result["paired"]["full"]
        self.assertEqual(full["targets"]["both"], 1)
        self.assertEqual(full["targets"]["neither"], 1)
        self.assertEqual(full["paths"]["both"], 0)
        self.assertEqual(result["witnesses"]["prefix"]["base_only"], ["goal"])
        self.assertEqual(result["scope"]["visits"], 4)
        self.assertEqual(result["scope"]["paths_stored_without_direct"], 1)
        self.assertEqual(result["scope"]["stored_matches_on_original_list"], 1)

    def test_replay_includes_all_wins_and_first_appearance_per_source(self):
        miss = scan([], "X")
        a = scan([(0, 3, "exhausted")])
        b = scan([(1, 3, "exhausted")], "XM")
        success = scan([(0, 2, "solved")])
        batch = [item(str(i), [pair]) for i, pair in enumerate(
            [(miss, a), (miss, a), (miss, b), (success, a), (miss, success)])]
        self.assertEqual([row["name"] for _, row in report.replay_sample(batch)], ["0", "2", "3", "4"])

    def test_equal_counts_on_different_prefixes_do_not_imply_same_coverage(self):
        hit = scan([(0, 2, "exhausted")])
        miss = scan([], "X")
        other = scan([(1, 2, "exhausted")], "XM")
        case = item("goal", [(hit, miss), (miss, hit), (hit, hit), (hit, other)])
        case[2][0]["name"] = "Opposite.unop_op"
        counts = report.summarize([case])["reflexivity"]
        self.assertEqual((counts["refl"], counts["opposite"], counts["both"]), (3, 2, 1))
        self.assertEqual(counts["same_cost_and_no_new_goals"], 1)
        self.assertEqual((counts["refl_without_stored"], counts["stored_without_refl"],
                          counts["stored_without_opposite"]), (1, 1, 1))
