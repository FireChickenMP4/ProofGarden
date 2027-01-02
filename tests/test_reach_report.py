"""同一检索位置会反复出现，按位置计数与按尝试计数须分开。"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import reach_report as report


class ReachReportTests(unittest.TestCase):
    def test_distinct_pairs_and_repeated_visits(self):
        names = {"a": "X", "b": "Y", "c": "Z"}
        old = {"name": "goal", "base": {"retrieved": []}, "growing": {"retrieved": list(names)}}
        log = [{"name": n, "kind": k, "path": path, "pending": count, "holes": bool(path)}
               for n, k, path, count in [
                   ("X", "screened", [], None), ("Y", "screened", [], None),
                   ("X", "rejected", ["r"], None), ("X", "matched", ["s"], 0),
                   ("X", "matched", ["t"], 2)]]
        seen = {"base": {"events": []}, "growing": {"events": log}}
        result = report.observed_stats([(old, seen, names)])
        c = result["groups"]["carried"]
        self.assertEqual((c["slots"], c["unseen"], c["screened_only"], c["tried"]), (3, 1, 1, 1))
        self.assertEqual((c["matched"], c["matches"], c["probes"], c["skips"]), (1, 2, 3, 2))
        self.assertEqual((c["root_matched"], c["later_matched"], c["open_matches"]), (0, 1, 2))
        self.assertEqual(len(result["carried_matches"]), 1)
        report.check_common_roots(seen, [{"parent": "a", "passesHead": False}], names)
        with self.assertRaises(ValueError):
            report.check_common_roots(seen, [{"parent": "a", "passesHead": True, "pending": None}], names)

    def test_pairs_do_not_multiply_target_count(self):
        old = {"name": "goal", "base": {"trace": ["Eq.refl"]}, "growing": {"retrieved": ["a"]}}
        p = {"parent": "a", "status": "solved", "pending": 0, "passesHead": True, "probes": 1}
        items = [p, dict(p, parent="b", passesHead=False),
                 dict(p, parent="c", status="rejected", pending=None)]
        stats = report.forced_stats([(old, {"pairs": items})])
        c = stats["counts"]
        self.assertEqual((c["solved"], c["targets_solved"], c["matched_screened_out"]), (2, 1, 1))
        self.assertEqual((c["prior_refl"], c["targets_via_refl"], dict(c)["budget"]), (1, 1, 0))
        self.assertEqual((c["solved_retrieved"], c["solved_screened_out"]), (1, 1))
        self.assertEqual([s["retrieved"] for s in stats["wins"][0]["successes"]], [True, False])

    def test_replay_includes_unsolved_matches_and_ignores_training_hits(self):
        forced = {"pairs": [{"pending": None}, {"pending": 2, "status": "exhausted"}]}
        self.assertTrue(report.has_match("force", forced, {"X"}))
        log = [{"name": "A", "kind": "matched"}, {"name": "X", "kind": "rejected"}]
        observed = {"growing": {"events": log}}
        self.assertFalse(report.has_match("observe", observed, {"X"}))
        log.append({"name": "X", "kind": "matched"})
        self.assertTrue(report.has_match("observe", observed, {"X"}))
