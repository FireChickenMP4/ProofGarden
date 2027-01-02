"""用可手算的配对结果检查引理优势和复验证据。"""
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import premises


def row(name, base, added):
    def arm(cost):
        return {"status": "solved", "stats": {"probes": cost}}
    return {"root": "M", "name": name, "retrieved": [], "base": arm(base), "support": arm(added)}


class PairedCases(unittest.TestCase):
    def test_actual_short_runs_match_the_long_prefix(self):
        hit = {"status": "solved", "wave": 1, "stats": {"probes": 256}, "trace": ["old"]}
        miss = {"status": "budget", "wave": 2,
                "stats": {"probes": 256, "helperProbes": 23, "helperMatches": 4}}
        delayed = {"status": "solved", "wave": 3,
                   "stats": {"probes": 257, "helperProbes": 24, "helperMatches": 4}}
        self.assertTrue(premises.same_prefix(hit, hit, 256))
        self.assertFalse(premises.same_prefix(miss, hit, 256))
        self.assertFalse(premises.same_prefix(dict(hit, trace=["wrong"]), hit, 256))
        self.assertTrue(premises.same_prefix(miss, delayed, 256))
        self.assertFalse(premises.same_prefix(dict(miss, status="exhausted"), delayed, 256))
        self.assertFalse(premises.same_prefix(dict(miss, stats=dict(miss["stats"], helperMatches=5)),
                                              delayed, 256))

    def test_index_rebuilds_ties_and_stage_boundaries(self):
        def item(i, name, base, seed, growing, hit=True):
            def entry(names):
                return {"retrieved": names, "status": "solved" if hit else "budget", "wave": 0}
            return {"round": i, "name": name, "base": entry(base), "seed": entry(seed),
                    "growing": entry(growing)}
        base = ["t" + str(i) for i in range(8)]
        types = {"bank": {t: ["X"] for t in reversed(base)},
                 "targets": {"a": ["X"], "b": ["X", "Y"], "c": ["X", "Y"],
                             "d": ["X", "Y"], "duplicate": ["X", "Y"]}}
        seed = ["a", *base[:-1]]
        rows = [item(1, "a", base, base, base), item(2, "b", base, seed, seed),
                item(2, "c", base, seed, seed, False), item(3, "d", base, seed, ["b", "a", *base[:-2]])]
        data = premises.audit_index(rows, types, {"duplicate"})
        self.assertEqual(data["2"]["changed"], {"direct": 1, "budget": 1})
        self.assertEqual(data["2"]["retrieved"], {"a": 2})
        self.assertEqual(data["3"]["shared"]["b"], {"X, Y": 1})
        for wrong in (["a", "b"], ["b", "c"], ["b", "duplicate"]):
            rows[-1]["growing"]["retrieved"] = [*wrong, *base[:-2]]
            with self.assertRaisesRegex(ValueError, "重排"):
                premises.audit_index(rows, types, {"duplicate"})

    def test_first_hits_include_one_sided_misses(self):
        rows = [row("a", 2, 1), row("b", 3, 4), row("c", 1, 1), row("d", 1, 1024)]
        rows[2]["support"]["status"] = "exhausted"
        rows[3]["base"]["status"] = "exhausted"
        self.assertEqual(premises.timing(rows, "support"), {"earlier": 2, "later": 2, "last_hit": 1024})

    def test_recheck_keeps_all_promotions_and_losses_in_order(self):
        def item(n, *solvers):
            return {"name": n, **{a: {"status": "solved" if a in solvers else "budget"}
                                 for a in premises.carry.ARMS}}
        rows = [item("old", "base", "seed", "growing"), item("miss"), item("loss", "base"),
                item("seed", "seed"), item("new", "growing")]
        expected = rows[:1] + rows[2:]
        with patch.object(premises.pilot, "invoke") as invoke:
            invoke.return_value = "".join("PILOT carry " + json.dumps(r) + "\n" for r in expected)
            self.assertEqual(premises.replay_hits({}, [], rows), 4)
            self.assertIn("hitsOnly := true", invoke.call_args.kwargs["source"])
            self.assertNotIn("hitsOnly", premises.carry.program([], True))
            self.assertEqual(json.loads(invoke.call_args.args[0]["PROOFGARDEN_NAMES"]),
                             ["old", "loss", "seed", "new"])
            invoke.return_value = invoke.return_value.splitlines()[0]
            with self.assertRaisesRegex(ValueError, "跨批命中"):
                premises.replay_hits({}, [], rows)
    def test_stop_counts_at_a_shorter_budget(self):
        rows = [
            {"base": {"stats": {"probes": cost}, "status": status, "wave": wave}}
            for cost, status, wave in [(5, "solved", 0), (6, "solved", 0), (4, "solved", 2),
                                       (4, "exhausted", 3), (5, "exhausted", 3), (10, "budget", 2)]
        ]
        # 正好在最后一次成功仍算成功。正好试完但未解时，短预算回放记为达限。
        self.assertEqual(premises.stops(rows, "base", 5), {"direct": 1, "exhausted": 1, "capped": 3})
        self.assertEqual(premises.stops(rows, "base", 10), {"direct": 2, "exhausted": 2, "capped": 1})

    def test_track_each_original_advantage(self):
        before = [row(n, 9, 1) for n in "abcd"] + [row("e", 9, 9)]
        after = [row(n, b, a) for n, (b, a) in zip("abcde", [(9, 1), (1, 1), (1, 9), (9, 9), (9, 1)])]
        self.assertEqual(premises.paired(before, after, "support", 8), {
            "gained": ["e"], "lost": ["c", "d"], "retained_advantage": ["a"],
            "base_caught_both": ["b"], "base_only": ["c"], "neither": ["d"],
            "new_advantage": ["e"],
        })
        self.assertFalse(any(premises.paired(before, after, "support", 9).values()))

    def test_independent_replay_at_256(self):
        original = [row("a", 256, 8), row("b", 257, 4)]
        original[0]["base"].update(wave=1, proofHash=3, expandedHash=3, trace=["Eq.refl"])
        current = [
            {"root": "M", "round": 1, "name": "a", "base": {**original[0]["base"],
             "retrieved": [], "probes": 256}},
            {"root": "M", "round": 1, "name": "b",
             "base": {"retrieved": [], "probes": 256, "status": "budget"}},
        ]
        premises.first_round(current, original[::-1])
        current[0]["base"]["expandedHash"] = 2
        with self.assertRaises(ValueError):
            premises.first_round(current, original)

    def test_retrieval_drift(self):
        x, y = row("a", 1, 2), row("a", 1, 2)
        y["retrieved"] = ["another"]
        with self.assertRaisesRegex(ValueError, "检索名单"):
            premises.compare([x], [y])
