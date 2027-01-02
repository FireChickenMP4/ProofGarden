"""隔离已发生的检索事件与逐个强制首步的诊断。"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import reach


def event(name, before, kind, pending=None, path=()):
    return dict(name=name, before=before, kind=kind, pending=pending, path=list(path), holes=False)


class ReachTests(unittest.TestCase):
    def test_unsolved_menu_must_still_have_root_visits(self):
        arm = {"retrieved": ["a", "b"], "wave": 2, "probes": 256, "status": "budget"}
        prefix = [event("a", 1, "screened"), event("b", 1, "rejected")]
        reach.check_events(prefix, arm, {})
        for wrong in ([], prefix[:1], prefix[::-1], [*prefix, prefix[1]]):
            with self.assertRaises(ValueError):
                reach.check_events(wrong, arm, {})
        early = dict(arm, wave=3, status="exhausted", probes=10)
        with self.assertRaises(ValueError):
            reach.check_events(prefix + [dict(e, before=5) for e in prefix], early, {})

    def test_zero_pending_never_starts_an_extra_search(self):
        no_goals = dict(parent="a", passesHead=True, pending=0, probes=1, wave=3, status="exhausted")
        reach.check_pair(no_goals, "a", "Search.Carried.0")
        for changes in (dict(probes=2), dict(probes=256, status="budget"),
                        dict(status="solved", wave=2, trace=["Search.Carried.0"], proofHash=1, expandedHash=3)):
            with self.assertRaises(ValueError):
                reach.check_pair(dict(no_goals, **changes), "a", "Search.Carried.0")

    def test_free_filter_and_paid_probe(self):
        arm = {"retrieved": ["b", "a"], "probes": 2, "trace": ["first", "Search.Carried.0"],
               "wave": 1, "status": "solved"}
        aliases = {"a": "Search.Carried.0"}
        skip = event("b", 1, "screened", path=["first"])
        good = event("Search.Carried.0", 1, "matched", 0, ["first"])
        reach.check_events([skip, good], arm, aliases)
        for events in ([skip], [good, skip], [dict(skip, kind="rejected"), good],
                       [dict(good, path=[])], [dict(good, pending=None)],
                       [dict(good, name="a")], [dict(good, before=2)]):
            with self.assertRaises(ValueError):
                reach.check_events(events, arm, aliases)

    def test_full_pair_coverage_and_root_only(self):
        past = [{"name": "a"}, {"name": "b"}]
        old = {"name": "x", "base": {"retrieved": ["train"]}}
        first = dict(parent="a", passesHead=False, pending=0, probes=1, wave=1, status="solved",
                     trace=["Search.Carried.0"], proofHash=1, expandedHash=2)
        second = dict(parent="b", passesHead=True, pending=None, probes=1, wave=1, status="rejected")
        item = {"name": "x", "base": ["train"], "pairs": [first, second]}
        reach.validate([item], past, [old], "force")
        for pairs in ([first], [second, first], [first, first],
                      [dict(first, trace=["Search.Carried.1"]), second],
                      [dict(first, probes=2, trace=["Search.Carried.0", "Search.Carried.1"]), second],
                      [first, dict(second, probes=2)], [first, dict(second, status="exhausted")]):
            with self.assertRaises(ValueError):
                reach.validate([dict(item, pairs=pairs)], past, [old], "force")
        with self.assertRaises(ValueError):
            reach.validate([dict(item, base=["b"])], past, [old], "force")

    def test_skip_duplicates_and_same_round(self):
        rows, skip = reach.inputs()
        cells = misses = 0
        for stage in reach.ROUNDS:
            past, targets = reach.selection(rows, skip, stage, "force")
            self.assertTrue(all(r["round"] < stage and r["name"] not in skip and
                                reach.carry.solved(r["growing"]) for r in past))
            cells += len(past) * len(targets)
            misses += len(past) * sum(not reach.carry.solved(t["base"]) for t in targets)
        self.assertEqual((cells, misses), (104008, 82519))
