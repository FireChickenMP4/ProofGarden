from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import arena
import lab


def sample():
    events = [{"depth": 1, "goal": "P", "found": ["Garden.packed_rsxx"]},
              {"depth": 1, "step": "assumption", "after": [], "error": "failed"},
              {"depth": 1, "step": "apply Garden.packed_rsxx", "after": [], "error": None}]
    return {"id": "example", "events": events, "limit": False, "script": ["apply Garden.packed_rsxx"],
            "audit": {"dependencies": ["Garden.packed_rsxx"], "axioms": []}}


class ArenaTest(unittest.TestCase):
    def test_selection(self):
        cases = arena.cases()
        self.assertEqual(len(cases), 256)
        self.assertEqual(len(set(c["word"] for c in cases)), 128)
        self.assertEqual([c["id"] for c in cases[:2]], ["tank_162", "pal_162"])
        for tank, pal in zip(cases[::2], cases[1::2], strict=True):
            word = tank["word"]
            self.assertEqual(word, pal["word"])
            self.assertEqual(word.count("r") + word.count("s"), 8)
            for case in [tank, pal]:
                self.assertEqual(case["goal"].count(": Nat"), word.count("r"))

    def test_identical_module_when_only_order_changes(self):
        arena.check_sources()
        for g, h in [("early","late"), ("smallFirst","largeFirst")]:
            self.assertEqual(arena.prelude(g), arena.prelude(h))
            self.assertCountEqual(arena.catalog(g), arena.catalog(h))
            self.assertNotEqual(arena.catalog(g), arena.catalog(h))
        self.assertNotIn("theorem packed_", arena.prelude("base"))
        self.assertEqual(arena.prelude("prior").count("theorem packed_"), 2)
        self.assertIn("leak: packed_rsxx", arena.experiment("base", [], 40))

    def test_prefix_and_boundary(self):
        long = sample()
        short = {**long, "limit":True, "events":long["events"][:2], "audit":None, "script":[]}
        arena.compare(short, long, 2)
        arena.compare(long, long, 3)
        self.assertEqual(arena.metric(long, 2), arena.metric(short, 2))
        self.assertEqual(arena.metric(long, 2)["found"], 1)
        self.assertEqual(arena.metric(long, 2)["tried"], 0)
        self.assertEqual(arena.metric(long, 2)["used"], 0)
        self.assertEqual(arena.metric(long, 3)["used"], 1)
        self.assertEqual(arena.metric(long, 3)["failed"], 1)
        self.assertEqual(arena.curve([arena.compact(long)])[:5], [0, 0, 0, 1, 1])
        changed = deepcopy(short)
        changed["events"][0]["goal"] = "Q"
        with self.assertRaises(ValueError):
            arena.compare(changed, long, 2)
        with self.assertRaises(ValueError):
            arena.compare(short, long, 3)

    def test_excluded_template_and_bad_axiom(self):
        row = sample()
        arena.validate("early", [row], 3, [row])
        with self.assertRaises(ValueError):
            arena.validate("base", [row], 3, [row])
        row["audit"]["axioms"] = ["sorryAx"]
        with self.assertRaises(ValueError):
            arena.validate("early", [row], 3, [row])

    def test_checkpoint_identity(self):
        rows = [sample()]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "result.json"
            lab.atomic(path, lab.dump({"rows": rows, "checksum": lab.digest("first"+lab.dump(rows))}))
            self.assertEqual(arena.read_batch(path,"first","early",rows), rows)
            self.assertIsNone(arena.read_batch(path,"second","early",rows))
            self.assertIsNone(arena.read_batch(path,"first","late",[{"id":"different"}]))
            lab.atomic(path, "{")
            self.assertIsNone(arena.read_batch(path,"first","early",rows))

    def test_changes_during_build(self):
        with patch.object(arena,"inputs",side_effect=[{"old": 1},{"old": 2}]), \
             patch.object(arena.lab,"execute",return_value="lean"), \
             patch.object(arena,"paired",side_effect=AssertionError("不应执行搜索")):
            with self.assertRaisesRegex(ValueError, "输入发生变化"):
                arena.run(fresh=True)


if __name__ == "__main__":
    unittest.main()
