"""独立覆盖同批隔离、重复类型、分层闭包以及两类证明链。"""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import carry


def success(*used):
    slots = {"a": 0, "b": 1, "tie": 2}
    trace = ["Search.Carried." + str(slots.get(n, 99)) for n in used] or ["Eq.refl"]
    return {"status": "solved", "wave": 2, "probes": 10, "retrieved": list(used),
            "trace": trace, "used": list(used), "proofHash": 1, "expandedHash": 2 if used else 1}


def failure(*retrieved):
    return {"status": "budget", "wave": 2, "probes": 256, "retrieved": list(retrieved)}


def row(i, name, a, b, c):
    return dict(round=i, root="M", name=name, base=a, seed=b, growing=c)


class CarryTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            row(1, "a", success(), success(), success()),
            row(1, "skip", success(), success(), success()),
            row(2, "b", failure(), success("a"), success("a")),
            row(2, "tie", success(), success("a"), success("a")),
            row(3, "multi", failure(), failure("a"), success("a", "b")),
            row(3, "weak", failure(), failure("a"), success("tie")),
            row(3, "alone", failure(), success("a"), success("a")),
            row(3, "loss", success(), success(), failure("b")),
        ]
        self.boxes = [[["M", r["name"]] for r in self.rows if r["round"] == i] for i in [1, 2, 3]]

    def test_chains_with_multiple_parents(self):
        carry.validate(self.rows, self.boxes, {"skip"})
        report = carry.summary(self.rows)
        self.assertEqual(report["2"]["growing"]["gained_using"], ["b"])
        self.assertEqual(report["3"]["chains"], [["a", "b", "multi"], ["a", "tie", "weak"]])
        self.assertEqual(report["3"]["strict_chains"], [["a", "b", "multi"]])
        self.assertEqual(report["3"]["growing"]["lost"], ["loss"])

    def test_no_same_round_or_skipped_facts(self):
        for i, arm, parent in [(4, "growing", "weak"), (4, "growing", "skip"),
                               (4, "seed", "b"), (2, "growing", "multi")]:
            bad = copy.deepcopy(self.rows)
            bad[i][arm] = success(parent)
            with self.assertRaises(ValueError):
                carry.validate(bad, self.boxes, {"skip"})
        bad = copy.deepcopy(self.rows)
        bad[4]["growing"]["used"] = ["a"]
        with self.assertRaises(ValueError):
            carry.validate(bad, self.boxes, {"skip"})

    def test_simultaneous_layers(self):
        edges = [("D/C.lean", ["D.A", "D.B"]), ("D/B.lean", ["D.A"]),
                 ("D/A.lean", ["Init"]), ("D/Missing.lean", ["Unavailable"])]
        self.assertEqual(carry.layers(["Init"], edges), [("D.A",), ("D.B",), ("D.C",)])
        self.assertEqual(carry.layers(["Init"], edges[::-1]), carry.layers(["Init"], edges))

    def test_substituting_another_retrieved_parent(self):
        # 两个事实都被检索到，换成另一个会把普通链误报成严格链。
        item = self.rows[5]["growing"]
        item["retrieved"].append("b")
        carry.validate(self.rows, self.boxes, {"skip"})
        item["used"] = ["b"]
        with self.assertRaises(ValueError):
            carry.validate(self.rows, self.boxes, {"skip"})

    def test_original_answer_instead_of_fresh_name(self):
        for source in ("a", "b", "skip", "multi"):
            bad = copy.deepcopy(self.rows)
            for arm in ("seed", "growing"):
                bad[2][arm].update(trace=[source], used=[], proofHash=1, expandedHash=1)
            with self.assertRaisesRegex(ValueError, "原题名"):
                carry.validate(bad, self.boxes, {"skip"})
