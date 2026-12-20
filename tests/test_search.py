"""用真实 Lean 覆盖回溯、预算、依赖和反例。"""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


def query(line, *, expect_failure=False):
    response = subprocess.run(
        ["lean", "--stdin"], cwd=ROOT,
        env={**os.environ, "LEAN_PATH": str(ROOT / ".lake/build/lib")},
        input="import Reuse\nopen Garden\n" + line + "\n",
        text=True, capture_output=True, timeout=30)
    if expect_failure:
        assert response.returncode, response.stdout
        return response.stdout
    if response.returncode:
        raise AssertionError(response.stdout + response.stderr)
    return [json.loads(row[7:]) for row in response.stdout.splitlines()
            if row.startswith("GARDEN ")]


class SearchTest(unittest.TestCase):
    def test_failed_assumption_consumes_one_try(self):
        record, = query('#probe "single" 3 [Garden.mirror_ok] : Preserves occupied mirror')
        self.assertEqual(record["script"], ["apply Garden.mirror_ok"])
        self.assertEqual(len(record["events"]), 3)
        self.assertIn("Garden.mirror_ok", record["audit"]["dependencies"])

    def test_budget_stops_before_application(self):
        record, = query('#probe "single" 2 [Garden.mirror_ok] : Preserves occupied mirror')
        self.assertTrue(record["limit"])
        self.assertIsNone(record["audit"])
        self.assertEqual(len(record["events"]), 2)

    def test_mixed_case(self):
        record, = query('#probe "mixed" 32 [Garden.chain, Garden.repeat_ok, Garden.mirror_ok, Garden.push_ok] : '
                        '∀ (n x : Nat), Preserves occupied (times n (follow mirror (push x)))')
        for fact in ("Garden.chain", "Garden.repeat_ok", "Garden.mirror_ok", "Garden.push_ok"):
            self.assertIn(fact, record["audit"]["dependencies"])

    def test_applied_but_abandoned(self):
        line = '#probe "repair" {} [Garden.chain, Garden.refill_ok] : Preserves positive (follow (debit 1) (refill 1))'
        early, full = query(line.format(22) + "\n" + line.format(23))
        self.assertTrue(early["limit"])
        self.assertEqual(early["events"], full["events"][:22])
        self.assertEqual(len(full["events"]), 23)
        self.assertIn("apply Garden.chain", [e.get("step") for e in full["events"]])
        self.assertNotIn("Garden.chain", full["audit"]["dependencies"])
        self.assertNotIn("Garden.refill_ok", full["audit"]["dependencies"])

    def test_counterexample_never_proved(self):
        record, = query('#probe "debit" 32 [] : Preserves positive (debit 1)')
        self.assertIsNone(record["audit"])
        self.assertFalse(record["limit"])
        self.assertEqual(record["script"], [])

    def test_chain_does_not_loop_on_a_nested_occurrence(self):
        record, = query('#probe "loop" 64 [Garden.chain, Garden.push_ok, Garden.mirror_ok] : '
                        '∀ n x : Nat, Preserves occupied (times n (follow mirror (push x)))')
        self.assertIn("Garden.chain", record["events"][0]["found"])
        self.assertFalse(record["limit"])
        self.assertIsNone(record["audit"])
        self.assertNotIn("apply Garden.chain", [e.get("step") for e in record["events"]])

    def test_unexpected_axiom_and_placeholder(self):
        for source in ["axiom missing : False\ntheorem bad : False := missing",
                       "theorem bad : False := by sorry"]:
            self.assertIn("unexpected axiom", query(source + "\n#audit bad", expect_failure=True))


if __name__ == "__main__":
    unittest.main()
