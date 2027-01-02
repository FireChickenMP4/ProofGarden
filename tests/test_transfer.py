from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import lab
import transfer


class TransferTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        transfer.build()

    def test_same_raw_goals_and_parameters(self):
        direct = list(transfer.targets("direct"))
        self.assertEqual(len(direct), 12)
        for mode in transfer.MODES:
            rows = list(transfer.targets(mode))
            self.assertEqual([r["goal"] for r in rows], [r["goal"] for r in direct])
            self.assertEqual([r["args"] for r in rows], [r["args"] for r in direct])
            lab.lean(transfer.adapters(rows))

    def test_reversing_the_order_is_detected(self):
        cases = list(transfer.targets("both"))
        pair = next(c for c in cases if c["id"] == "parity_pair")
        pair["adapted"] = "(follow pop padZero)"
        with self.assertRaisesRegex(RuntimeError, "unsolved goals"):
            lab.lean(transfer.adapters([pair]))

    def test_proof_of_normalized_goal_alone_is_insufficient(self):
        cases = [next(c for c in transfer.targets("both") if c["id"] == "stats_loop")]
        rows = transfer.search(cases)
        self.assertTrue(rows[0]["audit"])
        cases[0]["bridge"] = ""
        with self.assertRaisesRegex(RuntimeError, "failed to unify"):
            transfer.replay(cases, rows, True)

    def test_reject_edited_inputs(self):
        with patch.object(transfer, "inputs", side_effect=[{"a":"old"},{"a":"new"}]), \
                patch.object(transfer, "build"), patch.object(lab, "lean", side_effect=AssertionError):
            with self.assertRaisesRegex(ValueError, "变动"):
                transfer.experiment()

    def test_indirect_import_is_rejected(self):
        original = lab.lean
        with patch.object(lab, "lean", side_effect=lambda s: original("import Reuse.Chain\n" + s)):
            with self.assertRaisesRegex(RuntimeError, "leak: chain"):
                transfer.search([next(transfer.targets("both"))], generic=False)


if __name__ == "__main__":
    unittest.main()
