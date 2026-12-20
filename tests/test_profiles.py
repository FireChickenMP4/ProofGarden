import io
from pathlib import Path
import sys
import unittest
from contextlib import redirect_stdout

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import profiles


class ProfileChecks(unittest.TestCase):
    def test_audit_requires_every_statement_and_only_standard_axioms(self):
        text = "".join(f"'Garden.Eight.{n}' depends on axioms: [propext, Quot.sound]\n"
                       for n in profiles.THEOREMS["Eight"])
        profiles.audit("Eight", text)
        for bad in (text + text, text.replace("sharp", "other"),
                    text.replace("propext", "Lean.ofReduceBool"), text.replace("propext", "sorryAx")):
            with self.subTest(text=bad), self.assertRaises(ValueError):
                profiles.audit("Eight", bad)

    def test_every_row_counts(self):
        header = "".join("LIB " + ",".join(rules) + "\n" for rules in profiles.LIBS.values())
        rows = "x 1 1 1 1\nrx 2 2 2 2\nsxx 3 3 3 3\n"
        with redirect_stdout(io.StringIO()):
            profiles.verify(io.StringIO(header + rows), 1)
            for bad in (header + rows.replace("rx 2", "rx 3"),
                        header + rows + rows, header + rows[:10], header.replace("rsxx,", "") + rows):
                with self.subTest(text=bad), self.assertRaises(ValueError):
                    profiles.verify(io.StringIO(bad), 1)


if __name__ == "__main__":
    unittest.main()
