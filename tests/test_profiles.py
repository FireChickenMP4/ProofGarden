import io
from pathlib import Path
import sys
import unittest
from contextlib import redirect_stdout

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import profiles
import distribution_d4 as d4
import small_suite as suites
import ninth_rule_d3 as ninth


class ProfileChecks(unittest.TestCase):
    def test_finite_rows_cover_exactly_the_declared_sets_and_costs(self):
        def codes(words):
            return ",".join(sorted(words, reverse=True))

        required, optimal = suites.verify()
        rows = ["FIXED " + codes(required), *["SUITE " + codes(ts) for ts in optimal]]
        rows.append("TREES " + ",".join(suites.TREES))
        for rules in suites.witnesses():
            costs = profiles.controls.costs(suites.INDEX, rules)
            row = " ".join(str(costs[t]) for t in suites.TREES)
            rows.append(f"WIT {codes(rules)} {codes(suites.failures(rules))} {row}")
        rows.extend(["BASE " + codes(ninth.base_eight()), "EXTRA " + codes(ninth.candidates()),
                     "x" + " 1" * 21])

        def check(data):
            profiles.verify_finite(io.StringIO("\n".join(data) + "\n"), 0)

        with redirect_stdout(io.StringIO()):
            check(rows)
            for i, wrong in [(0, rows[0] + ",x"), (1, rows[2]), (10, rows[10] + ",x"),
                             (11, rows[12]), (12, rows[12] + " 1"), (-3, rows[-2]),
                             (-2, rows[-2] + ",rrx"), (-1, rows[-1][:-1] + "2")]:
                bad = rows.copy()
                bad[i] = wrong
                with self.subTest(row=i), self.assertRaises(ValueError):
                    check(bad)
            for bad in [rows[:-1], rows + ["x"]]:
                with self.assertRaises(ValueError):
                    check(bad)

    def test_all_seven_rules_and_costs_are_checked(self):
        header = ["LIB " + ",".join((*d4.pure_d4(), *mixed)) + "\n"
                  for _, mixed in d4.LIBRARIES_D4]
        rows = ["x 1 1 1 1 1 1 1\n", "rx 2 2 2 2 2 2 2\n", "sxx 3 3 3 3 3 3 3\n"]
        changed = header.copy()
        changed[2] = header[3]
        with redirect_stdout(io.StringIO()):
            profiles.verify_d4(io.StringIO("".join(header + rows)), 1)
            for bad in (changed + rows, header + rows[:-1], header + rows + rows,
                        header + rows[:2] + ["sxx 3 3 3 3 2 3 3\n"]):
                with self.assertRaises(ValueError):
                    profiles.verify_d4(io.StringIO("".join(bad)), 1)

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
