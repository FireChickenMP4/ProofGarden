"""隔离重放仅使用固定源码前段，要求三个首选变量的增益完整、记录逐字段相同。"""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import case_isolate as check


class IsolationTests(unittest.TestCase):
    def test_only_pinned_prefix_is_compiled(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "Mathlib" / "Data" / "Part.lean"
            source.parent.mkdir(parents=True)
            head = "import A\nimport B\nnamespace Part\n"
            original = "theorem to_ofOption : True := by trivial\n"
            source.write_text(head + original, encoding="utf-8")
            pin = (3, check.lab.digest(head), "end Part")
            with patch.dict(check.PREFIXES, {check.PART: pin}):
                text = check.program(check.PART, check.prefix(root, check.PART), True)
                self.assertIn("import B\nsection PartialSource", text)
                self.assertIn("end Part\nend PartialSource", text)
                self.assertNotIn("import Mathlib.Data.Part", text)
                self.assertNotIn(original.strip(), text)
                source.write_text(head.replace("import B", "import C") + original, encoding="utf-8")
                with self.assertRaises(ValueError):
                    check.prefix(root, check.PART)

    def test_compare_complete_records(self):
        misses = {"status": "budget", "probes": 256}
        hit = {"status": "solved", "probes": 67, "proofHash": 42}
        rows = [{"name": n, "base": misses, "growing": {}, "children": [{}, {}],
                 "parent": hit, "local": hit, "reuse": {}, "round": 5, "root": "M"} for n in "xyz"]
        rows.append({"name": "early", "base": hit})
        actual = [{k: v for k, v in row.items() if k not in ("root", "round")} for row in rows[:3]]
        for item in actual:
            item.update(growing=misses, reuse=hit)
        check.compare(rows, actual)
        changed = deepcopy(actual)
        changed[2]["parent"] = dict(hit, proofHash=99)
        for invalid in (actual[:2], [actual[0], *actual[:2]], changed,
                        [dict(actual[0], reuse={}), *actual[1:]]):
            with self.assertRaises(ValueError):
                check.compare(rows, invalid)


if __name__ == "__main__":
    unittest.main()
