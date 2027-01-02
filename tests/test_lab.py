import argparse
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.layout import activate
activate()
import lab
import measure


class LabTest(unittest.TestCase):
    def test_measurement_rejects_other_lean_build(self):
        with patch.object(lab, "execute", return_value="Lean (version 4.12.0, other build)"):
            with self.assertRaisesRegex(ValueError, "Lean"):
                measure.check_version({"meta": {"lean": "Lean (version 4.12.0, release)"}})

    def test_mid_build_edit_aborts(self):
        args = argparse.Namespace(budget=64, verify=False, fresh=False, export=None)
        fingerprints = iter([{"code": "old"}, {"code": "new"}])
        with patch.object(lab, "inputs", side_effect=lambda: next(fingerprints)), \
                patch.object(lab, "execute", return_value="Lean (version 4.12.0, test)"), \
                patch.object(lab, "audit_story", side_effect=AssertionError("已读入潜在旧构建")):
            with self.assertRaisesRegex(ValueError, "变动"):
                lab.run(args)

    def test_bad_checkpoint_is_rebuilt(self):
        data = [lab.cases()[0]]
        with tempfile.TemporaryDirectory(dir=lab.ROOT / ".lake") as tmp:
            directory = Path(tmp)
            first, _ = lab.run_group(directory, "A", data, 64)
            self.assertEqual(lab.run_group(directory, "A", data, 64)[1], "断点")
            path = directory / "A.json"
            broken = json.loads(path.read_text(encoding="utf-8"))
            broken["rows"][0]["events"] = [None]
            path.write_text(lab.dump(broken), encoding="utf-8")
            self.assertEqual(lab.run_group(directory, "A", data, 64), (first, "实跑"))

    def test_excluded_imports(self):
        for group, banned in (("A", "Facts"), ("B", "Chain"), ("B", "Repeat"),
                              ("noChain", "Chain"), ("noRepeat", "Repeat")):
            self.assertNotIn("Reuse." + banned, lab.imports(group))

    def test_out_of_pool_dependency_is_rejected(self):
        data = [lab.cases()[0]]
        rows = lab.lean(lab.experiment("C", data, 64))
        with self.assertRaises(ValueError):
            lab.validate("B", data, 64, rows)


if __name__ == "__main__":
    unittest.main()
