"""Relocation preserves historical identities without accepting edited bytes."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts import layout


class ScriptLayoutTests(unittest.TestCase):
    def test_registry_covers_physical_drivers_and_no_root_copies(self):
        all_drivers = set(layout.ROOT.glob("scripts/*/*.py"))
        self.assertEqual(set(layout.SCRIPTS.values()), all_drivers)
        self.assertFalse(list(layout.ROOT.glob("*.py")))
        self.assertEqual(len(layout.SCRIPTS), len(set(layout.SCRIPTS.values())))
        for name, path in layout.SCRIPTS.items():
            self.assertTrue(path.is_file())
            self.assertEqual(layout.legacy_path(name), path)
            self.assertEqual(layout.logical_name(path), name)
        with self.assertRaises(ValueError):
            layout.script_path("../lab")
        with self.assertRaises(ValueError):
            layout.legacy_path("../lab.py")

    def test_exact_relocation_hashes_and_edit_rejection(self):
        manifest = json.loads((layout.ROOT / "scripts/relocation-hashes.json").read_text())
        self.assertTrue(manifest["aliases"])
        for name, alias in manifest["aliases"].items():
            path = layout.script_path(name)
            self.assertEqual(layout.source_digest(path, legacy=False), alias["relocated_sha256"])
            self.assertEqual(layout.source_digest(path), alias["historical_sha256"])
            self.assertNotEqual(alias["relocated_sha256"], alias["historical_sha256"])
        # Simulate both a one-byte arbitrary edit and a newline byte change.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            p = root / "lab.py"
            (root / "scripts").mkdir()
            (root / "scripts/relocation-hashes.json").write_text(json.dumps(manifest))
            original = layout.script_path("lab").read_bytes()
            with patch.object(layout, "ROOT", root), patch.object(layout, "SCRIPTS", {"lab.py": p}):
                p.write_bytes(original)
                self.assertEqual(layout.source_digest(p), manifest["aliases"]["lab.py"]["historical_sha256"])
                for altered in (original + b"\n", original.replace(b"\n", b"\r\n")):
                    p.write_bytes(altered)
                    actual = hashlib.sha256(altered).hexdigest()
                    self.assertEqual(layout.source_digest(p), actual)
                    self.assertNotEqual(actual, manifest["aliases"]["lab.py"]["historical_sha256"])

    def test_unified_named_driver_from_outside_root(self):
        with tempfile.TemporaryDirectory() as directory:
            p = subprocess.run(["python3", str(layout.ROOT / "tools/research.py"),
                                "run", "search_report", "--help"], cwd=directory,
                               capture_output=True, text=True, timeout=30)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertIn("--check", p.stdout)
