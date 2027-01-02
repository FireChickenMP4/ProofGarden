"""The public archive manifest must fail closed on accidental corruption."""
import hashlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import research


class ArchiveManifestTests(unittest.TestCase):
    def test_detects_changed_bytes_and_unsafe_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            artifact = root / "record.json"
            manifest = root / "manifest"
            artifact.write_bytes(b'{"result": 1}\n')
            digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
            row = f"{digest}  record.json\n"
            with patch.object(research, "ROOT", root), patch.object(research, "MANIFEST", manifest):
                manifest.write_text(row)
                research.verify_files()
                artifact.write_bytes(b'{"result": 2}\n')
                with self.assertRaisesRegex(ValueError, "Archived evidence changed"):
                    research.verify_files()
                artifact.write_bytes(b'{"result": 1}\n')
                manifest.write_text(row + row)
                with self.assertRaisesRegex(ValueError, "repeated archive path"):
                    research.verify_files()
                manifest.write_text(f"{digest}  ../record.json\n")
                with self.assertRaisesRegex(ValueError, "Invalid or repeated"):
                    research.verify_files()
                manifest.write_text("")
                with self.assertRaisesRegex(ValueError, "Empty manifest"):
                    research.verify_files()
