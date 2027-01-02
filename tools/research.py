#!/usr/bin/env python3
"""Stable entry point for the public research snapshot; no model API needed."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import layout

MANIFEST = ROOT / "tools" / "archived-evidence.sha256"
ARCHIVE = (
    ("search_report.py", "--check"), ("premises.py", "--check"),
    ("reach_report.py", "--check"), ("branch_report.py", "--check"),
    ("citations.py", "--check"), ("repair.py", "--check"),
    ("case_report.py", "--check"),
)


def verify_files() -> None:
    checked = set()
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        rel = Path(name)
        if rel.is_absolute() or ".." in rel.parts or rel in checked:
            raise ValueError(f"Invalid or repeated archive path: {name}")
        checked.add(rel)
        actual = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"Archived evidence changed: {name}")
    if not checked:
        raise ValueError("Empty manifest")
    print(f"Verified SHA-256 of {len(checked)} archived files.", flush=True)


def run(*args: str) -> None:
    print("+", " ".join(args), flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def python(*args: str) -> None:
    layout.activate()
    run(sys.executable, str(layout.script_path(args[0])), *args[1:])


def archive() -> None:
    verify_files()
    for command in ARCHIVE:
        python(*command)
    verify_files()


def require_lean() -> None:
    # The legacy drivers prefer this existing adjacent toolchain when present.
    local = ROOT.parents[1] / "work" / "lean-4.12.0-linux" / "bin"
    if (local / "lean").is_file():
        os.environ["PATH"] = str(local) + os.pathsep + os.environ.get("PATH", "")
    try:
        version = subprocess.check_output(("lean", "--version"), cwd=ROOT, text=True)
    except FileNotFoundError as exc:
        raise SystemExit("Lean 4.12.0 is missing from PATH; see docs/reproduce.md.") from exc
    if "version 4.12.0," not in version:
        raise ValueError(f"Expected Lean 4.12.0, got {version.strip()}")
    print(version.strip(), flush=True)


def smoke() -> None:
    require_lean()
    verify_files()
    run("lake", "build")
    python("profiles.py")
    run("lake", "env", "lean", "Play/Profiles.lean")
    python("search.py", "--smoke")
    python("cases.py", "--smoke")
    verify_files()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("archive", "smoke", "regular", "full", "run", "list"),
                        help="archived checks, small Lean checks, existing CI, or expensive historical replay")
    parser.add_argument("args", nargs=argparse.REMAINDER, help="with run: script name and arguments")
    opts = parser.parse_args()
    mode = opts.mode
    if mode == "list":
        for group, names in layout.GROUPS.items():
            print(group + ": " + names)
    elif mode == "run":
        if not opts.args:
            parser.error("run requires a script name; use list to browse")
        python(*opts.args)
    elif opts.args:
        parser.error("only run accepts additional arguments")
    elif mode == "archive":
        archive()
    elif mode == "smoke":
        smoke()
    else:
        require_lean()
        verify_files()
        python("check.py", *(("--full",) if mode == "full" else ()))
        verify_files()


if __name__ == "__main__":
    main()
