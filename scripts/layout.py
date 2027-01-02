"""Resolve relocated scripts without changing historical evidence identities.

Historical records name Python files at the old repository root. An identity
alias is valid only for the exact, audited relocation-only source bytes. An
unregistered edit receives its actual SHA-256 and fails historical comparison.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
EXHIBITS = ROOT / "archive" / "exhibits"
GROUPS = {
    "core": "lab compose profiles",
    "experiments": "transfer forge controls census measure arena arena_filter arena_compare arena_report arena_time boundary boundary_report planned minimum",
    "search": "pilot search search_report carry premises reach reach_report branch branch_report citations repair cases case_fit case_frontier case_isolate case_report",
    "analysis": "distribution_d4 envelope horizon limit_cost ninth_rule_d3 ninth_thresholds phase_limit small_suite switch_shift",
    "verification": "check reader",
}
SCRIPTS = {name + ".py": ROOT / "scripts" / group / (name + ".py")
           for group, names in GROUPS.items() for name in names.split()}


def activate() -> None:
    """Expose historical flat module names only to this process's trusted drivers."""
    paths = [str(ROOT), str(ROOT / "scripts")] + [str(ROOT / "scripts" / group) for group in GROUPS]
    sys.path[:0] = [path for path in paths if path not in sys.path]
    current = os.environ.get("PYTHONPATH", "").split(os.pathsep)
    os.environ["PYTHONPATH"] = os.pathsep.join(paths + [p for p in current if p and p not in paths])


def script_path(name: str) -> Path:
    name = name if name.endswith(".py") else name + ".py"
    if name not in SCRIPTS:
        raise ValueError(f"Unknown research script: {name}")
    return SCRIPTS[name]


def legacy_path(name: str) -> Path:
    """Resolve a recorded old logical input path (not arbitrary caller input)."""
    p = Path(name)
    if p.is_absolute() or ".." in p.parts:
        raise ValueError(f"Invalid historical input path: {name}")
    if name in SCRIPTS:
        return SCRIPTS[name]
    return ROOT / p


def logical_name(p: Path) -> str:
    for name, path in SCRIPTS.items():
        if path == p:
            return name
    return p.relative_to(ROOT).as_posix()


def source_digest(p: Path, *, legacy: bool = True) -> str:
    actual = hashlib.sha256(p.read_bytes()).hexdigest()
    if not legacy:
        return actual
    name = logical_name(p)
    manifest = json.loads((ROOT / "scripts" / "relocation-hashes.json").read_text(encoding="utf-8"))
    alias = manifest["aliases"].get(name)
    if alias and actual == alias["relocated_sha256"]:
        return alias["historical_sha256"]
    return actual


def fingerprint(paths, *, legacy: bool = True) -> dict[str, str]:
    return {logical_name(p) if legacy else p.relative_to(ROOT).as_posix():
            source_digest(p, legacy=legacy) for p in paths}
