"""在官方 Lean 4.12.0 题面上复验受限搜索，先固定依赖隔离后的题单。"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import tempfile

import lab
import pilot
from pilot import invoke, records, require


HERE = lab.ROOT / "Search"
PREFIX = "ProofGarden/search/v1/"
PILOT_SIZE = 256


def environment(build, mathlib=None):
    paths = [build]
    if mathlib:
        src = mathlib.resolve(strict=True)
        require((src / "lean-toolchain").read_bytes() == (lab.ROOT / "lean-toolchain").read_bytes(),
                "Mathlib 工具链版本不符")
        paths += [src / ".lake/build/lib", *sorted(src.glob(".lake/packages/*/.lake/build/lib"))]
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))


def compile_modules(build, modules):
    env = environment(build)
    version = invoke(env, "--version")
    require("version 4.12.0," in version and "dc2533473114" in version, "需要官方 Lean 4.12.0")
    for group, names in (("Pilot", ("Terms", "Rules", "Learn", "Bench")), ("Search", modules)):
        (build / group).mkdir()
        for name in names:
            invoke(env, "-o", str(build / group / f"{name}.olean"), f"{group}/{name}.lean")


def source(module, roots, action):
    imports = "" if roots == pilot.HELD else "".join(f"import {n}\n" for n in roots)
    names = "#[" + ", ".join("`" + name for name in roots) + "]"
    return (f"import Search.{module}\n{imports}set_option maxHeartbeats 0 in\n"
            f"run_meta {action} {names}\n")


def partition(data, roots):
    holdout = roots == pilot.HELD
    rows = data["eligible"]
    excluded = sorted(data["excluded"])
    names = [name for _, name in rows] + excluded
    require(len(names) == len(set(names)) == (3005 if holdout else 1745), "题目缺失或重复")
    require(data["bank"] == 2644, "训练库规模不符")
    require(set(r for r, _ in rows) == set(roots), "题目分组发生变化")
    signatures = sorted(data["signatures"])
    require([sig[0] for sig in signatures] == sorted(name for _, name in rows), "题目签名不完整")
    ordered = sorted(rows, key=lambda x: (lab.digest(PREFIX + x[1]), x[1]))
    parts = ({"pilot": ordered[:PILOT_SIZE], "confirm": ordered[PILOT_SIZE:]} if holdout
             else {"mathlib": ordered})
    snapshot = {
        "bank": data["bank"], "excluded": excluded,
        "signatures": lab.digest(lab.dump(signatures)),
        "selection": lab.digest(lab.dump(pilot.selection())),
        "parts": {key: {"count": len(box), "groups": dict(Counter(r for r, _ in box)),
                        "sha256": lab.digest(lab.dump(box))} for key, box in parts.items()},
    }
    return parts, snapshot


def split(env, mathlib):
    roots = pilot.EXTERNAL if mathlib else pilot.HELD
    output = invoke(env, "--stdin", source=source("Scope", roots, "Search.manifest"))
    rows, = records(output)["split"]
    parts, snapshot = partition(rows, roots)
    expected = json.loads((HERE / "split.json").read_text(encoding="utf-8"))
    require(snapshot == expected["mathlib" if mathlib else "core"], "题单或引理名单与冻结记录不符")
    return parts


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib", type=Path, help="使用已构建的 Mathlib v4.12.0 六个模块")
    cli.add_argument("--split", action="store_true", help="打印按实际运行顺序排列的题单")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="proofgarden-search-") as tmp:
        build = Path(tmp)
        compile_modules(build, ("Scope",))
        parts = split(environment(build, args.mathlib), args.mathlib)
        if args.split:
            print(lab.dump(parts), end="")
        else:
            for key, box in parts.items():
                print("[完成]", key, len(box), lab.digest(lab.dump(box)))


if __name__ == "__main__":
    main()
