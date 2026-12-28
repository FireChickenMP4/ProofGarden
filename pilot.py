"""在已检查的 Lean 证明上学习两组引理，复核每次折叠和完整留出集。"""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

import lab


ROOT = lab.ROOT
PILOT = ROOT / "Pilot"
ARMS = ("support", "frequency")
METRICS = ("calls", "tree", "dag")
TRAIN = ("Init.Data.Nat", "Init.Data.List")
HELD = ("Init.Data.Int", "Init.Data.Fin", "Init.Data.Array", "Init.Data.Option",
        "Init.Data.BitVec", "Std.Data.DHashMap", "Std.Data.HashMap", "Std.Data.HashSet")
EXTERNAL = ("Mathlib.Logic.Basic", "Mathlib.Order.Basic", "Mathlib.Data.Set.Basic",
            "Mathlib.Data.List.Basic", "Mathlib.Data.Option.Basic", "Mathlib.Data.Fin.Basic")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def records(output):
    events = defaultdict(list)
    for line in output.splitlines():
        if not line.strip():
            continue
        require(line.startswith("PILOT "), f"意外输出 {line[:300]}")
        _, event, payload = line.split(" ", 2)
        events[event].append(json.loads(payload))
    return events


def selection():
    data = json.loads((PILOT / "selection.json").read_text(encoding="utf-8"))
    for arm in ARMS:
        require(len(set(map(lab.dump, data[arm]))) == len(data[arm]) == 8, "每组需要八个不同组合")
    return data


def add_sizes(sizes):
    sizes = list(sizes)
    return {key: sum(s[key] for s in sizes) for key in METRICS}


def aggregate(rows):
    base = add_sizes(row["base"] for row in rows)
    out = {"targets": len(rows), "paired": sum(row["paired"] for row in rows), "base": base}
    for arm in ARMS:
        parts = [r[arm] for r in rows]
        after = add_sizes(p["size"] for p in parts)
        saves = [(r["base"]["calls"] - r[arm]["size"]["calls"], r["name"]) for r in rows]
        out[arm] = {
            "matched": sum(p["raw"] > 0 for p in parts),
            "changed": sum(any(p["uses"]) for p in parts),
            "uses": list(map(sum, zip(*(p["uses"] for p in parts), strict=True))),
            "saved": {k: base[k] - after[k] for k in METRICS},
            "larger_dag": sum(r[arm]["size"]["dag"] > r["base"]["dag"] for r in rows),
            "largest": max(saves) if max(saves)[0] > 0 else None,
        }
    return out


def summarize(events, roots):
    frozen = selection()
    rows = events["row"]
    require(tuple(x["root"] for x in events["family"]) == roots, "语料分组发生变化")
    require(len({r["name"] for r in rows}) == len(rows), "重复定理")
    require({r["root"] for r in rows} == set(roots), "缺少或多出语料分组")
    result = {"all": aggregate(rows), "families": {}}
    for group in events["family"]:
        name = group["root"]
        part = [r for r in rows if r["root"] == name]
        require(0 < len(part) == group["targets"] <= group["total"], f"{name} 分母不一致")
        result["families"][name] = {"total": group["total"], **aggregate(part)}
    for arm in ARMS:
        rules = [x for x in events["helper"] if x["arm"] == arm]
        require([r["pair"] for r in rules] == frozen[arm], f"{arm} 引理顺序变化")
        require(all(set(r["axioms"]) <= lab.AXIOMS for r in rules), "超出公理范围")
        require(all(len(r[arm]["uses"]) == len(rules) for r in rows), "引理计数缺失")
        total = result["all"][arm]
        # 旧定理的类型不变，额外成本只需付一次。新声明的类型也计入表达式大小。
        cost = add_sizes(r[k] for r in rules for k in ("type", "body"))
        total["library"] = cost
        total["net"] = {k: total["saved"][k] - cost[k] for k in METRICS}
    # 事后敏感性检查。两组同时移除频次组节省最多的同一道题，仍计足建库成本。
    largest = result["all"]["frequency"]["largest"]
    if largest:
        target = next(r for r in rows if r["name"] == largest[1])
        result["omit_one"] = {"name": target["name"], **{
            arm: result["all"][arm]["net"]["calls"] - target["base"]["calls"]
            + target[arm]["size"]["calls"] for arm in ARMS}}
    return result


def fingerprint(events):
    # 逐个定理、候选、筛选前分母和辅助引理都要相同，排除机器相关的时间。
    return lab.digest(lab.dump({k: v for k, v in events.items() if k != "timing"}))


def invoke(env, *args, source=None, timeout=600):
    lean = str(lab.LOCAL / "lean") if (lab.LOCAL / "lean").is_file() else "lean"
    run = subprocess.run([lean, "-t", "0", *args], cwd=ROOT, env=env, input=source,
                         capture_output=True, encoding="utf-8", timeout=timeout)
    if run.returncode or run.stderr or "warning:" in run.stdout:
        # Lean 可能先报告编译错误，再打印已经缓冲的逐题记录。
        lines = [s for s in run.stdout.splitlines() if not s.startswith("PILOT ")]
        message = "\n".join([*lines, run.stderr]).strip()
        raise RuntimeError(message[:2500] or f"Lean 运行异常，退出码 {run.returncode}")
    return run.stdout


def experiment(build, mode, mathlib=None, rename=False):
    env = dict(os.environ, LEAN_PATH=str(build), PILOT_RENAME="1" if rename else "0")
    version = invoke(env, "--version").strip()
    require("version 4.12.0," in version and "dc2533473114" in version, "需要官方 Lean 4.12.0")
    (build / "Pilot").mkdir()
    for module in ("Terms", "Rules", "Learn", "Bench"):
        invoke(env, "-o", str(build / "Pilot" / f"{module}.olean"), f"Pilot/{module}.lean")
    if mode == "example":
        print(invoke(env, "Pilot/Example.lean"), end="")
        return
    if mode == "smoke":
        print(invoke(env, "Pilot/Checks.lean"), end="")
        return
    start = time.monotonic()
    training = records(invoke(env, "--stdin", source="""import Pilot.Learn
set_option maxHeartbeats 0 in
run_meta do
  let _ ← Pilot.learn
"""))
    elapsed = time.monotonic() - start
    require(tuple(r["root"] for r in training["train"]) == TRAIN, "训练分组发生变化")
    require(training["selection"] == [selection()], "重新学习的两份名单与冻结版本不一致")
    checked = json.loads((PILOT / "replay.json").read_text(encoding="utf-8"))
    require(fingerprint(training) == checked["train"], "训练记录与存档不一致")
    if mode == "train":
        print(json.dumps(training, ensure_ascii=False, indent=2))
        return
    if mathlib:
        path = mathlib.resolve(strict=True)
        require((path / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
                "Mathlib 工具链版本不符")
        libs = [path / ".lake/build/lib", *sorted(path.glob(".lake/packages/*/.lake/build/lib"))]
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libs]))
        events = records(invoke(env, "Pilot/Mathlib.lean"))
        roots = EXTERNAL
    else:
        events = records(invoke(env, "--stdin", source=f"""import Pilot.Bench
set_option maxHeartbeats 0 in
run_meta Pilot.evaluate {str(rename).lower()}
"""))
        roots = HELD
    result = summarize(events, roots)
    key = ("mathlib" if mathlib else "core") + ("_rename" if rename else "")
    require(fingerprint(events) == checked[key], "逐题结果与存档不一致")
    if mode == "json":
        print(lab.dump({"trial": key, "summary": result, "train": training, "evaluation": events,
                        "train_seconds": elapsed, "lean": version}), end="")
        return
    print(f"[完成] {key} 冻结名单和逐题结果一致，训练用时 {elapsed:.2f} s")
    print("module                       targets   pairs   support   frequency")
    for name, data in [*result["families"].items(), ("all", result["all"])]:
        print(f"{name:28} {data['targets']:7} {data['paired']:7} {data['support']['changed']:9}"
              f" {data['frequency']['changed']:11}")
    for arm in ARMS:
        print(arm, "计入新引理后净减少", result["all"][arm]["net"])
    seconds = [sum(t["kernelNs"][i] for t in events["timing"]) / 1e9 for i in range(3)]
    print("移除频次组贡献最大的同一题后", result.get("omit_one"))
    print("本次声明检查秒数（原始、support、frequency）", [round(n, 3) for n in seconds])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_mutually_exclusive_group()
    for name, help_text in (("example", "展开一个真实证明的折叠过程"), ("smoke", "运行小型回归"),
                            ("train", "仅学习并核对名单"), ("json", "输出逐题结果和本次耗时")):
        modes.add_argument("--" + name, action="store_const", dest="mode", const=name, help=help_text)
    cli.add_argument("--mathlib", type=Path, help="用已构建的 Mathlib v4.12.0 做外部测试")
    cli.add_argument("--rename", action="store_true", help="附加实验，允许还原时绑定变量改名")
    args = cli.parse_args()
    if (args.mathlib or args.rename) and args.mode not in (None, "json"):
        cli.error("--mathlib 和 --rename 仅适用于完整复验")
    with tempfile.TemporaryDirectory(prefix="proofgarden-") as folder:
        experiment(Path(folder), args.mode, args.mathlib, args.rename)


if __name__ == "__main__":
    main()
