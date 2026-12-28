"""在官方 Lean 4.12.0 题面上复验受限搜索，先固定依赖隔离后的题单。"""
import argparse
from collections import Counter
import hashlib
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


def source(module, roots, action, *, prior=()):
    imports = "" if roots == pilot.HELD else "".join(f"import {n}\n" for n in (*prior, *roots))
    names = "#[" + ", ".join("`" + name for name in roots) + "]"
    return (f"import Search.{module}\n{imports}set_option maxHeartbeats 0 in\n"
            f"run_meta {action} {names}\n")


def partition(data, roots, *, layer=False):
    holdout = roots == pilot.HELD
    rows = data["eligible"]
    excluded = sorted(data["excluded"])
    names = [name for _, name in rows] + excluded
    require(rows and len(names) == len(set(names)), "题目缺失或重复")
    if not layer:
        require(len(names) == (3005 if holdout else 1745), "旧题单分母发生变化")
    require(data["bank"] == 2644, "训练库规模不符")
    groups = {r for r, _ in rows}
    require(groups <= set(roots) and (layer or groups == set(roots)), "题目分组发生变化")
    signatures = sorted(data["signatures"])
    require([sig[0] for sig in signatures] == sorted(name for _, name in rows), "题目签名不完整")
    ordered = sorted(rows, key=lambda x: (lab.digest(PREFIX + x[1]), x[1]))
    parts = ({"pilot": ordered[:PILOT_SIZE], "confirm": ordered[PILOT_SIZE:]} if holdout
             else {"layer" if layer else "mathlib": ordered})
    snapshot = {
        "bank": data["bank"], "excluded": excluded,
        "signatures": lab.digest(lab.dump(signatures)),
        "selection": lab.digest(lab.dump(pilot.selection())),
        "parts": {key: {"count": len(box), "groups": dict(Counter(r for r, _ in box)),
                        "sha256": lab.digest(lab.dump(box))} for key, box in parts.items()},
    }
    if layer:
        for root in roots:
            snapshot["parts"]["layer"]["groups"].setdefault(root, 0)
    return parts, snapshot


def split(env, mathlib):
    roots = pilot.EXTERNAL if mathlib else pilot.HELD
    output = invoke(env, "--stdin", source=source("Scope", roots, "Search.manifest"))
    rows, = records(output)["split"]
    parts, snapshot = partition(rows, roots)
    expected = json.loads((HERE / "split.json").read_text(encoding="utf-8"))
    require(snapshot == expected["mathlib" if mathlib else "core"], "题单或引理名单与冻结记录不符")
    return parts


def next_modules(prior, edges):
    """只前进一层。先冻结旧闭包，再统一比较每个文件的直接依赖。"""
    seen = set(prior)
    modules = []
    for path, imports in edges:
        name = path.removesuffix(".lean").replace("/", ".")
        if name not in seen and set(imports) <= seen:
            modules.append(name)
    return tuple(sorted(modules))


def module_inventory(env, mathlib):
    paths = sorted(p.relative_to(mathlib).as_posix() for p in (mathlib / "Mathlib/Data").rglob("*.lean"))
    args = dict(env, PROOFGARDEN_MATHLIB=str(mathlib.resolve()), PROOFGARDEN_HEADERS=json.dumps(paths))
    first = source("Layer", pilot.EXTERNAL, "Search.Layer.inventory")
    inventory, = records(invoke(args, "--stdin", source=first))["inventory"]
    prior, edges = sorted(inventory["prior"]), inventory["edges"]
    require([p for p, _ in edges] == paths and set(pilot.EXTERNAL) <= set(prior), "模块清单不完整")
    return prior, edges


def layer_snapshot(env, mathlib):
    prior, edges = module_inventory(env, mathlib)
    layer = next_modules(prior, edges)
    require(len(layer) == len(set(layer)) == 47, "新模块数量发生变化")
    old = "#[" + ", ".join("`" + name for name in pilot.EXTERNAL) + "]"
    program = source("Layer", layer, "Search.Layer.manifest " + old, prior=pilot.EXTERNAL)
    result = records(invoke(env, "--stdin", source=program))
    rows, = result["split"]
    repeats, = result["overlap"]
    parts, snapshot = partition(rows, layer, layer=True)
    snapshot.update(modules=layer, prior=lab.digest(lab.dump(prior)),
                    imports=lab.digest(lab.dump(edges)), overlap=repeats)
    return parts, snapshot


def layer_split(env, mathlib):
    parts, snapshot = layer_snapshot(env, mathlib)
    expected = json.loads((HERE / "layer.json").read_text(encoding="utf-8"))
    require(lab.dump(snapshot) == lab.dump(expected), "新模块、导入关系或签名与冻结记录不符")
    return parts, snapshot["modules"]


ARMS = ("base", "support", "frequency", "supportLast", "frequencyLast")
BUDGETS = (64, 256, 1024)


def validate(rows, expected, budget=BUDGETS[-1]):
    require([(x["root"], x["name"]) for x in rows] == [tuple(x) for x in expected],
            "题单和结果的题号、顺序或分组不一致")
    for row in rows:
        bank = row["retrieved"]
        require(len(bank) == len(set(bank)) <= 8 and row["name"] not in bank, "检索名单异常")
        for arm in ARMS:
            r = row[arm]
            cost = r["stats"]
            probes, extra, matched = (cost[k] for k in ("probes", "helperProbes", "helperMatches"))
            require(all(type(x) is int for x in (probes, extra, matched, r["wave"])) and
                    0 <= matched <= extra <= probes <= budget and 0 <= r["wave"] <= 3,
                    "预算或引理计数异常")
            require(arm != "base" or extra == 0, "基线调用了新引理")
            if r["status"] == "solved":
                require(probes >= len(r["trace"]) > 0, "缺少成功路径")
                label = arm.removesuffix("Last")
                calls = {x for x in r["trace"] if x.startswith("Search.Learned.")}
                require(all(type(x) is int and 0 <= x < 8 for x in r["helpers"]) and
                        len(r["helpers"]) == len(calls) <= matched and
                        calls == {f"Search.Learned.{label}.{i}" for i in r["helpers"]},
                        "证明与搜索路径中的引理不一致")
                require(r["helpers"] or r["proofHash"] == r["expandedHash"], "展开前后不一致")
            else:
                require(r["status"] == ("budget" if probes == budget else "exhausted") and
                        (r["status"] == "budget" or r["wave"] == 3) and
                        not {"trace", "proofHash", "expandedHash", "helpers"}.intersection(r),
                        "未成功记录的终止条件有误")


def solved(row, arm, budget):
    r = row[arm]
    return r["status"] == "solved" and r["stats"]["probes"] <= budget


def summary(rows):
    result = {}
    for budget in BUDGETS:
        base = {r["name"] for r in rows if solved(r, "base", budget)}
        report = {}
        for arm in ARMS:
            hits = {r["name"] for r in rows if solved(r, arm, budget)}
            used = {r["name"] for r in rows if r["name"] in hits and r[arm]["helpers"]}
            report[arm] = {
                "solved": len(hits), "shared": len(hits & base), "using": len(used),
                "gained": sorted(hits - base), "lost": sorted(base - hits),
                "gained_without_helper": sorted(hits - base - used),
                "probes": sum(min(r[arm]["stats"]["probes"], budget) for r in rows),
            }
        result[str(budget)] = report
    return result


def standalone(env):
    witness = invoke(env, "Search/BitVec.lean")
    for n in ("BitVec.zero_shiftLeft", "Search.direct"):
        require(f"'{n}' depends on axioms: [propext]" in witness, "位向量例子的公理审计发生变化")


def smoke(env):
    invoke(env, "Search/Isolation.lean")
    invoke(env, "Search/Prefix.lean")
    invoke(env, "Search/LocalChecks.lean")
    standalone(env)
    rows = records(invoke(env, "Search/Checks.lean"))["trial"]
    names = ["chain", "reverse", "both", "point", "premise", "implication", "joint"]
    validate(rows, [("Checks", "Search.Checks." + n) for n in names] + [("Checks", "Checks.Unprovable")])
    require(all(solved(r, arm, 1024) for arm in ARMS for r in rows[:-1]), "应当能证明对照题")
    require(not any(solved(rows[-1], arm, 1024) for arm in ARMS), "负对照意外成功")
    require(rows[0]["support"]["helpers"] == [0] and rows[1]["frequency"]["helpers"] == [1]
            and rows[2]["support"]["helpers"] == [4], "已知组合没有生效")
    require(summary(rows)["64"]["frequency"]["gained"] and summary(rows)["64"]["frequency"]["lost"],
            "无法同时检测新增与损失")
    print("[完成] 隔离、回溯、切换预算定理、预算边界、双重内核检查与负对照")


def witness(env):
    split(env, None)
    standalone(env)
    events = records(invoke(env, "Search/Witness.lean"))["witness"]
    expected = {
        ("base", False): ("exhausted", 1536),
        ("one", False): ("solved", 44), ("one", True): ("solved", 248),
        ("others", False): ("budget", 16384), ("others", True): ("budget", 16384),
        ("support", False): ("solved", 648), ("support", True): ("solved", 952),
    }
    observed = {(e["arm"], e["last"]): (e["result"]["status"], e["result"]["stats"]["probes"])
                for e in events}
    require(len(events) == len(expected) and observed == expected, "位向量单题消融结果变化")
    hits = [e["result"] for e in events if e["result"]["status"] == "solved"]
    require(len({r["expanded"] for r in hits}) == 1, "展开后的证明显示不同")
    labels = {"base": "基线", "one": "仅第八条", "others": "仅前七条", "support": "八条齐全"}
    outcomes = {"solved": "成功", "budget": "到达预算", "exhausted": "路径穷尽"}
    print("BitVec.zero_shiftLeft   Lean 默认透明度   上限 16,384 次")
    for (arm, last), (status, count) in observed.items():
        order = "后置" if last else "前置" if arm != "base" else "无组合"
        print(labels[arm], order, count, outcomes[status])
    print("[完成] 四条成功路径均通过内核复核，展开结果如下")
    print(hits[0]["expanded"])


def search_batch(env, batch, external=False, explain=False, unfold=False, budget=BUDGETS[-1],
                 *, try_locals=False, layer=()):
    roots = layer or (pilot.EXTERNAL if external else pilot.HELD)
    require(type(budget) is int and budget > 0, "预算必须为正整数")
    args = dict(env, PROOFGARDEN_NAMES=json.dumps([n for _, n in batch], ensure_ascii=False),
                PROOFGARDEN_EXPLAIN="1" if explain else "0")
    action = f"Search.trial {'true' if unfold else 'false'} {budget}"
    if try_locals:
        action += " (tryLocals := true)"
    if layer:
        action += " (exactModules := true)"
    program = source("Trial", roots, action, prior=pilot.EXTERNAL if layer else ())
    log = invoke(args, "--stdin", source=program)
    rows = records(log)["trial"]
    validate(rows, batch, budget)
    return rows


def dependency_digest(env, part, layer):
    """题面不变时，已导入的定义仍可能改变合一结果。按实际载入的模块核对依赖。"""
    imports = (*pilot.EXTERNAL, *layer) if part in ("mathlib", "layer") else ()
    program = "import Search.Trial\n" + "".join(f"import {m}\n" for m in imports)
    program += """
run_meta do
  let modules := (← Lean.getEnv).header.moduleNames
  let files ← modules.mapM fun n => do
    return (n.toString, (← Lean.findOLean n).toString)
  Pilot.emit "imports" (Lean.toJson files)
"""
    files, = records(invoke(env, "--stdin", source=program))["imports"]
    require(files and len(files) == len({n for n, _ in files}), "断点依赖清单异常")
    digests = {}
    for name, path in files:
        if name.startswith(("Search.", "Pilot.")):
            continue  # 临时目录内重建的本项目模块由源码指纹覆盖。
        state = hashlib.sha256()
        with (lab.ROOT / path).open("rb") as source_file:
            for chunk in iter(lambda: source_file.read(1 << 20), b""):
                state.update(chunk)
        digests[name] = state.hexdigest()
    return lab.digest(lab.dump(digests))


def run_key(env, part, box, unfold, try_locals, layer=()):
    files = [lab.ROOT / name for name in ("lab.py", "pilot.py", "search.py", "lean-toolchain",
                                         "Pilot/selection.json", "Search/split.json", "Search/layer.json")]
    for directory in (pilot.PILOT, HERE):
        files.extend(sorted(directory.glob("*.lean")))
    sources = {str(p.relative_to(lab.ROOT)): lab.digest(p.read_text(encoding="utf-8")) for p in files}
    deps = dependency_digest(env, part, layer)
    return lab.digest(lab.dump([invoke(env, "--version"), sources, deps, part, box, unfold, try_locals]))


def checked_batch(directory, key, batch, run):
    """只在整批通过审计后落盘，恢复时同时核对输入和输出。"""
    if directory is None:
        return run()
    stamp = lab.digest(lab.dump([key, batch]))
    path = directory / key / (stamp + ".json")
    if path.exists():
        item = json.loads(path.read_text(encoding="utf-8"))
        rows = item["rows"]
        require(item["sha256"] == lab.digest(lab.dump([stamp, rows])), "搜索断点损坏")
        validate(rows, batch)
        return rows
    rows = run()
    validate(rows, batch)
    lab.atomic(path, lab.dump({"rows": rows, "sha256": lab.digest(lab.dump([stamp, rows]))}))
    return rows


def experiment(env, part, box, emit_json, unfold=False, *, try_locals=False, layer=(), checkpoint=None):
    rows = []
    key = run_key(env, part, box, unfold, try_locals, layer) if checkpoint is not None else None
    # 默认透明度下，展开定义的单题成本较高。缩小批次以便在同一时限内重放。
    stride = 16 if unfold else 48 if part in ("mathlib", "layer") else 64
    for i in range(0, len(box), stride):
        batch = box[i:i+stride]
        rows.extend(checked_batch(checkpoint, key, batch, lambda: search_batch(
            env, batch, part == "mathlib", unfold=unfold, try_locals=try_locals, layer=layer)))
        if not emit_json:
            print(f"[完成] {len(rows)} / {len(box)}", flush=True)
    validate(rows, box)
    totals = summary(rows)
    digest = lab.digest(lab.dump(rows))
    mode = "default" if unfold else "reducible"
    if emit_json:
        result = {"part": part, "mode": mode, "rows": rows, "summary": totals, "sha256": digest}
        if try_locals:
            result["tryLocals"] = True
        print(lab.dump(result), end="")
        return
    print(part, mode, *(["open"] if try_locals else []), digest)
    print("budget arm solved shared gained lost used")
    for budget, stats in totals.items():
        for arm, r in stats.items():
            print(budget, arm, r["solved"], r["shared"], len(r["gained"]), len(r["lost"]), r["using"])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    corpus = cli.add_mutually_exclusive_group()
    corpus.add_argument("--mathlib", type=Path, help="使用已构建的 Mathlib v4.12.0 六个模块")
    corpus.add_argument("--layer", type=Path, help="使用同一版本的 Mathlib 下一层模块")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--split", action="store_true", help="打印按实际运行顺序排列的题单")
    mode.add_argument("--smoke", action="store_true", help="仅运行小型对照与隔离测试")
    mode.add_argument("--witness", action="store_true", help="重放位向量单题消融与预算边界")
    mode.add_argument("--run", choices=("pilot", "confirm", "mathlib", "layer"), help="搜索冻结题单")
    mode.add_argument("--explain", metavar="NAME", help="重放一道题并显示各组证明")
    cli.add_argument("--unfold", action="store_true", help="使用 Lean 默认透明度重放追加实验")
    cli.add_argument("--try-locals", action="store_true", help="尝试所有原样使用的局部假设")
    cli.add_argument("--budget", type=int, help="指定单题复验的正整数预算，需搭配 --explain")
    cli.add_argument("--json", action="store_true", help="输出完整搜索结果，需搭配 --run")
    cli.add_argument("--checkpoint", type=Path, help="在可信目录保存和恢复整批结果，需搭配 --run")
    args = cli.parse_args()
    if (args.json or args.checkpoint) and not args.run:
        cli.error("--json 和 --checkpoint 需搭配 --run")
    if args.budget is not None and (not args.explain or args.budget <= 0):
        cli.error("--budget 需与 --explain 一起使用，且必须为正整数")
    if (args.unfold or args.try_locals) and not (args.run or args.explain):
        cli.error("--unfold 和 --try-locals 需搭配 --run 或 --explain")
    if args.run and ((args.run == "mathlib") != bool(args.mathlib) or
                     (args.run == "layer") != bool(args.layer)):
        cli.error("--run mathlib 需搭配 --mathlib，--run layer 需搭配 --layer")
    if (args.smoke or args.witness) and (args.mathlib or args.layer):
        cli.error("--smoke 和 --witness 只使用 Lean 发行版")
    with tempfile.TemporaryDirectory(prefix="proofgarden-search-") as tmp:
        build = Path(tmp)
        needs_engine = args.smoke or args.witness or args.run or args.explain
        modules = ("Scope", "Engine", "Trial") if needs_engine else ("Scope",)
        if args.layer or args.smoke:
            modules = ("Scope", "Engine", "Trial", "Layer")
        compile_modules(build, modules)
        env = environment(build, args.mathlib or args.layer)
        if args.smoke:
            return smoke(env)
        if args.witness:
            return witness(env)
        layer = ()
        if args.layer:
            parts, layer = layer_split(env, args.layer)
        else:
            parts = split(env, args.mathlib)
        if args.run:
            experiment(env, args.run, parts[args.run], args.json, args.unfold,
                       try_locals=args.try_locals, layer=layer, checkpoint=args.checkpoint)
        elif args.explain:
            box = [x for group in parts.values() for x in group if x[1] == args.explain]
            require(len(box) == 1, "题目不在可用题单中")
            budget = args.budget or BUDGETS[-1]
            row, = search_batch(env, box, bool(args.mathlib), True, args.unfold, budget,
                                try_locals=args.try_locals, layer=layer)
            row.update(mode="default" if args.unfold else "reducible", budget=budget)
            if args.try_locals:
                row["tryLocals"] = True
            print(json.dumps(row, ensure_ascii=False, indent=2))
        elif args.split:
            print(lab.dump(parts), end="")
        else:
            for key, box in parts.items():
                print("[完成]", key, len(box), lab.digest(lab.dump(box)))


if __name__ == "__main__":
    main()
