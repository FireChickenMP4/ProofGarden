"""逐层复用前一批已核验的证明，分别跟踪一次迁移和多次迁移。"""
import argparse
import json
import os
from pathlib import Path
import tempfile

import lab
import pilot
from pilot import invoke, records, require
import search

HERE = search.HERE
ARMS = ("base", "seed", "growing")
LIMIT = 256


def read(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def layers(prior, edges):
    seen = set(prior)
    groups = []
    while group := search.next_modules(seen, edges):
        groups.append(group)
        seen.update(group)
    return groups


def names(group):
    return "#[" + ", ".join("`" + n for n in group) + "]"


def program(groups, run=False, *, hits_only=False):
    imports = [*pilot.EXTERNAL, *(n for group in groups for n in group)]
    header = "import Search.Carry\n" + "".join(f"import {n}\n" for n in imports)
    batches = "#[" + ", ".join(names(g) for g in groups) + "]"
    replay = " (hitsOnly := true)" if hits_only else ""
    return (header + "set_option maxHeartbeats 0 in\n"
            f"run_meta Search.Carry.rounds {names(pilot.EXTERNAL)} {batches} {str(run).lower()}{replay}\n")


def inventory(env, mathlib):
    prior, edges = search.module_inventory(env, mathlib)
    first = read("layer.json")
    require(lab.digest(lab.dump(prior)) == first["prior"] and
            lab.digest(lab.dump(edges)) == first["imports"], "导入关系与第一批不同")
    groups = layers(prior, edges)
    require([len(g) for g in groups] == [47, 14, 2, 1], "模块分层有变化")
    result = records(invoke(env, "--stdin", source=program(groups)))
    manifest, boxes = [], []
    for i, (group, data, overlaps) in enumerate(zip(groups, result["split"], result["overlap"], strict=True)):
        _, snapshot = search.partition(data, group, layer=True)
        snapshot.update(modules=list(group), overlap=overlaps)
        if i == 0:
            require(dict(snapshot, prior=first["prior"], imports=first["imports"]) == first,
                    "首批题面与筛选实验不一致")
        else:
            manifest.append(snapshot)
        skip = {a for a, _ in overlaps} if i else set()
        boxes.append([p for p in data["eligible"] if p[1] not in skip])
    return groups, boxes, manifest


def signature_keys(env, groups):
    roots = tuple(n for group in groups for n in group)
    src = search.source("Carry", roots, "Search.Carry.emitKeys", prior=pilot.EXTERNAL)
    data, = records(invoke(env, "--stdin", source=src))["roles"]
    result = {}
    for role in ("bank", "targets"):
        entries = data[role]
        index = {name: sorted(keys) for name, keys in entries}
        require(len(index) == len(entries), "重复的检索签名")
        result[role] = index
    return result


def solved(row):
    return row["status"] == "solved"


def validate(rows, boxes, duplicates):
    expected = [(i, r, n) for i, box in enumerate(boxes, 1) for r, n in box]
    require([(r["round"], r["root"], r["name"]) for r in rows] == expected, "题目或顺序不匹配")
    all_names = {n for _, _, n in expected}
    require(len(rows) == len(all_names), "重复题名")
    promoted, aliases = {}, {}
    for r in rows:
        i = r["round"]
        base = set(r["base"]["retrieved"])
        require(not base & all_names, "基线含有后续题目")
        if i == 1:
            require(r["base"] == r["seed"], "第一批库应相同")
        if i <= 2:
            require(r["seed"] == r["growing"], "前两批的两种累积方式应相同")
        for arm in ARMS:
            a = r[arm]
            fetched = set(a["retrieved"])
            require(len(fetched) == len(a["retrieved"]) <= 8, "检索名单无效")
            for n in fetched - base:
                require(arm != "base" and n in promoted and promoted[n] < i and
                        (arm != "seed" or promoted[n] == 1), "借用了未开放的事实")
            cost = a["probes"]
            require(type(cost) is int and 0 <= cost <= LIMIT and type(a["wave"]) is int and
                    0 <= a["wave"] <= 3, "尝试次数或深度无效")
            if solved(a):
                used = set(a["used"])
                require(all(n not in all_names and n not in duplicates for n in a["trace"]),
                        "搜索路径直接引用了原题名")
                calls = {n for n in a["trace"] if n.startswith("Search.Carried.")}
                require(calls <= aliases.keys() and {aliases[n] for n in calls} == used and
                        len(used) == len(a["used"]) and used <= fetched-base,
                        "证明使用记录与检索不符")
                require(cost >= len(a["trace"]) >= 1 and
                        all(type(a[k]) is int for k in ("proofHash", "expandedHash")), "成功路径缺失")
                require(used or a["proofHash"] == a["expandedHash"], "未复用时展开不一致")
            else:
                require(a["status"] == ("budget" if cost == LIMIT else "exhausted") and
                        (cost == LIMIT or a["wave"] == 3) and
                        not {"used", "trace", "proofHash", "expandedHash"}.intersection(a), "失败记录不完整")
        if solved(r["growing"]) and r["name"] not in duplicates:
            aliases[f"Search.Carried.{len(promoted)}"] = r["name"]
            promoted[r["name"]] = i
    return aliases


def summary(rows):
    """从每份成功证明实际引用的父节点追到第一批。计数按目标去重。"""
    by_name = {r["name"]: r for r in rows}

    def chain(n, strict=False):
        r = by_name[n]
        if r["round"] == 1:
            return [n]
        if strict and solved(r["base"]):
            return []
        # 同一证明可以兼用第一批和中间批次的引理，取首次命中的父节点会漏掉长链。
        paths = (chain(parent, strict) for parent in r["growing"].get("used", []))
        path = max(paths, key=len, default=[])
        return path + [n] if path else []

    result = {}
    for i in sorted({r["round"] for r in rows}):
        batch = [r for r in rows if r["round"] == i]
        base = {r["name"] for r in batch if solved(r["base"])}
        entry = {"count": len(batch)}
        for arm in ARMS:
            hits = {r["name"] for r in batch if solved(r[arm])}
            used = {r["name"] for r in batch if r[arm].get("used")}
            entry[arm] = {
                "solved": len(hits), "probes": sum(r[arm]["probes"] for r in batch),
                "changed": sum(r[arm]["retrieved"] != r["base"]["retrieved"] for r in batch),
                "used": len(used), "gained": sorted(hits-base), "lost": sorted(base-hits),
                "gained_using": sorted(used-base),
            }
        candidates = [n for n in entry["growing"]["gained"] if i >= 3 and not solved(by_name[n]["seed"])]
        for key, strict in (("chains", False), ("strict_chains", True)):
            entry[key] = [p for n in candidates if len(p := chain(n, strict)) >= 3]
        result[str(i)] = entry
    return result


def run(env, groups, boxes, manifest, example):
    skipped = {n for m in [read("layer.json"), *manifest] for n, _ in m["overlap"]}
    command = program(groups, True)
    # 同一 Lean 进程保留四批已核验证明。独立限时只决定何时中断整次重放。
    out = invoke(dict(env, PROOFGARDEN_DEMO=example or ""), "--stdin", source=command, timeout=3 * 3600)
    rows = records(out)["carry"]
    aliases = validate(rows, boxes, skipped)
    if example:
        matches = [r for r in rows if r["name"] == example]
        require(len(matches) == 1, "题目不在保留名单中")
        r = matches[0]
        calls = {n for a in ARMS for n in r[a].get("trace", []) if n in aliases}
        r["parents"] = {n: aliases[n] for n in sorted(calls)}
        print(json.dumps(r, ensure_ascii=False, indent=2))
    else:
        print(lab.dump({"rows": rows, "summary": summary(rows), "sha256": lab.digest(lab.dump(rows))}), end="")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--smoke", action="store_true", help="运行合成的四阶段对照")
    mode.add_argument("--split", action="store_true", help="输出各批实际题单")
    mode.add_argument("--run", action="store_true", help="从头求证所有批次，输出 JSON")
    mode.add_argument("--explain", metavar="NAME", help="从头求证并显示指定题目的证明")
    cli.add_argument("--mathlib", type=Path, help="已构建所需各模块的 Mathlib v4.12.0 根目录")
    args = cli.parse_args()
    if args.smoke == bool(args.mathlib):
        cli.error("仅 --smoke 不需要 Mathlib。其余模式须指定 --mathlib")
    with tempfile.TemporaryDirectory(prefix="proofgarden-carry-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, ("Scope", "Engine", "Trial", "Layer", "Carry"))
        env = search.environment(build, args.mathlib)
        if args.smoke:
            invoke(env, "Search/CarryChecks.lean")
            print("[完成] 四阶段合成对照、父证明展开、宇宙层级替换与越界拒绝")
            return
        groups, boxes, manifest = inventory(env, args.mathlib)
        require(manifest == read("rounds.json"), "各批题面与冻结清单不符")
        if args.split:
            print(lab.dump(boxes), end="")
        else:
            run(env, groups, boxes, manifest, args.explain)


if __name__ == "__main__":
    main()
