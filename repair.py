"""单独挖去原证明中一个来源的全部最大应用，比较三种候选名单的补全能力。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import branch
import carry
import citations
import lab
import pilot
from pilot import require
import reach
import search
import search_report as archive

ARMS = ("parent", "local", "growing")
MODULES = (*citations.MODULES, "Repair")
LEAVES = {"Eq.refl", "Iff.rfl", "True.intro"}


def inputs():
    rows, skip = reach.inputs()
    data = archive.raw("citations")
    require(lab.digest(lab.dump(data)) == carry.read("citations.json")["citations"], "直接引用记录更改")
    levels, _, owners, _ = citations.validate(data, rows, skip)
    original = {r["name"]: r for r in rows}
    pairs = {}
    for r in data["rows"]:
        old = original[r["name"]]
        for n in r["value"]:
            if levels[owners[n]] < old["round"]:
                pairs[r["name"], n] = (old, r["originalHash"], n in r["replaced"])
    pools = {i: reach.selection(rows, skip, i, "force")[0] for i in reach.ROUNDS}
    return pairs, pools


def collect(env, mathlib, pairs, pools):
    groups = reach.prepare(env, mathlib)
    roots = [n for group in groups for n in group]
    header = "import Search.Repair\n" + "".join(f"import {n}\n" for n in (*pilot.EXTERNAL, *roots))
    layers = "#[" + ", ".join(carry.names(g) for g in groups) + "]"
    data = []
    for i, past in pools.items():
        names = dict.fromkeys(n for (n, _), (old, _, _) in pairs.items() if old["round"] == i)
        args = dict(env, PROOFGARDEN_HISTORY=lab.dump([r["name"] for r in past]),
                    PROOFGARDEN_NAMES=lab.dump(list(names)))
        program = header + f"set_option maxHeartbeats 0 in\nrun_meta Search.Repair.replay {layers} {i}\n"
        events = pilot.records(pilot.invoke(args, "--stdin", source=program, timeout=3600))
        require(events["admitted"] == [{"name": r["name"], "outcome": r["growing"]} for r in past],
                "重建库与冻结历史不符")
        data.extend(events["repairs"])
    return data


def replay(mathlib=None):
    with tempfile.TemporaryDirectory(prefix="proofgarden-repair-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, MODULES)
        env = search.environment(build, mathlib)
        pilot.invoke(env, "Search/RepairChecks.lean")
        if mathlib:
            return collect(env, mathlib, *inputs())


def ranking(keys, signatures, stored):
    """直接比较键集合，独立于 Lean 的倒排索引。"""
    scores = {}
    for name, features in signatures["bank"].items():
        if common := keys.intersection(features):
            scores[name] = len(common)

    def order(name):
        return -scores[name], name

    local = sorted(scores, key=order)[:8]
    for name in stored:
        if common := keys.intersection(signatures["targets"][name]):
            scores[name] = len(common)
    return local, sorted(scores, key=order)[:8]


def check_site(site, expected, aliases, fixed):
    require(site["retrieved"] == expected, "补全检索名单与独立排序不符")
    probes, wave = site["probes"], site["wave"]
    require(type(probes) is int and 0 <= probes <= carry.LIMIT and type(wave) is int and 0 <= wave <= 3,
            "非法探测计数或深度")
    if not carry.solved(site):
        require((site["status"] == "budget" and probes == carry.LIMIT or
                 site["status"] == "exhausted" and probes < carry.LIMIT and wave == 3) and
                not {"trace", "used"}.intersection(site), "未解位置的停止条件或路径不符")
        return
    trace = site["trace"]
    require(isinstance(trace, list) and 1 <= len(trace) <= probes, "补全路径长度有误")
    available = {aliases.get(n, n) for n in expected} | fixed
    steps = 0
    for label in trace:
        local = label.startswith("@") and label[1:].removesuffix("*").isdigit()
        require(local or label in available, "补全路径出现菜单外的规则")
        if label not in LEAVES and (not local or label.endswith("*")):
            steps += 1
    require(steps <= wave, "补全路径超过该轮非直接步骤上限")
    used = {n for n in expected if n in aliases and aliases[n] in trace}
    require(sorted(used) == sorted(site["used"]), "别名和实际使用记录不一致")


def validate(data, pairs, pools, signatures):
    require([(r["name"], r["source"]) for r in data] == list(pairs), "引用对缺失、重复或次序错误")
    fixed = set(branch.fixed_menu()) | LEAVES
    for r, (old, digest, stored) in zip(data, pairs.values(), strict=True):
        aliases = reach.aliases(pools[old["round"]])
        require(type(r["originalHash"]) is int and r["originalHash"] == digest and
                stored == (r["source"] in aliases), "来源或原证明指纹有误")
        baseline = r["parent"]["sites"]
        require(baseline and all(len(r[a]["sites"]) == len(baseline) for a in ARMS), "补全位置数量有误")
        for j, s in enumerate(baseline):
            keys = set(s["keys"])
            require(type(s["args"]) is int and s["args"] >= 0 and type(s["goalHash"]) is int and
                    s["keys"] == sorted(keys), "补全位置标识或检索键有误")
            local, growing = ranking(keys, signatures, aliases)
            for a, expected in zip(ARMS, (old["base"]["retrieved"], local, growing), strict=True):
                site = r[a]["sites"][j]
                require(type(site["args"]) is int and type(site["goalHash"]) is int and
                        all(site[k] == s[k] for k in ("keys", "args", "goalHash")), "各组的孔不同")
                check_site(site, expected, aliases, fixed)
        for a in ARMS:
            arm = r[a]
            require(arm["complete"] is all(carry.solved(s) for s in arm["sites"]), "部分补全记成整对成功")
            require(all(type(arm[k]) is int for k in ("proofHash", "expandedHash")) and
                    (any(s.get("used") for s in arm["sites"]) or arm["proofHash"] == arm["expandedHash"]),
                    "补全证明摘要不完整或无别名时展开改变")


def summarize(rows, pools):
    result = {"pairs": len(rows), "targets": len({r["name"] for r, _ in rows}),
              "sites": sum(len(r["parent"]["sites"]) for r, _ in rows)}
    for a in ARMS:
        c = Counter()
        for r, stage in rows:
            stored = reach.aliases(pools[stage])
            c["complete"] += r[a]["complete"]
            for s in r[a]["sites"]:
                c["probes"] += s["probes"]
                c["solved"] += carry.solved(s)
                c["retrieved"] += bool(set(stored).intersection(s["retrieved"]))
                c["used"] += bool(s.get("used"))
                c["retrieved_source"] += r["source"] in s["retrieved"]
                c["used_source"] += r["source"] in s.get("used", [])
        result[a] = dict(c)
    for before, after in (("parent", "local"), ("local", "growing"), ("parent", "growing")):
        result[f"{before}_to_{after}"] = {
            "gained": sum(r[after]["complete"] and not r[before]["complete"] for r, _ in rows),
            "lost": sum(r[before]["complete"] and not r[after]["complete"] for r, _ in rows)}
    return result


def report(data):
    pairs, pools = inputs()
    validate(data, pairs, pools, archive.raw("carry-keys"))
    groups = {"all": [], "missed": [], "stored": []}
    for r, (old, _, stored) in zip(data, pairs.values(), strict=True):
        item = (r, old["round"])
        groups["all"].append(item)
        if not carry.solved(old["base"]):
            groups["missed"].append(item)
        if stored:
            groups["stored"].append(item)
    return {name: summarize(items, pools) for name, items in groups.items()}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--smoke", action="store_true", help="检查局部参数、共享应用和部分补全")
    mode.add_argument("--check", action="store_true", help="独立重建每个位置的检索名单和成败统计")
    mode.add_argument("--json", action="store_true", help="打印比较结果")
    mode.add_argument("--name", help="打印这道题的全部跨批引用与尝试路径")
    mode.add_argument("--recheck", type=Path, metavar="MATHLIB", help="重放并逐项比较全部补全")
    mode.add_argument("--run", type=Path, metavar="MATHLIB", help="生成新补全记录")
    args = cli.parse_args()
    if args.smoke:
        replay()
        print("[完成] 共享应用、开放变量、部分补全和入库事实")
        return
    data = replay(args.run) if args.run else archive.raw("repair")
    digest = lab.digest(lab.dump(data))
    results = report(data)
    if args.run:
        print(lab.dump({"data": data, "sha256": digest}), end="")
        return
    require(digest == carry.read("repair.json")["repair"], "补全记录摘要不符")
    if args.recheck:
        require(replay(args.recheck) == data, "重放的补全记录不同")
        print("[完成] 重建三组候选、补全原始证明并核对展开")
    elif args.check:
        print("[完成] 跨批引用对、补全位置、候选名单和结果")
    elif args.name:
        hits = [r for r in data if r["name"] == args.name]
        require(hits, "目标应有早期来源引用")
        print(json.dumps(hits, ensure_ascii=False, indent=2))
    elif args.json:
        print(lab.dump(results), end="")
    else:
        print("sample targets pairs sites arm completed_pairs solved_sites probes retrieved_source used_source")
        for name, group in results.items():
            for a in ARMS:
                c = group[a]
                print(name, group["targets"], group["pairs"], group["sites"], a, c["complete"], c["solved"],
                      c["probes"], c["retrieved_source"], c["used_source"])


if __name__ == "__main__":
    main()
