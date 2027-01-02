"""追踪检索到的事实，并逐一检查所有已入库证明能否作为指定首步。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import carry
import lab
import pilot
from pilot import require
import premises
import search
import search_report as archive

MODES = ("observe", "force")
ROUNDS = (2, 3, 4)
COUNT = {2: (118, 453, 156), 3: (203, 158, 44), 4: (231, 80, 30)}
MODULES = ("Scope", "Engine", "Trial", "Layer", "Carry", "Reach")


def inputs():
    pins = carry.read("premises.json")
    premises.transfer(pins)
    skip = {name for meta in [carry.read("layer.json"), *carry.read("rounds.json")]
            for name, _ in meta["overlap"]}
    return archive.raw("carry"), skip


def selection(rows, skip, stage, mode):
    past = [r for r in rows if r["round"] < stage and r["name"] not in skip and carry.solved(r["growing"])]
    targets = [r for r in rows if r["round"] == stage]
    changed = [r for r in targets if r["base"]["retrieved"] != r["growing"]["retrieved"]]
    require((len(past), len(targets), len(changed)) == COUNT[stage], "入库名单或诊断范围改变")
    return past, changed if mode == "observe" else targets


def aliases(past):
    return {r["name"]: f"Search.Carried.{i}" for i, r in enumerate(past)}


def check_events(events, arm, names):
    """按探测前计数检查顺序。免费筛选可以和下一次收费尝试共用一个序号。"""
    ordered = [names.get(n, n) for n in arm["retrieved"]]
    menu = set(ordered)
    lower = 0
    matched = set()
    roots = []
    for event in events:
        before, kind = event["before"], event["kind"]
        path, pending = event["path"], event["pending"]
        require(event["name"] in menu and type(before) is int and lower <= before < carry.LIMIT and
                type(event["holes"]) is bool and isinstance(path, list) and len(path) <= before and
                all(isinstance(n, str) for n in path) and (path or not event["holes"]), "记录与菜单或路径不符")
        require(kind in ("screened", "rejected", "matched") and
                (type(pending) is int and pending >= 0 if kind == "matched" else pending is None),
                "合一事件不完整")
        lower = before + (kind != "screened")
        require(lower <= arm["probes"], "探测次数超过实际停止位置")
        if not path:
            roots.append(event["name"])
        if kind == "matched":
            matched.add((event["name"], tuple(path)))
    # 每个完整的有步数轮次都必须在根部依次看完检索名单。最后一轮可能截断。
    full = arm["wave"] if arm["status"] == "exhausted" else max(0, arm["wave"]-1)
    require(len(roots) >= full * len(ordered) and roots == (ordered * arm["wave"])[:len(roots)],
            "根部检索记录缺失或顺序有误")
    trace = arm.get("trace", [])
    for i, label in enumerate(trace):
        if label in menu:
            require((label, tuple(trace[:i])) in matched, "最终成功路径缺少合一事件")


def check_pair(pair, parent, alias):
    require(pair["parent"] == parent and type(pair["passesHead"]) is bool, "指定首步对象不符")
    n, wave = pair["probes"], pair["wave"]
    require(type(n) is int and 1 <= n <= carry.LIMIT and type(wave) is int and 1 <= wave <= 3,
            "指定首步计量不符")
    goals = pair["pending"]
    status = pair["status"]
    if goals is None:
        require(status == "rejected" and n == wave == 1, "根部合一失败必须只消耗一次")
    else:
        require(type(goals) is int and goals >= 0 and status in ("budget", "exhausted", "solved"),
                "根部合一结果不完整")
        if goals == 0:
            require(n == 1 and (status, wave) in (("solved", 1), ("exhausted", 3)),
                    "零个子目标时只能直接完成或留下数据孔")
        if not carry.solved(pair):
            require((status == "budget" and n == carry.LIMIT) or
                    (status == "exhausted" and wave == 3 and n < carry.LIMIT), "指定首步停止条件不符")
    if carry.solved(pair):
        path = pair["trace"]
        require(1 <= len(path) <= n and path[0] == alias and
                not any(label.startswith("Search.Carried.") for label in path[1:]) and
                all(type(pair[k]) is int for k in ("proofHash", "expandedHash")), "指定首步成功路径不符")
    else:
        require(not {"trace", "proofHash", "expandedHash"}.intersection(pair), "未解项含有证明记录")


def validate(data, past, targets, mode):
    names = aliases(past)
    require([item["name"] for item in data] == [r["name"] for r in targets], "诊断题名或顺序不符")
    for item, old in zip(data, targets, strict=True):
        if mode == "observe":
            for arm in ("base", "growing"):
                require(item[arm]["outcome"] == old[arm], "加入观察后搜索结果变化")
                check_events(item[arm]["events"], old[arm], names)
        else:
            require(item["base"] == old["base"]["retrieved"] and len(item["pairs"]) == len(names),
                    "指定根改变了子目标菜单或缺少候选")
            for pair, (name, alias) in zip(item["pairs"], names.items(), strict=True):
                check_pair(pair, name, alias)


def program(groups, stage, mode):
    imports = [*pilot.EXTERNAL, *(n for group in groups for n in group)]
    header = "import Search.Reach\n" + "".join(f"import {n}\n" for n in imports)
    batches = "#[" + ", ".join(carry.names(g) for g in groups) + "]"
    return (header + "set_option maxHeartbeats 0 in\n"
            f"run_meta Search.Reach.replay {batches} {stage} {str(mode == 'force').lower()}\n")


def run(env, groups, stage, mode, past, targets):
    args = dict(env, PROOFGARDEN_HISTORY=lab.dump([r["name"] for r in past]),
                PROOFGARDEN_NAMES=lab.dump([r["name"] for r in targets]))
    messages = pilot.records(pilot.invoke(args, "--stdin", source=program(groups, stage, mode),
                                          timeout=3 * 3600))
    expected = [{"name": r["name"], "outcome": r["growing"]} for r in past]
    require(messages["admitted"] == expected, "原始入库证明未能独立重建")
    rows = messages["observed" if mode == "observe" else "roots"]
    validate(rows, past, targets, mode)
    return rows


def prepare(env, mathlib):
    groups, boxes, manifest = carry.inventory(env, mathlib)
    require(manifest == carry.read("rounds.json") and
            lab.digest(lab.dump(boxes)) == carry.read("premises.json")["carry_split"] and
            carry.signature_keys(env, groups) == archive.raw("carry-keys"), "原始依赖与题单不匹配")
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--smoke", action="store_true", help="运行强制首步与观察器对照")
    choice.add_argument("--run", choices=MODES, help="复验原搜索事件或每个候选首步")
    parser.add_argument("--round", type=int, choices=ROUNDS)
    parser.add_argument("--mathlib", type=Path)
    args = parser.parse_args()
    if bool(args.run) != bool(args.round) or bool(args.run) != bool(args.mathlib):
        parser.error("--run、--round 和 --mathlib 需要一起指定")
    with tempfile.TemporaryDirectory(prefix="proofgarden-reach-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, MODULES)
        env = search.environment(build, args.mathlib)
        if args.smoke:
            pilot.invoke(env, "Search/ReachChecks.lean")
            print("[完成] 观察器、指定首步、预算边界、候选隔离与证明展开")
            return
        rows, skip = inputs()
        groups = prepare(env, args.mathlib)
        past, targets = selection(rows, skip, args.round, args.run)
        data = run(env, groups, args.round, args.run, past, targets)
        print(lab.dump({"round": args.round, "mode": args.run, "rows": data,
                        "sha256": lab.digest(lab.dump(data))}), end="")


if __name__ == "__main__":
    main()
