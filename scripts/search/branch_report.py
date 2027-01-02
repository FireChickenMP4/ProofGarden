"""核对子目标分叉记录，分别按精确路径和原题比较完整扫描与局部限额。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import branch
import carry
import lab
import pilot
from pilot import require
import reach
import search
import search_report as archive

COMPARISONS = ("full", "prefix")
CELLS = ("neither", "base_only", "stored_only", "both")


def measure(scan, limit=carry.LIMIT):
    """省略的拒绝项各花一次。独立的候选记录只在第一个成功处截取前缀。"""
    end = None
    extra = 0
    for m in scan["matches"]:
        # index 是之前的首次探测数，extra 是之前所有后续探测数。
        if carry.solved(m) and end is None:
            end = m["index"] + extra + m["probes"]
        extra += m["probes"] - 1
    return {"full": end is not None, "prefix": end is not None and end <= limit,
            "prefix_probes": min(limit, scan["probes"] if end is None else end)}


def cell(a, b):
    return CELLS[int(a) + 2 * int(b)]


def compare_reflexivity(row, node, past, counts):
    """事后按同一前缀配对，避免把总数相等误认成覆盖范围相同。"""
    direct = row["direct"]
    refl = next((m for m in node["base"]["matches"]
                 if m["index"] < len(direct) and direct[m["index"]] == "Eq.refl"), None)
    stored = node["stored"]["matches"]
    opposite = next((m for m in stored if past[m["index"]]["name"] == "Opposite.unop_op"), None)
    counts["refl"] += refl is not None
    counts["opposite"] += opposite is not None
    counts["refl_without_stored"] += refl is not None and not stored
    counts["stored_without_refl"] += bool(stored) and refl is None
    counts["stored_without_opposite"] += bool(stored) and opposite is None
    if refl is not None and opposite is not None:
        counts["both"] += 1
        counts["same_cost_and_no_new_goals"] += (refl["probes"] == opposite["probes"] and
                                                 refl["pending"] == opposite["pending"] == 0)


def summarize(entries):
    counts = {arm: Counter() for arm in branch.ARMS}
    paired = {k: {u: Counter(dict.fromkeys(CELLS, 0)) for u in ("paths", "targets")}
              for k in COMPARISONS}
    scope = Counter()
    reflexivity = Counter(both=0, same_cost_and_no_new_goals=0)
    parents, prefixes, initial = Counter(), Counter(), Counter()
    examples = {k: {c: [] for c in CELLS if c != "neither"} for k in COMPARISONS}
    for old, row, past in entries:
        nodes = row["nodes"]
        scope["targets"] += 1
        scope["with_path"] += bool(nodes)
        scope["paths"] += len(nodes)
        scope["visits"] += sum(1 + len(n["visits"]) for n in nodes)
        scope["base_search_probes"] += old["base"]["probes"]
        wins = {arm: set() for arm in branch.ARMS}
        for arm in branch.ARMS:
            counts[arm]["targets_matched"] += any(n[arm]["matches"] for n in nodes)
        for node in nodes:
            compare_reflexivity(row, node, past, reflexivity)
            measured = {arm: measure(node[arm]) for arm in branch.ARMS}
            for arm in branch.ARMS:
                totals = counts[arm]
                scan = node[arm]
                matches = scan["matches"]
                totals["choices"] += len(scan["decisions"])
                totals["full_probes"] += scan["probes"]
                totals["prefix_probes"] += measured[arm]["prefix_probes"]
                totals["paths_matched"] += bool(matches)
                totals["matches"] += len(matches)
                totals["matches_skipping_head"] += scan["decisions"].count("m")
                totals["no_new_goals"] += sum(m["pending"] == 0 for m in matches)
                totals["open_goal_matches"] += len(matches) * node["holes"]
                totals["queued_sibling_matches"] += len(matches) * (node["queue"] > 1)
                totals["all_solved_choices"] += sum(carry.solved(m) for m in matches)
                totals["budget_choices"] += sum(m["status"] == "budget" for m in matches)
                wins[arm].update(k for k in COMPARISONS if measured[arm][k])
            for k in COMPARISONS:
                paired[k]["paths"][cell(*(measured[a][k] for a in branch.ARMS))] += 1
            # 只比较同一状态下是否也有直接规则匹配。两条规则对未知量的赋值可能不同。
            direct = any(m["index"] < len(row["direct"]) for m in node["base"]["matches"])
            scope["paths_stored_without_direct"] += bool(node["stored"]["matches"]) and not direct
            for m in node["stored"]["matches"]:
                parent = past[m["index"]]
                parents[parent["name"]] += 1
                prefixes[" / ".join(node["path"])] += 1
                initial[" / ".join(parent["growing"]["trace"])] += 1
                scope["stored_matches_on_original_list"] += parent["name"] in old["growing"]["retrieved"]
        for k in COMPARISONS:
            label = cell(*(k in wins[arm] for arm in branch.ARMS))
            paired[k]["targets"][label] += 1
            if label != "neither":
                examples[k][label].append(row["name"])
    for table in paired.values():
        for unit in ("paths", "targets"):
            require(sum(table[unit].values()) == scope[unit], "分叉分母不匹配")
    return {"scope": scope, "arms": counts, "paired": paired, "witnesses": examples,
            "reflexivity": reflexivity,
            "stored_sources": parents, "stored_prefixes": prefixes, "source_proofs": initial}


def load(pins):
    rows, skip = reach.inputs()
    require(set(pins) == {f"branch-{i}" for i in reach.ROUNDS}, "分叉摘要不完整")
    batches = {}
    for i in reach.ROUNDS:
        past, targets = branch.selection(rows, skip, i)
        key = f"branch-{i}"
        data = archive.raw(key)
        require(lab.digest(lab.dump(data)) == pins[key], f"{key} 的记录摘要变化")
        branch.validate(data, past, targets)
        batches[i] = [(target, r, past) for target, r in zip(targets, data, strict=True)]
    return batches


def report(batches):
    result = {str(i): summarize(batch) for i, batch in batches.items()}
    result["total"] = summarize([item for batch in batches.values() for item in batch])
    return result


def inspect_item(batches, name):
    for batch in batches.values():
        for old, row, past in batch:
            if row["name"] == name:
                return {"previous": old, "record": row, "stored_order": [p["name"] for p in past]}
    raise ValueError("请输入第二至四批中基线未解的题名")


def replay_sample(batch):
    """每批保留所有命中题，并按原顺序取每条匹配过的旧证明第一次出现的题。"""
    seen, chosen = set(), []
    for old, row, _ in batch:
        parents = {m["index"] for n in row["nodes"] for m in n["stored"]["matches"]}
        success = any(carry.solved(m) for n in row["nodes"] for a in branch.ARMS for m in n[a]["matches"])
        if success or parents - seen:
            chosen.append((old, row))
        seen.update(parents)
    return chosen


def recheck(batches, mathlib):
    with tempfile.TemporaryDirectory(prefix="proofgarden-branches-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, branch.MODULES)
        env = search.environment(build, mathlib)
        groups = reach.prepare(env, mathlib)
        result = pilot.invoke(env, "Search/BranchExample.lean")
        for name in ("shifted", "notPrefix", "tailIndex"):
            require(f"'Search.BranchExample.{name}' does not depend on any axioms" in result,
                    "列表例子的公理依赖变化")
        print("[完成] 列表反例、通用证明和原题类型比对")
        for i, batch in batches.items():
            chosen = replay_sample(batch)
            for start in range(0, len(chosen), 32):
                targets, expected = zip(*chosen[start:start+32])
                data = branch.run(env, groups, i, batch[0][2], targets)
                require(data == list(expected), f"第 {i} 批分叉重验未能还原全部记录")
            print(f"[完成] 第 {i} 批重验 {len(chosen)} 道题，含两边全部命中题")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="核对摘要、历史、前缀、判定和费用")
    mode.add_argument("--json", action="store_true", help="打印完整汇总")
    mode.add_argument("--name", help="按题名显示记录及旧证明编号")
    mode.add_argument("--recheck", type=Path, metavar="MATHLIB", help="重验所有命中和逐来源匹配样本")
    args = cli.parse_args()
    batches = load(carry.read("branch.json"))
    if args.recheck:
        return recheck(batches, args.recheck)
    if args.name:
        print(json.dumps(inspect_item(batches, args.name), ensure_ascii=False, indent=2))
        return
    results = report(batches)
    if args.json:
        print(lab.dump(results), end="")
    elif args.check:
        c = results["total"]["scope"]
        print("[完成]", c["targets"], "道原题，", c["paths"], "个独立前缀和两组探测记录")
    else:
        print("round targets with_path paths base_matches stored_matches")
        for label, part in results.items():
            print(label, *(part["scope"][s] for s in ("targets", "with_path", "paths")),
                  *(part["arms"][a]["matches"] for a in branch.ARMS))
        print("comparison unit", *CELLS)
        for k in COMPARISONS:
            for unit, values in results["total"]["paired"][k].items():
                print(k, unit, *(values[c] for c in CELLS))
        print("matched_paths stored refl opposite stored_without_refl refl_without_stored")
        total = results["total"]
        print("all", total["arms"]["stored"]["paths_matched"],
              *(total["reflexivity"][k] for k in ("refl", "opposite", "stored_without_refl", "refl_without_stored")))


if __name__ == "__main__":
    main()
