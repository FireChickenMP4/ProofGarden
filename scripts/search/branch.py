"""在基线没有完成的题上，比较同一子目标处的原菜单与此前入库的证明。"""
import argparse
import json
from pathlib import Path
import tempfile

import carry
import lab
from scripts import layout
import pilot
from pilot import require
import reach
import search

MODULES = (*reach.MODULES, "Branch")
MISSES = {2: 368, 3: 130, 4: 55}
ARMS = ("base", "stored")


def selection(rows, skip, stage):
    past, targets = reach.selection(rows, skip, stage, "force")
    misses = [r for r in targets if not carry.solved(r["base"])]
    require(len(misses) == MISSES[stage], "基线未解题单改变")
    return past, misses


def run(env, groups, stage, past, targets):
    imports = [*pilot.EXTERNAL, *(n for group in groups for n in group)]
    header = "import Search.Branch\n" + "".join(f"import {n}\n" for n in imports)
    batches = "#[" + ", ".join(carry.names(g) for g in groups) + "]"
    program = (header + "set_option maxHeartbeats 0 in\n"
               f"run_meta Search.Branch.replay {batches} {stage}\n")
    args = dict(env, PROOFGARDEN_HISTORY=lab.dump([r["name"] for r in past]),
                PROOFGARDEN_NAMES=lab.dump([r["name"] for r in targets]))
    events = pilot.records(pilot.invoke(args, "--stdin", source=program, timeout=4 * 3600))
    expected = [{"name": r["name"], "outcome": r["growing"]} for r in past]
    require(events["admitted"] == expected, "入库历史重建不符")
    data = events["branches"]
    require([(r["name"], r["outcome"]) for r in data] == [(r["name"], r["base"]) for r in targets],
            "分叉改变了原始搜索或题单")
    return data


def fixed_menu():
    """从固定规则和训练阶段保存的组合重建基线后缀。"""
    fixed = ["Eq.symm", "congrArg", "congr", "congrFun", "Eq.trans", "of_eq_true", "eq_self",
             "And.intro", "Or.inl", "Or.inr", "Iff.intro", "propext", "False.elim"]
    pairs = pilot.selection()
    for item in pairs["support"] + pairs["frequency"]:
        for name in (item["outer"], item["inner"]):
            if name not in fixed:
                fixed.append(name)
    return fixed


def base_menu(retrieved, direct, steps):
    suffix = retrieved + fixed_menu()
    require(direct[-3:] == ["Eq.refl", "Iff.rfl", "True.intro"] and steps[-len(suffix):] == suffix,
            "基线固定菜单或检索顺序改变")
    local = direct[:-3]
    require(all(n.startswith("@") and n[1:].isdigit() for n in local) and
            local == sorted(set(local), key=lambda n: int(n[1:])), "直接假设编号错误")
    functions = steps[:-len(suffix)]
    require(functions == [n+"*" for n in local if n+"*" in functions], "局部函数顺序错误")
    require(len(set(direct + steps)) == len(direct + steps), "菜单标签重复")
    return direct + steps


def check_scan(scan, menu, path, direct, queue, *, stored):
    marks = scan["decisions"]
    require(isinstance(marks, str) and len(marks) == len(menu) and set(marks) <= set("XxMm"),
            "每个候选都应有一个匹配判定")
    matches = scan["matches"]
    expected = [i for i, code in enumerate(marks) if code in "Mm"]
    require([m["index"] for m in matches] == expected, "匹配详情与判定顺序不符")
    probes = len(menu) - len(matches)
    for m in matches:
        n, pending, idx = m["probes"], m["pending"], m["index"]
        require(type(idx) is int and type(n) is int and 1 <= n <= carry.LIMIT and
                type(pending) is int and pending >= 0, "分支费用或目标数无效")
        probes += n
        if queue == 1 and pending == 0:
            require(n == 1, "最后一个目标没有新增子目标时只应消耗一次探测")
        if carry.solved(m):
            trace = m["trace"]
            require(trace[:len(path)+1] == path + [menu[idx]] and
                    len(trace) - len(path) <= n and all(s in direct for s in trace[len(path)+1:]),
                    "没有使用指定规则或后续增加了非直接步骤")
            require(all(type(m[k]) is int for k in ("proofHash", "expandedHash")) and
                    (stored or m["proofHash"] == m["expandedHash"]), "证明摘要不符")
        else:
            require(m["status"] == ("budget" if n == carry.LIMIT else "exhausted") and
                    not {"trace", "proofHash", "expandedHash"}.intersection(m), "失败的分支记录有误")
    require(type(scan["probes"]) is int and probes == scan["probes"], "分支费用总数不符")


def validate(data, past, targets):
    aliases = list(reach.aliases(past).values())
    require([r["name"] for r in data] == [r["name"] for r in targets], "分叉题单或顺序变化")
    for row, old in zip(data, targets, strict=True):
        base = old["base"]
        require(not carry.solved(base) and row["outcome"] == base, "分叉改变了原始结果")
        direct, steps = row["direct"], row["steps"]
        if not row["nodes"]:
            require(direct == steps == [], "无分叉时应省略菜单")
            continue
        menu = base_menu(base["retrieved"], direct, steps)
        paths, times = set(), {}
        visits = {}
        previous = 0
        for node in row["nodes"]:
            path = node["path"]
            require(path and path[0] in steps and all(label in menu for label in path) and
                    tuple(path) not in paths, "非法前缀或重复分叉")
            paths.add(tuple(path))
            depth = sum(label in steps for label in path)
            require(type(node["queue"]) is int and node["queue"] > 0 and type(node["holes"]) is bool,
                    "没有活目标或未知量标志")
            require(type(node["before"]) is int and previous < node["before"], "首次分叉顺序错误")
            previous = node["before"]
            last_wave, last_probe = 0, 0
            first = [node[k] for k in ("wave", "slots", "before")]
            for wave, slots, before in [first, *node["visits"]]:
                require(all(type(n) is int for n in (wave, slots, before)) and
                        last_wave < wave <= base["wave"] and wave - depth == slots >= 1 and
                        last_probe < before < carry.LIMIT and len(path) <= before <= base["probes"] and
                        before not in times, "访问位置、步数或计量不符")
                last_wave, last_probe = wave, before
                times[before] = wave
                # 子节点有可用步数和探测预算时，沿途每个非根前缀都必须在本轮更早出现。
                if len(path) > 1:
                    parent = visits.get((wave, tuple(path[:-1])))
                    require(parent is not None and parent < before, "本轮缺少更早的父节点")
                visits[wave, tuple(path)] = before
            check_scan(node["base"], menu, path, direct, node["queue"], stored=False)
            check_scan(node["stored"], aliases, path, direct, node["queue"], stored=True)
        require([times[t] for t in sorted(times)] == sorted(times.values()), "搜索轮次出现倒序")


def demo(env):
    output = pilot.records(pilot.invoke(env, "Search/BranchChecks.lean"))["branchExample"]
    example, = output
    point, = [node for node in example["row"]["nodes"] if node["path"] == ["Search.BranchChecks.Edge.compose"]]
    choices = point["stored"]["matches"]
    require([m["index"] for m in choices] == list(range(len(example["labels"]))) and
            all(m["probes"] == 2 for m in choices), "示例应在第二次探测时结束")
    records = [dict(m, source=name) for m, name in zip(choices, example["labels"], strict=True)]
    return "const branchExample = " + json.dumps(records, sort_keys=True, ensure_ascii=False, indent=2) + ";\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--smoke", action="store_true", help="检查共享变量、兄弟目标、费用及状态隔离")
    mode.add_argument("--run", action="store_true", help="重建原题单并逐个分叉")
    parser.add_argument("--round", type=int, choices=reach.ROUNDS)
    parser.add_argument("--mathlib", type=Path)
    args = parser.parse_args()
    if args.run != bool(args.round) or args.run != bool(args.mathlib):
        parser.error("--run、--round 和 --mathlib 需要一起指定")
    with tempfile.TemporaryDirectory(prefix="proofgarden-branch-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, MODULES)
        env = search.environment(build, args.mathlib)
        if args.smoke:
            require((layout.EXHIBITS / "docs/branch-demo.js").read_text(encoding="utf-8") == demo(env),
                    "页面例子与 Lean 分叉记录不同")
            print("[完成] 同一节点的两份菜单、完整兄弟目标、共享变量、预算与状态恢复")
            return
        groups = reach.prepare(env, args.mathlib)
        past, targets = selection(*reach.inputs(), args.round)
        data = []
        for start in range(0, len(targets), 32):
            data.extend(run(env, groups, args.round, past, targets[start:start+32]))
        validate(data, past, targets)
        print(lab.dump({"round": args.round, "rows": data, "sha256": lab.digest(lab.dump(data))}), end="")


if __name__ == "__main__":
    main()
