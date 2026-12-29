"""从题面选择一次分类讨论，核对共享预算、原始基线和每个闭合分支。"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import tempfile

import branch
import carry
import case_frontier
import lab
import pilot
from pilot import require
import reach
import search
import search_report as archive

MODULES = (*case_frontier.MODULES, "Cases", "CaseTrial", "CaseFit")
SPLIT = ("parent", "local", "reuse")
COHORTS = ("development", "evaluation")
CONSTRUCTORS = {"List": ("nil", "cons"), "Option": ("none", "some"), "Nat": ("zero", "succ"),
                "Bool": ("false", "true"), "Prod": ("mk",), "Sum": ("inl", "inr"),
                "Subtype": ("mk",), "And": ("intro",), "Or": ("inl", "inr"), "Exists": ("intro",)}
LEAVES = ["Eq.refl", "Iff.rfl", "True.intro"]


def histories(rows, skip):
    return {stage: [r for r in rows if r["round"] < stage and r["name"] not in skip
                    and carry.solved(r["growing"])] for stage in (2, 3, 4, 5)}


def run(env, groups, stage, past, targets, *, last=False):
    header = "import Search.CaseTrial\n"
    imports = [*pilot.EXTERNAL, *(n for group in groups for n in group)]
    header += "".join(f"import {n}\n" for n in imports)
    batches = "#[" + ", ".join(carry.names(g) for g in groups) + "]"
    arg = " true" if last else ""
    source = header + f"set_option maxHeartbeats 0 in\nrun_meta Search.Cases.replay {batches} {stage}{arg}\n"
    args = dict(env, PROOFGARDEN_HISTORY=lab.dump([r["name"] for r in past]),
                PROOFGARDEN_NAMES=lab.dump([n for _, n in targets]))
    events = pilot.records(pilot.invoke(args, "--stdin", source=source, timeout=4*3600))
    require(events["admitted"] == [{"name": r["name"], "outcome": r["growing"]} for r in past],
            "历史证明未能按原样重建")
    data = events["cases"]
    require([r["name"] for r in data] == [n for _, n in targets], "拆题搜索题单或顺序改变")
    if last:
        return [r for r in data if "pivots" in r]
    return [dict(r, root=root, round=stage) for r, (root, _) in zip(data, targets, strict=True)]


def collect(env, mathlib, cohort, *, last=False):
    rows, skip = reach.inputs()
    pools = histories(rows, skip)
    if cohort == "evaluation":
        groups, keep, manifest = case_frontier.inventory(env, mathlib)
        require(manifest == carry.read("frontier.json"), "固定的新题单不一致")
        return run(env, groups, 5, pools[5], keep, last=last)
    require(cohort == "development", "未知题组")
    groups = reach.prepare(env, mathlib)
    data = []
    for stage in reach.ROUNDS:
        targets = [(r["root"], r["name"]) for r in rows if r["round"] == stage]
        data.extend(run(env, groups, stage, pools[stage], targets, last=last))
    return data


def compile_checks(build, mathlib=None):
    search.compile_modules(build, MODULES)
    env = search.environment(build, mathlib)
    pilot.invoke(env, "Search/CaseChecks.lean")
    pilot.invoke(env, "Search/CaseFitChecks.lean")
    return env


def index_for(signatures, names):
    index = defaultdict(list)
    for n, keys in signatures["bank"].items():
        for key in keys:
            index[key].append(n)
    for n in names:
        for key in signatures["targets"][n]:
            index[key].append(n)
    return index


def rank(index, keys, aliases):
    require(isinstance(keys, list) and keys == sorted(set(keys)), "检索键遗漏排序或有重复")
    scores = Counter(n for key in keys for n in index.get(key, ()))
    ranked = sorted(scores, key=lambda n: (-scores[n], n))
    return [n for n in ranked if n not in aliases][:8], ranked[:8]


def proof(row, used):
    require(row["used"] == sorted(used), "别名和实际使用的旧证明不一致")
    require(all(type(row[k]) is int for k in ("proofHash", "expandedHash")) and
            (used or row["proofHash"] == row["expandedHash"]), "证明摘要或展开不符")


def check_search(row, expected, aliases, fixed, budget=256, child=None, *, prefix=False):
    child_search = child is not None
    if prefix:
        require("retrieved" not in row, "共享前缀不能另行检索")
    else:
        require(row["retrieved"] == expected, "检索名单与独立排序不符")
    if child_search:
        require(type(row["budget"]) is int and row["budget"] == budget, "分支额度不符")
    cap = 2 if child_search else 3
    cost, wave = row["probes"], row["wave"]
    require(type(cost) is int and 0 <= cost <= budget and type(wave) is int and 0 <= wave <= cap,
            "探测计数或步数越界")
    if not carry.solved(row):
        require((row["status"] == "budget" if cost == budget else
                 row["status"] == "exhausted" and wave == cap) and
                not {"proofHash", "expandedHash", "used", "trace"}.intersection(row),
                "未解搜索的停止原因或证明记录有误")
        return
    trace = row["trace"]
    require(isinstance(trace, list) and 0 < len(trace) <= cost, "成功路径与计数不符")
    choices = {aliases.get(n, n) for n in expected}
    labels = choices | set(fixed) | set(LEAVES)
    if child_search:
        labels.update(child["direct"] + child["functions"])
    steps = 0
    for n in trace:
        require(n in labels or (not child_search and re.fullmatch(r"@[0-9]+\*?", n)),
                "搜索路径调用了候选名单以外的事实")
        if n not in LEAVES and (not n.startswith("@") or n.endswith("*")):
            steps += 1
    require(steps == wave, "非直接步骤数不符")
    proof(row, {n for n, alias in aliases.items() if alias in trace})


def check_prefix(row):
    early, base = row["prefix"], row["base"]
    if base["probes"] < 64 or (carry.solved(base) and base["probes"] == 64):
        require(early == {k: v for k, v in base.items() if k != "retrieved"}, "早停改变基线结果")
    else:
        require(early["probes"] == 64 and early["status"] == "budget" and early["wave"] <= base["wave"],
                "共享前缀与基线停止位置不一致")


def check_arm(arm, children, rankings, aliases, fixed, spent):
    size = len(children)
    require(len(arm["parts"]) == size, "分支数量不一致")
    share, extra = divmod(255-spent, size)
    for i, (part, child, expected) in enumerate(zip(arm["parts"], children, rankings, strict=True)):
        check_search(part, expected, aliases, fixed, share + (i < extra), child)
    cost = spent + 1 + sum(p["probes"] for p in arm["parts"])
    require(type(arm["probes"]) is int and arm["probes"] == cost <= 256, "分支尝试未计入整题")
    if not all(carry.solved(p) for p in arm["parts"]):
        require(arm["status"] == "incomplete" and
                not {"depth", "proofHash", "expandedHash", "used"}.intersection(arm),
                "未解分支错误计入完整证明")
        return
    depth = 1 + sum(p["wave"] for p in arm["parts"])
    require(type(arm["depth"]) is int and arm["depth"] == depth and
            arm["status"] == ("solved" if depth <= 3 else "depth"), "合并证明的总步数有误")
    proof(arm, {n for p in arm["parts"] for n in p["used"]})


def check_row(row, index, aliases, fixed, *, last=False):
    base, growing = rank(index, row["keys"], aliases)
    check_search(row["base"], base, aliases, fixed)
    check_search(row["growing"], growing, aliases, fixed)
    if base == growing:
        require(row["base"] == row["growing"], "同一整题和候选名单得到不同搜索结果")
    pivots = row["pivots"]
    require(isinstance(pivots, list) and all(type(p["slot"]) is int and p["slot"] >= 0 and
            p["family"] in CONSTRUCTORS for p in pivots) and
            [p["slot"] for p in pivots] == sorted({p["slot"] for p in pivots}), "候选变量顺序有误")
    require(("prefix" in row) == bool(pivots), "缺失或多出了共享前缀")
    if pivots:
        check_search(row["prefix"], base, aliases, fixed, 64, prefix=True)
        check_prefix(row)
    active = bool(pivots) and not carry.solved(row["prefix"])
    require(all((k in row) == active for k in ("children", *SPLIT)), "拆题触发条件不符")
    if not active:
        return
    family = pivots[-1 if last else 0]["family"]
    children = row["children"]
    require([c["ctor"] for c in children] == [f"{family}.{n}" for n in CONSTRUCTORS[family]],
            "未按指定变量的构造子顺序拆题")
    menus = {"parent": [], "local": [], "reuse": []}
    for child in children:
        require(type(child["typeHash"]) is int, "分支类型摘要有误")
        branch.base_menu([], child["direct"], child["functions"] + fixed)
        local, extended = rank(index, child["keys"], aliases)
        menus["parent"].append(base)
        menus["local"].append(local)
        menus["reuse"].append(extended)
    for a in SPLIT:
        check_arm(row[a], children, menus[a], aliases, fixed, row["prefix"]["probes"])
    for a, b in [("parent", "local"), ("local", "reuse")]:
        for x, y in zip(row[a]["parts"], row[b]["parts"], strict=True):
            if x["retrieved"] == y["retrieved"]:
                require(x == y, "同一分支和检索名单得到不同搜索结果")


def validate(data, cohort):
    rows, skip = reach.inputs()
    signatures = archive.raw("carry-keys")
    pools = histories(rows, skip)
    require([len(p) for p in pools.values()] == [118, 203, 231, 256], "历史入库数变化")
    fixed = branch.fixed_menu()
    contexts = {}
    for i, past in pools.items():
        aliases = reach.aliases(past)
        contexts[i] = index_for(signatures, aliases), aliases
    if cohort == "development":
        target = [r for r in rows if r["round"] > 1]
        require(len(data) == len(target) == 691, "开发题单长度不符")
        for old, row in zip(target, data, strict=True):
            require(all(row[k] == old[k] for k in ("name", "root", "round", "base", "growing")) and
                    row["keys"] == signatures["targets"][old["name"]], "开发集与已固定的普通搜索不同")
    else:
        manifest = carry.read("frontier.json")
        names = [[r["root"], r["name"]] for r in data]
        require(cohort == "evaluation" and all(r["round"] == 5 for r in data) and
                len(data) == manifest["retained"] and lab.digest(lab.dump(names)) == manifest["ordered"],
                "评估题单或次序不一致")
    for row in data:
        check_row(row, *contexts[row["round"]], fixed)
    return pools


def alternative(rows, replacements, pools):
    """除拆题坐标及其后续结果外，附加对照继承同一份题单、前缀和两组普通搜索。"""
    expected = [r["name"] for r in rows if len(r["pivots"]) > 1]
    require([r["name"] for r in replacements] == expected, "替换变量的题单不完整")
    index = {r["name"]: r for r in replacements}
    fixed = branch.fixed_menu()
    signatures = archive.raw("carry-keys")
    contexts = {}
    for i, past in pools.items():
        aliases = reach.aliases(past)
        contexts[i] = index_for(signatures, aliases), aliases
    result = []
    for row in rows:
        alt = index.get(row["name"])
        if alt is None:
            result.append(row)
            continue
        fields = {"name", "pivots", "prefix"}
        if "children" in row:
            fields.update(("children", *SPLIT))
        require(alt.keys() == fields and alt["pivots"] == row["pivots"] and alt["prefix"] == row["prefix"],
                "替换变量改变了选点集合、共享前缀或普通搜索")
        changed = {**row, **alt}
        check_row(changed, *contexts[row["round"]], fixed, last=True)
        result.append(changed)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--smoke", action="store_true", help="核对构造子、依赖参数、部分成功和总步数")
    mode.add_argument("--run", choices=COHORTS)
    cli.add_argument("--mathlib", type=Path)
    args = cli.parse_args()
    if args.run and not args.mathlib:
        cli.error("需要指定 --mathlib")
    with tempfile.TemporaryDirectory(prefix="proofgarden-cases-") as tmp:
        env = compile_checks(Path(tmp), args.mathlib)
        if args.smoke:
            print("[完成] 十种分类、依赖保留、兄弟分支、旧证明、越界候选和整题预算")
            return
        data = collect(env, args.mathlib, args.run)
        validate(data, args.run)
        print(lab.dump({"rows": data, "sha256": lab.digest(lab.dump(data))}), end="")


if __name__ == "__main__":
    main()
