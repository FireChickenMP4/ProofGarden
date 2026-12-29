"""复算自主拆题的整题胜负、局部成功和旧证明的实际使用。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import carry
import case_fit
import cases
import lab
import pilot
from pilot import require
import search_report as archive

ARMS = ("base", "growing", *cases.SPLIT)
PAIRS = (("base", "growing"), ("base", "parent"), ("base", "local"), ("base", "reuse"),
         ("parent", "local"), ("local", "reuse"), ("growing", "reuse"))


def outcome(row, arm):
    if arm in cases.SPLIT and "children" not in row:
        return row["base"]
    return row[arm]


def paired(rows, a, b, after=None):
    labels = ["neither", "loss", "gain", "both"]
    counts = Counter(dict.fromkeys(labels, 0))
    for r, s in zip(rows, rows if after is None else after, strict=True):
        require(r["name"] == s["name"], "配对顺序改变")
        counts[labels[carry.solved(outcome(r, a)) + 2 * carry.solved(outcome(s, b))]] += 1
    return dict(counts)


def compact(rows):
    """分母保持为整题，合成超过步数和只成功一部分的分支另行列出。"""
    active = [r for r in rows if "children" in r]
    solved = {a: [r for r in rows if carry.solved(outcome(r, a))] for a in ARMS}
    arms = {a: {"solved": len(solved[a]), "probes": sum(outcome(r, a)["probes"] for r in rows)}
            for a in ARMS}
    pairs = {f"{a}_to_{b}": paired(rows, a, b) for a, b in PAIRS}
    transfers = [r["name"] for r in active if carry.solved(r["reuse"]) and not carry.solved(r["local"])
                 and r["reuse"]["used"]]
    partial = [r["name"] for r in active if not carry.solved(r["reuse"])
               and any(p.get("used") for p in r["reuse"]["parts"])]
    return {"targets": len(rows), "active": len(active), "sites": sum(len(r["children"]) for r in active),
            "arms": arms, "pairs": pairs, "transfers": sorted(transfers), "partial": sorted(partial)}


def split_counts(active, arm, pools):
    assembled = Counter(dict.fromkeys(("solved", "depth", "incomplete"), 0))
    children = Counter(dict.fromkeys(("solved", "budget", "exhausted"), 0))
    retrieved, solved_retrieved, used, completed, some, changed, probes = 0, 0, 0, 0, 0, 0, 0
    for r in active:
        trial = r[arm]
        assembled[trial["status"]] += 1
        completed += carry.solved(trial) and bool(trial["used"])
        some += trial["status"] == "incomplete" and any(carry.solved(p) for p in trial["parts"])
        for p, baseline in zip(trial["parts"], r["local"]["parts"], strict=True):
            children[p["status"]] += 1
            probes += p["probes"]
            changed += p["retrieved"] != baseline["retrieved"]
            has_stored = bool(pools[r["round"]].intersection(p["retrieved"]))
            retrieved += has_stored
            solved_retrieved += has_stored and carry.solved(p)
            used += bool(p.get("used"))
    return {"targets": dict(assembled), "children": dict(children), "partial_targets": some,
            "child_probes": probes, "changed_from_local": changed, "retrieved_sites": retrieved,
            "solved_with_retrieval": solved_retrieved, "used_sites": used, "completed_with_use": completed}


def summarize(rows, pools):
    available = {i: {r["name"] for r in past} for i, past in pools.items()}
    active = [r for r in rows if "children" in r]
    result = compact(rows)
    result["no_pivot"] = sum(not r["pivots"] for r in rows)
    result["prefix_hits"] = sum("prefix" in r and carry.solved(r["prefix"]) for r in rows)
    result["multiple_choices"] = sum(len(r["pivots"]) > 1 for r in active)
    result["branches"] = {a: split_counts(active, a, available) for a in cases.SPLIT}
    result["growing_uses"] = sum(bool(r["growing"].get("used")) for r in rows)
    result["growing_changes"] = sum(r["base"]["retrieved"] != r["growing"]["retrieved"] for r in rows)
    result["strict_transfers"] = sorted(r["name"] for r in active if r["name"] in result["transfers"]
                                        and not carry.solved(r["base"]) and not carry.solved(r["growing"]))
    result["families"] = {n: compact([r for r in active if r["pivots"][0]["family"] == n])
                          for n in cases.CONSTRUCTORS}
    return result


def breakdown(rows, groups):
    return {name: compact([r for r in rows if r["root"] in roots]) for name, roots in groups.items()}


def sensitivity(rows, other):
    active = [r for r in rows if "children" in r and len(r["pivots"]) > 1]
    result = compact(other)
    result["switches"] = len(active)
    result["family_changes"] = sum(r["pivots"][0]["family"] != r["pivots"][-1]["family"] for r in active)
    result["first_to_last"] = {a: paired(rows, a, a, other) for a in cases.SPLIT}
    return result


def direct_paths(rows, proofs):
    """多条笔记能证明同一分支时，原库的路径只计一次。"""
    hits = {(p["name"], p["ctor"]) for p in proofs}
    paths = Counter()
    for row in rows:
        if "children" not in row:
            continue
        for child, part in zip(row["children"], row["local"]["parts"], strict=True):
            if (row["name"], child["ctor"]) in hits:
                paths[" -> ".join(part["trace"]) if carry.solved(part) else "unsolved"] += 1
    require(paths.total() == len(hits), "直接填满的分支与原库计数不一致")
    return dict(paths)


def report(data, pools, controls):
    frontier = carry.read("frontier.json")
    old = carry.read("rounds.json")
    by_layer = {"development": {str(i): m["modules"] for i, m in enumerate(old, 2)},
                "evaluation": {part: frontier[part] for part in ("first", "extra")}}
    result = {}
    for cohort, roots in by_layer.items():
        rows = data[cohort]
        summary = summarize(rows, pools)
        summary["last"] = sensitivity(rows, controls[cohort])
        available = {i: {r["name"] for r in past} for i, past in pools.items()}
        active = [r for r in controls[cohort] if "children" in r]
        summary["last"]["branches"] = {a: split_counts(active, a, available) for a in cases.SPLIT}
        key = f"case-fit-{cohort}"
        fits = archive.raw(key)
        require(lab.digest(lab.dump(fits)) == carry.read("cases.json")[key], f"{key} 摘要不符")
        summary["direct"] = case_fit.summarize(rows, pools, fits)
        summary["direct"]["local_paths"] = direct_paths(rows, summary["direct"]["proofs"])
        expected = [] if cohort == "evaluation" else [
            {"name": "List.getLast_tail", "ctor": "List.nil", "parent": "Opposite.unop_op",
             "outside": ["List.getLast.proof_3"]}]
        require(summary["direct"]["outside"] == expected, "越界候选清单改变")
        summary["layers"] = breakdown(rows, roots)
        summary["modules"] = breakdown(rows, {n: [n] for group in roots.values() for n in group})
        for key in ("layers", "modules"):
            require(sum(r["targets"] for r in summary[key].values()) == len(rows), "模块分组不完整")
        result[cohort] = summary
    return result


def load():
    pins = carry.read("cases.json")
    result, controls = {}, {}
    for cohort in cases.COHORTS:
        key = f"cases-{cohort}"
        rows = archive.raw(key)
        require(lab.digest(lab.dump(rows)) == pins[key], f"{key} 摘要不符")
        pools = cases.validate(rows, cohort)
        result[cohort] = rows
        extra = f"pivot-{cohort}"
        variants = archive.raw(extra)
        require(lab.digest(lab.dump(variants)) == pins[extra], f"{extra} 摘要不符")
        controls[cohort] = cases.alternative(rows, variants, pools)
    return result, pools, controls


def check_examples(env, rows):
    output = pilot.invoke(env, "Search/CaseExamples.lean")
    for demo in ("roundTrip", "insertFirst", "suffix"):
        tail = "does not depend on any axioms" if demo == "roundTrip" else "depends on axioms: [propext]"
        require(f"'Search.CaseExamples.{demo}' {tail}" in output, "演示的公理依赖改变")
    records = pilot.records("\n".join(s for s in output.splitlines() if s.startswith("PILOT ")))
    hits = {r["name"]: r["base"] for r in rows if not carry.solved(r["base"])
            and carry.solved(outcome(r, "parent"))}
    require(len(records["ordinary"]) == len(hits) == 3 and
            {r["name"]: r["outcome"] for r in records["ordinary"]} == hits,
            "延长预算前的原搜索不同")


def replay(data, pools, mathlib):
    with tempfile.TemporaryDirectory(prefix="proofgarden-cases-check-") as tmp:
        env = cases.compile_checks(Path(tmp), mathlib)
        check_examples(env, data["evaluation"])
        for cohort in cases.COHORTS:
            print("[进行中]", cohort, flush=True)
            actual = cases.collect(env, mathlib, cohort)
            require(lab.dump(actual) == lab.dump(data[cohort]), f"{cohort} 整批重放有变化")
            alternate = cases.collect(env, mathlib, cohort, last=True)
            require(lab.dump(alternate) == lab.dump(archive.raw(f"pivot-{cohort}")), "末位变量重放有变化")
            fits = case_fit.collect(env, mathlib, actual, pools, cohort)
            require(lab.dump(fits) == lab.dump(archive.raw(f"case-fit-{cohort}")), "指定旧证明试用有变化")
            print("[完成]", cohort, len(actual), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="复算全部路径的检索、计费及胜负")
    mode.add_argument("--recheck", metavar="MATHLIB", type=Path, help="用 Lean 重放全部目标及未解分支")
    mode.add_argument("--json", action="store_true", help="按模块、变量类型和题单输出统计")
    mode.add_argument("--name", help="显示指定原题的分类、两类整题搜索和三种分支记录")
    mode.add_argument("--changes", nargs=2, choices=ARMS, help="列出两种策略之间的逐题得失")
    args = cli.parse_args()
    data, pools, controls = load()
    stats = report(data, pools, controls)
    if args.check:
        print("[完成] 两套题单、分类讨论、分支菜单、合成深度、整题胜负和旧证明逐项试用")
    elif args.recheck:
        replay(data, pools, args.recheck)
    elif args.json:
        print(lab.dump(stats), end="")
    elif args.name:
        hits = [(k, r) for k, rows in data.items() for r in rows if r["name"] == args.name]
        require(len(hits) == 1, "请使用开发集或新题单中的完整名称")
        cohort, row = hits[0]
        last, = [r for r in controls[cohort] if r["name"] == args.name]
        details = []
        if "children" in row:
            trial, = [r for r in archive.raw(f"case-fit-{cohort}") if r["name"] == args.name]
            for child in trial["children"]:
                pairs = child["pairs"]
                details.append({"ctor": child["ctor"], "pairs": len(pairs),
                                "matches": [p for p in pairs if p["pending"] is not None]})
        print(json.dumps({"record": row, "last": last, "direct_first": details,
                          "stored_order": [r["name"] for r in pools[row["round"]]]},
                         ensure_ascii=False, indent=2))
    elif args.changes:
        a, b = args.changes
        for name, rows in data.items():
            for r in rows:
                x, y = (carry.solved(outcome(r, arm)) for arm in (a, b))
                if x != y:
                    print(name, "gain" if y else "loss", r["name"])
    else:
        print("cohort targets active children before after gain loss both neither")
        for name, result in stats.items():
            for a, b in PAIRS:
                s = result["pairs"][f"{a}_to_{b}"]
                print(name, result["targets"], result["active"], result["sites"],
                      a, b, s["gain"], s["loss"], s["both"], s["neither"])


if __name__ == "__main__":
    main()
