"""逐个试用历史证明，每个自主拆出的分支和旧证明组成一对。"""
from collections import Counter

import case_frontier
import carry
import lab
import pilot
from pilot import require
import reach


def collect(env, mathlib, rows, pools, cohort):
    if cohort == "evaluation":
        groups, _, manifest = case_frontier.inventory(env, mathlib)
        require(manifest == carry.read("frontier.json"), "评估题单改变")
        stages = (5,)
    else:
        require(cohort == "development", "未知题单")
        groups, stages = reach.prepare(env, mathlib), reach.ROUNDS
    imports = [*pilot.EXTERNAL, *(n for group in groups for n in group)]
    header = "import Search.CaseFit\n" + "".join(f"import {n}\n" for n in imports)
    batches = "#[" + ", ".join(carry.names(g) for g in groups) + "]"
    fits = []
    for stage in stages:
        past = pools[stage]
        names = [r["name"] for r in rows if r["round"] == stage and "children" in r]
        args = dict(env, PROOFGARDEN_HISTORY=lab.dump([r["name"] for r in past]),
                    PROOFGARDEN_NAMES=lab.dump(names))
        src = header + f"set_option maxHeartbeats 0 in\nrun_meta Search.Cases.directFits {batches} {stage}\n"
        events = pilot.records(pilot.invoke(args, "--stdin", source=src, timeout=4*3600))
        require(events["admitted"] == [{"name": r["name"], "outcome": r["growing"]} for r in past],
                "旧证明未能按原顺序重建")
        require([r["name"] for r in events["fits"]] == names, "分支检查题单改变")
        fits.extend(events["fits"])
    return fits


def check_pair(pair, parent, alias):
    require(pair["parent"] == parent and type(pair["passesHead"]) is bool,
            "旧证明或句法筛选标记不符")
    require(all(type(pair[k]) is int and pair[k] == 1 for k in ("probes", "wave")),
            "指定应用必须恰好一步、一次")
    pending = pair["pending"]
    require(pending is None or (type(pending) is int and pending >= 0), "待证目标计数不符")
    outside = pair["status"] == "outside"
    require(("outside" in pair) == outside, "依赖范围与停止原因不符")
    if carry.solved(pair):
        require(pending == 0 and pair["trace"] == [alias] and
                all(type(pair[k]) is int for k in ("proofHash", "expandedHash")),
                "分支未由指定旧证明独立完成")
    else:
        require(not {"trace", "proofHash", "expandedHash"}.intersection(pair), "未通过的候选附有证明")
        if outside:
            names = pair["outside"]
            require(pending == 0 and isinstance(names, list) and names and
                    all(isinstance(n, str) and n for n in names) and names == sorted(set(names)),
                    "缺少越界常量或仍有待证目标")
        else:
            require(pair["status"] == ("rejected" if pending is None else "budget"), "应用停止原因不符")


def summarize(rows, pools, fits):
    active = [r for r in rows if "children" in r]
    require([f["name"] for f in fits] == [r["name"] for r in active], "分支试用范围有误")
    labels = ("children", "pairs", "head_passes", "matches", "matched_children", "direct_pairs",
              "direct_children", "local_misses", "matched_on_miss", "direct_on_miss", "unresolved_sibling",
              "outside_pairs")
    counts = Counter(dict.fromkeys(labels, 0))
    proofs, outside = [], []
    for r, fit in zip(active, fits, strict=True):
        names = reach.aliases(pools[r["round"]])
        children = zip(r["children"], fit["children"], r["local"]["parts"], r["reuse"]["parts"], strict=True)
        remaining = []
        for child, trial, local, reuse in children:
            require(all(trial[k] == child[k] for k in ("ctor", "typeHash")), "分支类型或顺序改变")
            counts["children"] += 1
            counts["local_misses"] += not carry.solved(local)
            matched = direct = False
            for (name, alias), pair in zip(names.items(), trial["pairs"], strict=True):
                check_pair(pair, name, alias)
                counts["pairs"] += 1
                counts["head_passes"] += pair["passesHead"]
                counts["matches"] += pair["pending"] is not None
                matched |= pair["pending"] is not None
                if pair["status"] == "outside":
                    counts["outside_pairs"] += 1
                    outside.append({"name": r["name"], "ctor": child["ctor"], "parent": name,
                                    "outside": pair["outside"]})
                if carry.solved(pair):
                    direct = True
                    counts["direct_pairs"] += 1
                    proofs.append({"name": r["name"], "ctor": child["ctor"], "parent": name,
                                   "top_eight": name in reuse["retrieved"], "screen": pair["passesHead"],
                                   "used": name in reuse.get("used", []), "local": carry.solved(local)})
            counts["matched_children"] += matched
            counts["direct_children"] += direct
            counts["matched_on_miss"] += matched and not carry.solved(local)
            counts["direct_on_miss"] += direct and not carry.solved(local)
            remaining.append((direct, carry.solved(local)))
        # 只标记仍缺兄弟分支的原题。拼接不同试验得到的证明需要另行计费。
        counts["unresolved_sibling"] += any(d for d, _ in remaining) and any(not (d or s) for d, s in remaining)
    return {"counts": dict(counts), "proofs": proofs, "outside": outside}
