"""核对搜索记录与旧证明折叠记录，生成离线图使用的首次成功次数。"""
import argparse
import gzip
from itertools import accumulate
import json
from pathlib import Path
import tempfile

import lab
from scripts import layout
import pilot
import search
from pilot import require


ARCHIVE = lab.ROOT / "evidence" / "search"
VIEWER = layout.EXHIBITS / "docs" / "search-data.js"
SPLITS = ("pilot", "confirm", "mathlib")
MODES = ("reducible", "default")
ARMS = (*search.ARMS, "prefix")
CAP = search.BUDGETS[-1]


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def raw(key):
    with gzip.open(ARCHIVE / (key + ".json.gz"), "rt", encoding="utf-8") as source:
        return json.load(source)


def paired(data, corpus):
    """只在搜索结束后按声明名对齐，核对第一轮的完整事件指纹。"""
    require(pilot.fingerprint(data) == read(pilot.PILOT / "replay.json")[corpus],
            "第一轮证明记录不匹配")
    index = {r["name"]: r for r in data["row"]}
    require(len(index) == len(data["row"]), "折叠记录名称重复")
    return index


def check_archive(rows, expected, index, info):
    require(lab.digest(lab.dump(rows)) == expected, "搜索轨迹摘要不一致")
    names = [[r["root"], r["name"]] for r in rows]
    require(len(rows) == info["count"] and lab.digest(lab.dump(names)) == info["sha256"],
            "冻结题单摘要不一致")
    require(all(index[n]["root"] == group for group, n in names), "题目所属模块不一致")
    search.validate(rows, names)


def hit_time(r):
    return r["stats"]["probes"] if r["status"] == "solved" else None


def prefix(row):
    """原库先试 64 次，再从头启动前置覆盖组。探测重复也按次收费。"""
    base = row["base"]
    cost = min(64, base["stats"]["probes"])
    if search.solved(row, "base", 64):
        return cost, False
    added = row["support"]
    if search.solved(row, "support", CAP-cost):
        return cost + hit_time(added), bool(added["helpers"])
    return None, False


def order(rows, budget):
    """扫描所有固定切换点。按 Prefix.missed_iff 为每道可解题标出丢失区间。"""
    require(0 < budget <= CAP, "超出记录的尝试预算")
    changes = [0] * (budget + 2)
    union = spent = gained = lost = 0
    k = min(64, budget)
    for row in rows:
        base, added = row["base"], row["support"]
        b, a = hit_time(base) or CAP+1, hit_time(added) or CAP+1
        cost = base["stats"]["probes"]
        front = min(k, cost)
        spent += front
        if b > k:
            spent += min(budget-front, added["stats"]["probes"])
        solved = b <= k or front + a <= budget
        gained += solved and b > budget
        lost += not solved and b <= budget
        if min(b, a) > budget:
            continue
        union += 1
        if cost + a <= budget:
            continue
        lo, hi = max(0, budget+1-a), min(budget+1, b)
        if lo < hi:
            changes[lo] += 1
            changes[hi] -= 1
    misses = list(accumulate(changes))[:-1]
    best = min(misses)
    ranges = []
    for i, count in enumerate(misses):
        if count == best:
            if ranges and ranges[-1][1] == i-1:
                ranges[-1][1] = i
            else:
                ranges.append([i, i])
    return {"union": union, "best": union-best, "best_ranges": ranges,
            "prefix": union-misses[k], "gained": gained, "lost": lost, "probes": spent}


def timeline(row):
    times = [hit_time(row[a]) for a in search.ARMS]
    used = [a for a in search.ARMS if row[a].get("helpers")]
    value, helper = prefix(row)
    if helper:
        used.append("prefix")
    return {"name": row["name"], "times": [*times, value], "used": used}


def compare(rows, index, arm, budget):
    """逐臂比较折叠、当前命中与实际复用。使用零起始下标区分同一条引理。"""
    label = arm.removesuffix("Last")
    found = [r for r in rows if search.solved(r, arm, budget)]
    used = [r for r in found if r[arm]["helpers"]]
    previous = {r["name"]: index[r["name"]][label]["uses"] for r in rows}
    common = [r["name"] for r in used if any(previous[r["name"]][i] for i in r[arm]["helpers"])]
    return {
        "foldable": sum(any(xs) for xs in previous.values()),
        "found": len(found),
        "foldable_found": sum(any(previous[r["name"]]) for r in found),
        "uses_helper": len(used),
        "same_helper": common,
    }


def outcomes(rows, arm):
    results = [r[arm] for r in rows]
    return {
        "direct": sum(r["wave"] == 0 and r["status"] == "solved" for r in results),
        "matched": sum(r["stats"]["helperMatches"] > 0 for r in results),
        "used": sum(bool(r.get("helpers")) for r in results),
        "exhausted": sum(r["status"] == "exhausted" for r in results),
        "capped": sum(r["status"] == "budget" for r in results),
    }


def view(rows):
    # 两边都未命中的题对任何前缀的成功数都没有贡献，仍保留全体分母。
    items = [timeline(row) for row in rows]
    return {
        "total": len(items),
        "direct": outcomes(rows, "base")["direct"],
        "hits": [r for r in items if any(r["times"])],
    }


def report():
    digests = read(search.HERE / "replay.json")
    frozen = read(search.HERE / "split.json")
    out = {}
    for corpus, parts in [("core", SPLITS[:2]), ("mathlib", SPLITS[2:])]:
        index = paired(raw("fold-" + corpus), corpus)
        meta = frozen[corpus]
        require(lab.digest(lab.dump(pilot.selection())) == meta["selection"], "引理表已变更")
        for mode in MODES:
            seen = set(meta["excluded"])
            for part in parts:
                key = mode + "-" + part
                rows = raw(key)
                check_archive(rows, digests[key], index, meta["parts"][part])
                names = {r["name"] for r in rows}
                require(len(names) == len(rows) and not names & seen, "重复题目或依赖污染")
                seen.update(names)
                if mode == "default":
                    other = raw("reducible-" + part)
                    require(all(a["retrieved"] == b["retrieved"] for a, b in zip(rows, other, strict=True)),
                            "改变展开设置时检索名单发生变化")
                out[key] = {
                    "view": view(rows),
                    "budgets": search.summary(rows),
                    "outcomes": {a: outcomes(rows, a) for a in search.ARMS},
                    "prior": {a: compare(rows, index, a, CAP) for a in search.ARMS[1:]},
                    "order": {str(b): order(rows, b) for b in search.BUDGETS},
                }
                # 将区间扫描得到的指定切换点和首次成功时间的逐题重放对齐。
                for b in search.BUDGETS:
                    cuts = out[key]["order"][str(b)]
                    stats = out[key]["budgets"][str(b)]
                    base = stats["base"]["solved"]
                    via_hits = sum((r["times"][-1] or CAP+1) <= b for r in out[key]["view"]["hits"])
                    require(cuts["prefix"] == via_hits == base + cuts["gained"] - cuts["lost"]
                            and cuts["union"] == base + len(stats["support"]["gained"])
                            and max(base, stats["support"]["solved"], via_hits) <= cuts["best"] <= cuts["union"]
                            and cuts["probes"] <= len(rows)*b, "切换点的重放结果不一致")
            require(seen == set(index), "第一轮分母未对齐")
    return out


def viewer_text(data):
    payload = {"arms": ARMS, "sets": {k: v["view"] for k, v in data.items()}}
    return "// python3 search_report.py --viewer\nconst searchData = " + lab.dump(payload).rstrip() + ";\n"


def recheck(data, mathlib):
    """对任意一组成功过的题重新搜索五组，也比较这些题上未成功的轨迹。"""
    with tempfile.TemporaryDirectory(prefix="proofgarden-recheck-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, ("Scope", "Engine", "Trial"))
        env = search.environment(build, mathlib)
        parts = search.split(env, mathlib)
        if mathlib:
            single = search.invoke(env, "Search/Singleton.lean")
            require("'Set.mem_singleton_of_eq' depends on axioms: [propext]" in single and
                    "'Search.singletonDirect' does not depend on any axioms" in single,
                    "单元素集合的独立复验发生变化")
            print("[完成] 单元素集合的独立证明与直接假设", flush=True)
        for mode in MODES:
            for part, names in parts.items():
                key = mode + "-" + part
                hits = {item["name"] for item in data[key]["view"]["hits"]}
                expected = [r for r in raw(key) if r["name"] in hits]
                box = [pair for pair in names if pair[1] in hits]
                require(len(expected) == len(box) == len(hits), "重验题单不一致")
                for i in range(0, len(box), 48):
                    result = search.search_batch(env, box[i:i+48], part == "mathlib", unfold=mode == "default")
                    require(result == expected[i:i+48], f"{key} 第 {i+1} 题开始的重验结果不同")
                print("[完成]", key, len(box), "道命中题逐组重验", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="核对六批记录、折叠指纹和搜索页数据")
    mode.add_argument("--viewer", action="store_true", help="输出离线图数据")
    mode.add_argument("--json", action="store_true", help="输出有题名的配对统计和跨轮对照")
    mode.add_argument("--order", action="store_true", help="查看固定切换点、逐题得失和总尝试次数")
    mode.add_argument("--name", help="打印指定题目在两种设置中的全部轨迹")
    mode.add_argument("--recheck", action="store_true", help="用 Lean 重跑至少一组成功的题，默认使用 Lean 题单")
    cli.add_argument("--mathlib", type=Path, help="搭配 --recheck 重验六个 Mathlib 模块")
    args = cli.parse_args()
    if args.mathlib and not args.recheck:
        cli.error("--mathlib 需搭配 --recheck")
    data = report()
    if args.recheck:
        recheck(data, args.mathlib)
    elif args.viewer:
        print(viewer_text(data), end="")
    elif args.json:
        print(lab.dump(data), end="")
    elif args.check:
        require(VIEWER.read_text(encoding="utf-8") == viewer_text(data), "离线图数据与记录不一致")
        print("[完成] 搜索题单、两种展开设置、第一轮折叠记录和离线图")
    elif args.order:
        print("setting              cap  baseCost supportCost prefixCost  +  - prefix union best  best k")
        for key, body in data.items():
            for limit, s in body["order"].items():
                stats = body["budgets"][limit]
                print(f'{key:20} {limit:>4} {stats["base"]["probes"]:9} {stats["support"]["probes"]:11} '
                      f'{s["probes"]:10} {s["gained"]:2} {s["lost"]:2} {s["prefix"]:6} '
                      f'{s["union"]:5} {s["best"]:4}', s["best_ranges"])
    elif args.name:
        found = {key: r for key in data for r in raw(key) if r["name"] == args.name}
        require(found, "题目不在搜索记录中")
        print(json.dumps(found, ensure_ascii=False, indent=2))
    else:
        print("setting              targets  cap  base  support  frequency  supportLast  frequencyLast  prefix")
        for key, body in data.items():
            chart = body["view"]
            for cap in search.BUDGETS:
                stats = body["budgets"][str(cap)]
                counts = [stats[a]["solved"] for a in search.ARMS]
                counts.append(sum((r["times"][-1] or CAP+1) <= cap for r in chart["hits"]))
                print(f"{key:20} {chart['total']:7} {cap:4}", *counts)


if __name__ == "__main__":
    main()
