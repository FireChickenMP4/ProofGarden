"""从逐次观察和指定首步记录中区分检索、尝试、合一及真正用到的旧证明。"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import tempfile

import carry
import lab
import pilot
from pilot import require
import reach
import search
import search_report as archive


def observed_stats(entries):
    """同一位置可能在一个目标被筛掉，在另一个目标通过。按到达的最远一步计一次。"""
    counts = defaultdict(Counter)
    matches = []
    for old, item, names in entries:
        for arm in ("base", "growing"):
            log = defaultdict(list)
            for e in item[arm]["events"]:
                log[e["name"]].append(e)
            for parent in old[arm]["retrieved"]:
                label = names.get(parent, parent)
                role = "carried" if parent in names else arm
                counter = counts[role]
                events = log[label]
                tried = [e for e in events if e["kind"] != "screened"]
                hits = [e for e in tried if e["kind"] == "matched"]
                counter["slots"] += 1
                counter["unseen"] += not events
                counter["screened_only"] += bool(events) and not tried
                counter["tried"] += bool(tried)
                counter["matched"] += bool(hits)
                counter["used"] += label in old[arm].get("trace", [])
                counter["root_tried"] += any(not e["path"] for e in tried)
                counter["root_matched"] += any(not e["path"] for e in hits)
                counter["later_matched"] += any(e["path"] for e in hits)
                counter["skips"] += len(events)-len(tried)
                counter["probes"] += len(tried)
                counter["matches"] += len(hits)
                counter["open_matches"] += sum(e["holes"] for e in hits)
                counter["no_new_goals"] += sum(e["pending"] == 0 for e in hits)
                if hits and role == "carried":
                    matches.append({"target": old["name"], "parent": parent, "events": hits})
    return {"groups": dict(counts), "carried_matches": matches}


def check_common_roots(observed, pairs, names):
    """若常规搜索在根部看到了该候选，核对头部过滤与独立合一的结果。"""
    by_alias = {names[p["parent"]]: p for p in pairs}
    for e in observed["growing"]["events"]:
        if e["path"] or e["name"] not in by_alias:
            continue
        p = by_alias[e["name"]]
        expect = "screened" if not p["passesHead"] else "rejected" if p["pending"] is None else "matched"
        require(e["kind"] == expect and (expect != "matched" or p["pending"] == e["pending"]),
                "根部独立合一与常规搜索不符")


def forced_stats(entries):
    counts = Counter(rejected=0, exhausted=0, budget=0, solved=0)
    wins = []
    for old, item in entries:
        counts["targets"] += 1
        prior_refl = old["base"].get("trace") == ["Eq.refl"]
        counts["prior_refl"] += prior_refl
        hits = []
        for p in item["pairs"]:
            retrieved = p["parent"] in old["growing"]["retrieved"]
            counts["pairs"] += 1
            counts["probes"] += p["probes"]
            counts["retrieved"] += retrieved
            counts["passes_head"] += p["passesHead"]
            counts["matched"] += p["pending"] is not None
            counts["matched_retrieved"] += retrieved and p["pending"] is not None
            counts["matched_screened_out"] += not p["passesHead"] and p["pending"] is not None
            counts["no_pending"] += p["pending"] == 0
            counts[p["status"]] += 1
            counts["solved_retrieved"] += retrieved and carry.solved(p)
            counts["solved_screened_out"] += not p["passesHead"] and carry.solved(p)
            if carry.solved(p):
                hits.append({"retrieved": retrieved, **p})
        counts["targets_matched"] += any(p["pending"] is not None for p in item["pairs"])
        counts["targets_solved"] += bool(hits)
        counts["targets_via_refl"] += bool(hits) and prior_refl
        if hits:
            wins.append({"name": old["name"], "successes": hits})
    require(counts["matched"] + counts["rejected"] == counts["pairs"] and
            counts["budget"] + counts["exhausted"] + counts["solved"] == counts["matched"],
            "强制首步计数未覆盖所有组合")
    return {"counts": counts, "wins": wins}


def summarize(watched, forced):
    return {
        "observed": observed_stats(watched),
        "missed": forced_stats([(r, v) for r, v in forced if not carry.solved(r["base"])]),
        "solved": forced_stats([(r, v) for r, v in forced if carry.solved(r["base"])]),
    }


def report(pins):
    require(set(pins) == {f"{mode}-{i}" for i in reach.ROUNDS for mode in reach.MODES},
            "需要三批各两份记录")
    rows, skip = reach.inputs()
    results, all_watched, all_forced = {}, [], []
    for i in reach.ROUNDS:
        current = {}
        for mode in reach.MODES:
            tag = f"{mode}-{i}"
            data = archive.raw(tag)
            require(lab.digest(lab.dump(data)) == pins[tag], "逐项记录摘要变化 " + tag)
            past, targets = reach.selection(rows, skip, i, mode)
            reach.validate(data, past, targets, mode)
            current[mode] = list(zip(targets, data, strict=True))
        names = reach.aliases(past)
        watched = [(old, item, names) for old, item in current["observe"]]
        forced = current["force"]
        lookup = {item["name"]: item["pairs"] for _, item in forced}
        for old, item, _ in watched:
            check_common_roots(item, lookup[old["name"]], names)
        results[str(i)] = summarize(watched, forced)
        # 各批的库彼此包含。只逐批描述，合计会重复计算同一条入库证明。
        results[str(i)]["library"] = {
            "size": len(past),
            "eq_refl": sum(r["growing"].get("trace") == ["Eq.refl"] for r in past),
            "iff_rfl": sum(r["growing"].get("trace") == ["Iff.rfl"] for r in past),
        }
        all_watched.extend(watched)
        all_forced.extend(forced)
    full = summarize(all_watched, all_forced)
    groups = full["observed"]["groups"]
    require(full["missed"]["counts"]["pairs"] == 82519 and full["solved"]["counts"]["pairs"] == 21489
            and groups["carried"]["slots"] == 677 and len(all_watched) == 230, "检查范围不匹配")
    results["total"] = full
    return results


def has_match(mode, item, aliases):
    if mode == "force":
        return any(p["pending"] is not None for p in item["pairs"])
    return any(e["name"] in aliases and e["kind"] == "matched" for e in item["growing"]["events"])


def recheck(mathlib):
    """按记录选择题目，每道题复验全部候选，保留失败的兄弟分支。"""
    rows, skip = reach.inputs()
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="proofgarden-match-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, reach.MODULES)
        env = search.environment(build, mathlib)
        groups = reach.prepare(env, mathlib)
        example = pilot.invoke(env, "Search/RootExamples.lean")
        for name in ("oppositeType", "pureType", "remaining"):
            require(f"'Search.RootExamples.{name}' does not depend on any axioms" in example,
                    "自反性示例的公理依赖变化")
        for i in reach.ROUNDS:
            for mode in reach.MODES:
                past, targets = reach.selection(rows, skip, i, mode)
                aliases = set(reach.aliases(past).values())
                expected = [v for v in archive.raw(f"{mode}-{i}") if has_match(mode, v, aliases)]
                selected = {v["name"] for v in expected}
                if selected:
                    chosen = [r for r in targets if r["name"] in selected]
                    actual = reach.run(env, groups, i, mode, past, chosen)
                    require(actual == expected, f"第 {i} 批 {mode} 匹配题的完整结果不符")
                    counts[mode] += len(actual)
    print("[完成] 自反性示例，常规搜索匹配题", counts["observe"], "道，指定首步匹配题", counts["force"], "道")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opt = parser.add_mutually_exclusive_group()
    opt.add_argument("--check", action="store_true", help="核对历史、候选次序、记录和共同首步")
    opt.add_argument("--json", action="store_true", help="逐批汇总，含匹配事件和成功路径")
    opt.add_argument("--name", help="显示一道题的检索、实际尝试和全部首步结果")
    opt.add_argument("--recheck", type=Path, metavar="MATHLIB", help="用 Lean 复验发生旧证明匹配的题和自反性示例")
    args = parser.parse_args()
    results = report(carry.read("reach.json"))
    if args.check:
        print("[完成] 230 道检索变化的题、677 个入库位置和 104,008 个独立首步")
    elif args.recheck:
        recheck(args.recheck)
    elif args.json:
        print(lab.dump(results), end="")
    elif args.name:
        rows, _ = reach.inputs()
        cases = [r for r in rows if r["name"] == args.name and r["round"] > 1]
        require(len(cases) == 1, "请输入第二到第四批保留的题名")
        old, = cases
        case = {"previous": old}
        for mode in reach.MODES:
            for r in archive.raw(f'{mode}-{old["round"]}'):
                if r["name"] == args.name:
                    case[mode] = r
        print(json.dumps(case, ensure_ascii=False, indent=2))
    else:
        print("stage slots unseen filtered_only tried matched used probes")
        for name, result in results.items():
            c = result["observed"]["groups"]["carried"]
            print(name, *(c[k] for k in ("slots", "unseen", "screened_only", "tried", "matched", "used", "probes")))
        print("prior targets pairs matched solved targets_solved probes")
        for kind in ("missed", "solved"):
            c = results["total"][kind]["counts"]
            print(kind, *(c[k] for k in ("targets", "pairs", "matched", "solved", "targets_solved", "probes")))


if __name__ == "__main__":
    main()
