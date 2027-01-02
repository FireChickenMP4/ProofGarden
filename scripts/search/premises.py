"""核对两种局部假设策略、下一层题单与逐批学习的证明记录。"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import tempfile

import carry
import lab
from scripts import layout
import pilot
from pilot import require
import search
import search_report as archive


PARTS = (*archive.SPLITS, "layer")
POLICIES = ("screened", "open")
VIEWER = layout.EXHIBITS / "docs" / "premises-data.js"


def key(part, mode, policy):
    if policy == "screened" and part in archive.SPLITS:
        return f"{mode}-{part}"
    return f"{policy}-{mode}-{part}"


def ordered_digest(rows):
    return lab.digest(lab.dump([[r["root"], r["name"]] for r in rows]))


def paired(before, after, arm, cap):
    """分别统计干预造成的题目变化，以及旧的引理优势在新策略下的去向。"""
    def hits(rows, name):
        return {r["name"] for r in rows if search.solved(r, name, cap)}

    b, a = hits(before, arm), hits(after, arm)
    old = b - hits(before, "base")
    base = hits(after, "base")
    return {
        "gained": sorted(a-b), "lost": sorted(b-a),
        "retained_advantage": sorted((old & a)-base),
        "base_caught_both": sorted(old & base & a),
        "base_only": sorted((old & base)-a),
        "neither": sorted(old-base-a),
        "new_advantage": sorted(a-base-old),
    }


def stops(rows, arm, cap):
    """按短预算实际会触发的停止条件分类。最后一次尝试成功时优先计作命中。"""
    direct = exhausted = capped = 0
    for row in rows:
        r = row[arm]
        if search.solved(row, arm, cap):
            direct += r["wave"] == 0
        elif r["stats"]["probes"] >= cap:
            capped += 1
        else:
            require(r["status"] == "exhausted", "短预算前提前停止的原因异常")
            exhausted += 1
    return {"direct": direct, "exhausted": exhausted, "capped": capped}


def timing(rows, arm):
    """首次成功序号决定了每个整数上限的结果。以最大预算加一表示区间内未命中。"""
    earlier = later = last = 0
    for row in rows:
        a = archive.hit_time(row[arm])
        b = archive.hit_time(row["base"])
        last = max(last, a or 0)
        earlier += (a or archive.CAP+1) < (b or archive.CAP+1)
        later += (a or archive.CAP+1) > (b or archive.CAP+1)
    return {"earlier": earlier, "later": later, "last_hit": last or None}


def compare(before, after):
    require([(r["root"], r["name"], r["retrieved"]) for r in before] ==
            [(r["root"], r["name"], r["retrieved"]) for r in after], "局部策略改变了题目或检索名单")
    data = {}
    for policy, rows in zip(POLICIES, (before, after)):
        budgets = search.summary(rows)
        for n in search.BUDGETS:
            for arm, item in budgets[str(n)].items():
                item.update(stops(rows, arm, n))
                require(item["solved"] + item["exhausted"] + item["capped"] == len(rows),
                        "搜索停止原因未覆盖全部题目")
        data[policy] = {
            "budgets": budgets,
            "outcomes": {a: {**archive.outcomes(rows, a), **timing(rows, a)} for a in search.ARMS},
        }
    data["total"] = len(before)
    data["changes"] = {str(n): {a: paired(before, after, a, n) for a in search.ARMS}
                       for n in search.BUDGETS}
    return data


def check_set(rows, info, digest):
    require(lab.digest(lab.dump(rows)) == digest, "局部策略搜索记录不匹配")
    require(len(rows) == info["count"] and ordered_digest(rows) == info["sha256"], "冻结题单已改变")
    counts = Counter(r["root"] for r in rows)
    require(len({r["name"] for r in rows}) == len(rows) and counts == Counter(info["groups"]),
            "搜索结果分组或分母不符")
    search.validate(rows, [(r["root"], r["name"]) for r in rows])


def comparison(digests):
    old = carry.read("split.json")
    layer = carry.read("layer.json")
    omit = {n for n, _ in layer["overlap"]}
    result = {}
    for part in PARTS:
        info = layer if part == "layer" else old["mathlib" if part == "mathlib" else "core"]
        require(info["selection"] == lab.digest(lab.dump(pilot.selection())), "冻结的组合引理发生变化")
        retrieval = None
        for mode in archive.MODES:
            pair = []
            for policy in POLICIES:
                tag = key(part, mode, policy)
                rows = archive.raw(tag)
                check_set(rows, info["parts"][part], digests[tag])
                current = [r["retrieved"] for r in rows]
                require(retrieval is None or retrieval == current, "不同设置的检索结果不一致")
                retrieval = current
                pair.append(rows)
            result[f"{mode}-{part}"] = compare(*pair)
            if part == "layer":
                require(omit <= {r["name"] for r in pair[0]}, "重复题面范围有误")
                filtered = [[r for r in rows if r["name"] not in omit] for rows in pair]
                result[f"{mode}-unique"] = compare(*filtered)
    return result


def viewer_text():
    """复用原有六组数据文件，只补充新增搜索和去重后的题单。"""
    sets = {}
    omit = {n for n, _ in carry.read("layer.json")["overlap"]}
    for part in PARTS:
        for mode in archive.MODES:
            for policy in POLICIES if part == "layer" else ("open",):
                tag = key(part, mode, policy)
                rows = archive.raw(tag)
                sets[tag] = archive.view(rows)
                if part == "layer":
                    sets[key("unique", mode, policy)] = archive.view([r for r in rows if r["name"] not in omit])
    return "// python3 premises.py --viewer\nconst premiseSets = " + lab.dump(sets).rstrip() + ";\n"


def same_prefix(short, long, cap):
    if long["stats"]["probes"] < cap or (long["stats"]["probes"] == cap and carry.solved(long)):
        return short == long
    return (short["status"] == "budget" and short["stats"]["probes"] == cap and short["wave"] <= long["wave"]
            and all(short["stats"][k] <= long["stats"][k] for k in ("helperProbes", "helperMatches")))


def primary_replay(digests):
    """将按主预算独立重跑的每一组与长轨迹对齐，包括两边都没解出的题。"""
    rows = archive.raw("primary-256")
    reference = archive.raw("open-default-layer")
    require(lab.digest(lab.dump(rows)) == digests["primary-256"], "主预算独立记录不匹配")
    search.validate(rows, [(r["root"], r["name"]) for r in reference], budget=256)
    for short, long in zip(rows, reference, strict=True):
        require(short["retrieved"] == long["retrieved"] and
                all(same_prefix(short[a], long[a], 256) for a in search.ARMS), "主预算与长记录的前缀不符")
    return {a: {**archive.outcomes(rows, a),
                "helper_probes": sum(r[a]["stats"]["helperProbes"] for r in rows)} for a in search.ARMS}


def first_round(rows, independent):
    """两次实验在不同导入环境中独立求解第一批，比较路径、首次成功和限额。"""
    previous = {r["name"]: r for r in independent}
    current = [r for r in rows if r["round"] == 1]
    require(len(current) == len(previous) and {r["name"] for r in current} == set(previous),
            "第一批交叉核对缺题")
    for r in current:
        old = previous[r["name"]]
        a, b = r["base"], old["base"]
        probes = b["stats"]["probes"]
        require(r["root"] == old["root"] and a["retrieved"] == old["retrieved"] and
                a["probes"] == min(probes, carry.LIMIT) and
                carry.solved(a) == search.solved(old, "base", carry.LIMIT), "第一批的独立搜索不同")
        if carry.solved(a):
            require(all(a[k] == b[k] for k in ("proofHash", "expandedHash", "wave", "trace")),
                    "第一批的独立证明不同")


def audit_index(rows, signatures, duplicates):
    """从常量集合独立计分。先按分数和原名排序，再按当时可用的库截取八项。"""
    bank, targets = signatures["bank"], signatures["targets"]
    require(not bank.keys() & targets.keys() and
            targets.keys() == {r["name"] for r in rows} | duplicates, "检索签名覆盖范围不符")
    born = dict.fromkeys(bank, 0)
    for row in rows:
        if row["name"] not in duplicates and carry.solved(row["growing"]):
            born[row["name"]] = row["round"]
    inverted = defaultdict(list)
    for name, keys in {**bank, **targets}.items():
        require(keys == sorted(set(keys)), "签名含有重复的计分键或顺序改变")
        if name in born:
            for k in keys:
                inverted[k].append(name)
    report = {}
    for row in rows:
        i = row["round"]
        keys = targets[row["name"]]
        scores = Counter(n for k in keys for n in inverted[k] if born[n] < i)
        names = sorted(scores, key=lambda n: (-scores[n], n))
        for arm, limit in (("base", 0), ("seed", 1), ("growing", i-1)):
            top = [n for n in names if born[n] <= limit][:8]
            require(top == row[arm]["retrieved"], f'独立重排不符 {row["name"]} {arm}')
        info = report.setdefault(str(i), {"changed": Counter(), "retrieved": Counter(), "shared": {}})
        g = row["growing"]
        if g["retrieved"] != row["base"]["retrieved"]:
            status = "direct" if carry.solved(g) and g["wave"] == 0 else g["status"]
            info["changed"][status] += 1
        for n in g["retrieved"]:
            if n in bank:
                continue
            shared = ", ".join(sorted(set(keys) & set(targets[n])))
            info["retrieved"][n] += 1
            info["shared"].setdefault(n, Counter())[shared] += 1
    return report


def transfer(digests):
    rows = archive.raw("carry")
    require(lab.digest(lab.dump(rows)) == digests["carry"], "逐批证明记录不一致")
    rounds = [carry.read("layer.json"), *carry.read("rounds.json")]
    boxes = []
    duplicates = set()
    for i, meta in enumerate(rounds, 1):
        skip = {n for n, _ in meta["overlap"]}
        duplicates.update(skip)
        box = [[r["root"], r["name"]] for r in rows if r["round"] == i]
        require(len(box) == meta["parts"]["layer"]["count"] - (len(skip) if i > 1 else 0) and
                all(g in meta["modules"] and (i == 1 or n not in skip) for g, n in box), "复用题单错误")
        boxes.append(box)
    require(lab.digest(lab.dump(boxes)) == digests["carry_split"], "逐批题单与独立清单不符")
    carry.validate(rows, boxes, duplicates)
    first_round(rows, archive.raw("open-default-layer"))
    keys = archive.raw("carry-keys")
    require(lab.digest(lab.dump(keys)) == digests["carry-keys"], "检索签名与记录不符")
    report = carry.summary(rows)
    for i, stats in audit_index(rows, keys, duplicates).items():
        require(sum(stats["changed"].values()) == report[i]["growing"]["changed"], "检索变化的分母不符")
        report[i]["retrieval"] = stats
    return report


def replay_hits(env, groups, rows):
    """仅传入题名。入库时使用重建的证明，逐行比较所有组，包含因检索变化丢失的题。"""
    expected = [r for r in rows if any(carry.solved(r[a]) for a in carry.ARMS)]
    names = json.dumps([r["name"] for r in expected], ensure_ascii=False)
    args = dict(env, PROOFGARDEN_NAMES=names, PROOFGARDEN_DEMO="")
    command = carry.program(groups, True, hits_only=True)
    actual = pilot.records(pilot.invoke(args, "--stdin", source=command, timeout=3 * 3600))["carry"]
    require(actual == expected, "跨批命中题的独立重验不符")
    return len(actual)


def recheck_rounds(mathlib):
    with tempfile.TemporaryDirectory(prefix="proofgarden-rounds-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, ("Scope", "Engine", "Trial", "Layer", "Carry"))
        env = search.environment(build, mathlib)
        groups, boxes, manifest = carry.inventory(env, mathlib)
        require(manifest == carry.read("rounds.json") and
                lab.digest(lab.dump(boxes)) == carry.read("premises.json")["carry_split"],
                "跨批复验的题单发生变化")
        require(carry.signature_keys(env, groups) == archive.raw("carry-keys"), "题面的检索常量集合改变")
        count = replay_hits(env, groups, archive.raw("carry"))
        print("[完成] 四批共", count, "道命中题及之前各批的入库证明")


def overtime(env):
    """只复验最大预算时恰好一方成功的题，独立于原始计分。"""
    rows = archive.raw("open-default-mathlib")
    arms = ("base", "support")
    different = {r["name"]: r for r in rows if
                 search.solved(r, "base", archive.CAP) != search.solved(r, "support", archive.CAP)}
    events = pilot.records(pilot.invoke(env, "Search/Overtime.lean"))["extended"]
    require(len(events) == len(different) and {e["name"] for e in events} == different.keys(),
            "加倍预算的题单与分歧题不符")
    for event in events:
        row = different[event["name"]]
        for arm in arms:
            cost = event[arm]
            require((cost if cost <= archive.CAP else None) == archive.hit_time(row[arm]) and
                    (cost <= archive.CAP or row[arm]["status"] == "budget"), "加倍预算的首次成功与原轨迹不符")
        print("[完成]", event["name"], "基线", event["base"], "覆盖前置", event["support"], "展开项相同")


def recheck(mathlib, layer, *, primary=False):
    part_names = ("layer",) if layer else ("mathlib",) if mathlib else ("pilot", "confirm")
    with tempfile.TemporaryDirectory(prefix="proofgarden-premises-") as tmp:
        build = Path(tmp)
        modules = ("Scope", "Engine", "Trial") + (("Layer",) if layer else ())
        search.compile_modules(build, modules)
        env = search.environment(build, layer or mathlib)
        parts, roots = search.layer_split(env, layer) if layer else (search.split(env, mathlib), ())
        if primary:
            short = archive.raw("primary-256")
            for i in range(0, len(short), 32):
                actual = search.search_batch(env, parts["layer"][i:i+32], unfold=True,
                                             budget=256, try_locals=True, layer=roots)
                require(actual == short[i:i+32], f"第 {i+1} 题起的主预算复验不符")
            print("[完成] 主预算下五组全部", len(short), "道题，包含未解题")
            return
        if mathlib:
            overtime(env)
        for part in part_names:
            for mode in archive.MODES:
                for policy in POLICIES if layer else ("open",):
                    tag = key(part, mode, policy)
                    expected = [r for r in archive.raw(tag) if any(carry.solved(r[a]) for a in search.ARMS)]
                    hits = {r["name"] for r in expected}
                    box = [item for item in parts[part] if item[1] in hits]
                    require(len(box) == len(expected), "命中题缺失")
                    for start in range(0, len(box), 32):
                        actual = search.search_batch(env, box[start:start+32], bool(mathlib),
                                                     unfold=mode == "default", try_locals=policy == "open",
                                                     layer=roots)
                        require(actual == expected[start:start+32], f"命中题重验不符 {tag} {start}")
                    print("[完成]", tag, len(box), "道逐组重验", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument("--json", action="store_true", help="输出五组与两种局部策略的逐项配对统计")
    choice.add_argument("--viewer", action="store_true", help="输出离线图的新增搜索记录")
    choice.add_argument("--check", action="store_true", help="核对题单、记录、检索、入库和第一批独立复验")
    choice.add_argument("--recheck", action="store_true", help="用 Lean 重验新增批次中至少一组成功的题")
    target = cli.add_mutually_exclusive_group()
    target.add_argument("--mathlib", type=Path, help="重验原六个 Mathlib 模块")
    target.add_argument("--layer", type=Path, help="重验新增的 47 个模块")
    target.add_argument("--primary", type=Path, help="按 256 次预算重放主实验五组全部题目")
    target.add_argument("--rounds", type=Path, help="重建四批中任一组成功的题及入库证明")
    args = cli.parse_args()
    if (args.mathlib or args.layer or args.rounds or args.primary) and not args.recheck:
        cli.error("选择复验语料时须指定 --recheck")
    digests = {**carry.read("replay.json"), **carry.read("premises.json")}
    outcomes = comparison(digests)
    primary = primary_replay(digests)
    results = transfer(digests)
    if args.recheck:
        if args.rounds:
            return recheck_rounds(args.rounds)
        return recheck(args.mathlib, args.primary or args.layer, primary=bool(args.primary))
    if args.json:
        print(lab.dump({"comparison": outcomes, "primary": primary, "transfer": results}), end="")
    elif args.viewer:
        print(viewer_text(), end="")
    elif args.check:
        require(VIEWER.read_text(encoding="utf-8") == viewer_text(), "离线图的新增记录不符")
        print("[完成] 两种局部策略、四批证明的引用关系、首批独立回放和离线图")
    else:
        print("setting                n  cap   screened B/S     open B/S    +    -  gained with helper")
        for name, item in outcomes.items():
            for n in search.BUDGETS:
                b, a = (item[p]["budgets"][str(n)] for p in POLICIES)
                s = a["support"]
                print(f'{name:20} {item["total"]:4} {n:4} {b["base"]["solved"]:7} {b["support"]["solved"]:4}'
                      f' {a["base"]["solved"]:8} {s["solved"]:4} {len(s["gained"]):4} {len(s["lost"]):4}'
                      f' {len(s["gained"]) - len(s["gained_without_helper"]):8}')
        print("round total base seed growing changed used + - chains strict")
        for i, r in results.items():
            g = r["growing"]
            print(i, r["count"], *(r[a]["solved"] for a in carry.ARMS), g["changed"], g["used"],
                  len(g["gained"]), len(g["lost"]), len(r["chains"]), len(r["strict_chains"]))


if __name__ == "__main__":
    main()
