"""在搜索完成后，单独检查 Mathlib 原证明直接提到哪些早期定理。"""
import argparse
import json
from pathlib import Path
import tempfile

import branch_report
import carry
import lab
import pilot
from pilot import require
import reach
import search
import search_report as archive

MODULES = (*reach.MODULES, "Citations")


def manifests():
    return [carry.read("layer.json"), *carry.read("rounds.json")]


def imports_in_graph(edges, roots):
    """未入选的既有模块在第一批之前已经导入，只需保留四批之间的边。"""
    return {name: sorted(set(deps) & roots) for path, deps in edges
            if (name := path.removesuffix(".lean").replace("/", ".")) in roots}


def collect(env, mathlib, rows, skip):
    groups = reach.prepare(env, mathlib)
    roots = [root for group in groups for root in group]
    _, edges = search.module_inventory(env, mathlib)
    imports = imports_in_graph(edges, set(roots))
    header = "import Search.Citations\n" + "".join(f"import {n}\n" for n in (*pilot.EXTERNAL, *roots))
    layers = "#[" + ", ".join(carry.names(g) for g in groups) + "]"
    catalog, data = None, []
    for stage in reach.ROUNDS:
        past, targets = reach.selection(rows, skip, stage, "force")
        args = dict(env, PROOFGARDEN_HISTORY=lab.dump([r["name"] for r in past]),
                    PROOFGARDEN_NAMES=lab.dump([r["name"] for r in targets]))
        program = header + f"set_option maxHeartbeats 0 in\nrun_meta Search.Citations.replay {layers} {stage}\n"
        events = pilot.records(pilot.invoke(args, "--stdin", source=program, timeout=3600))
        eligible, = events["catalog"]
        graph, = events["imports"]
        require(len(graph) == len(roots) and dict(graph) == imports, "编译产物和源码导入图不同")
        require(catalog is None or eligible == catalog, "不同轮次的原名清单不一致")
        catalog = eligible
        require(events["admitted"] == [{"name": r["name"], "outcome": r["growing"]} for r in past],
                "重建库与冻结历史不符")
        data.extend(events["citations"])
    return {"catalog": catalog, "imports": imports, "rows": data}


def inventory(data, groups):
    levels = {root: i for i, g in enumerate(groups, 1) for root in g["modules"]}
    edges = data["imports"]
    require(edges.keys() == levels.keys(), "导入图缺少模块")
    visible = {}
    for root in sorted(levels, key=levels.get):
        parents = edges[root]
        require(parents == sorted(set(parents)) and all(p in visible and levels[p] < levels[root]
                                                        for p in parents), "模块依赖必须指向更早的批次")
        visible[root] = set(parents).union(*(visible[p] for p in parents))
    catalog = data["catalog"]
    owners = {name: root for root, name in catalog}
    require(len(owners) == len(catalog) and all(r in levels for r in owners.values()), "原名有重合或来源越界")
    for i, group in enumerate(groups, 1):
        block = sorted(([r, n] for n, r in owners.items() if levels[r] == i),
                       key=lambda p: (lab.digest(search.PREFIX + p[1]), p[1]))
        expected = group["parts"]["layer"]
        require(len(block) == expected["count"] and lab.digest(lab.dump(block)) == expected["sha256"],
                "原名清单与分层存档不符")
    return levels, visible, owners


def check_row(row, root, levels, visible, owners, stored):
    """按精确名称对照两份集合，只有证明项中的已入库名字进入替换。"""
    for field in ("type", "value"):
        refs = row[field]
        require(isinstance(refs, list) and refs == sorted(set(refs)), "直接引用排序错误或重复")
        for source in refs:
            require(source != row["name"] and source in owners, "引用自身或目录以外的定理")
            parent = owners[source]
            require(parent == root or (parent in visible[root] and levels[parent] < levels[root]),
                    "引用了原模块不可见的定理")
    expected = sorted(stored.intersection(row["value"]))
    require(row["replaced"] == expected and type(row["originalHash"]) is int, "替换名单或原始证明摘要不符")
    for key in ("aliasHash", "expandedHash"):
        require((type(row.get(key)) is int) if expected else key not in row, "替换前后的证明摘要不完整")


def validate(data, rows, skip):
    levels, visible, owners = inventory(data, manifests())
    targets = [r for r in rows if r["round"] > 1]
    require([r["name"] for r in data["rows"]] == [r["name"] for r in targets], "后续 691 道题的名单或顺序有误")
    libraries = {i: {r["name"] for r in reach.selection(rows, skip, i, "force")[0]} for i in reach.ROUNDS}
    require(all(owners[r["name"]] == r["root"] and levels[r["root"]] == r["round"] for r in rows),
            "题目来源模块改变")
    for old, row in zip(targets, data["rows"], strict=True):
        check_row(row, old["root"], levels, visible, owners, libraries[old["round"]])
    return levels, visible, owners, libraries


def replay(mathlib=None):
    with tempfile.TemporaryDirectory(prefix="proofgarden-citations-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, MODULES)
        env = search.environment(build, mathlib)
        pilot.invoke(env, "Search/CitationChecks.lean")
        if not mathlib:
            return None
        rows, skip = reach.inputs()
        data = collect(env, mathlib, rows, skip)
        validate(data, rows, skip)
        return data


def branch_matches():
    """事后只对照精确的题目与来源对，位置数和候选尝试次数留在原分叉报告中。"""
    batches = branch_report.load(carry.read("branch.json"))
    return {row["name"]: {past[m["index"]]["name"] for n in row["nodes"] for m in n["stored"]["matches"]}
            for batch in batches.values() for _, row, past in batch}


def classify(old, row, skip, matched, levels, visible, owners, libraries):
    stage = old["round"]
    stored = libraries[stage]
    fetched = stored.intersection(old["growing"]["retrieved"])
    require(matched <= stored, "分叉匹配中出现尚未重建的定理")
    same = {n for n in set(row["value"] + row["type"]) if levels[owners[n]] == stage}
    sets = {}
    for field, refs in (("value", set(row["value"])), ("type", set(row["type"])),
                        ("both", set(row["value"]) & set(row["type"]))):
        earlier = refs - same
        representatives = earlier - skip
        sets[field] = {
            "same_round": refs & same, "earlier": earlier, "overlap": earlier & skip,
            "representative": representatives, "unreconstructed": representatives - stored,
            "stored": earlier & stored, "retrieved": earlier & fetched, "matched": earlier & matched,
        }
    available = {n for n in stored if owners[n] in visible[old["root"]]}
    return {"target": old["name"], "round": stage, "missed": not carry.solved(old["base"]),
            "pool": {"stored": stored, "visible": available, "retrieved": fetched,
                     "visible_retrieved": available & fetched}, **sets}


def summarize(items):
    def counts(field, name):
        sources = [r[field][name] for r in items]
        return {"pairs": sum(map(len, sources)), "targets": sum(bool(s) for s in sources),
                "sources": len(set().union(*sources))}
    result = {"targets": len(items)}
    for field in ("pool", "value", "type", "both"):
        result[field] = {key: counts(field, key) for key in items[0][field]}
    return result


def report(data):
    rows, skip = reach.inputs()
    context = validate(data, rows, skip)
    matches = branch_matches()
    later = [r for r in rows if r["round"] > 1]
    items = [classify(old, r, skip, matches.get(r["name"], set()), *context)
             for old, r in zip(later, data["rows"], strict=True)]
    require(set(matches) == {r["target"] for r in items if r["missed"]}, "原分叉未解清单发生变化")
    result = {}
    for stage in (*reach.ROUNDS, "total"):
        part = [r for r in items if stage == "total" or r["round"] == stage]
        result[str(stage)] = {"all": summarize(part), "missed": summarize([r for r in part if r["missed"]])}
    result["substitutions"] = [
        {"target": r["target"], "source": n, "round": r["round"], "missed": r["missed"],
         "retrieved": n in r["value"]["retrieved"], "matched": n in r["value"]["matched"]}
        for r in items for n in sorted(r["value"]["stored"])]
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--smoke", action="store_true", help="在合成题上检查重复引用、类型和替换")
    mode.add_argument("--check", action="store_true", help="核对存档、题单、导入方向和引用关系")
    mode.add_argument("--json", action="store_true", help="按批次输出引用对、来源与目标题数")
    mode.add_argument("--name", help="显示目标题的原始引用及替换记录")
    mode.add_argument("--recheck", type=Path, metavar="MATHLIB", help="重建全部原证明记录并核对替换")
    mode.add_argument("--run", type=Path, metavar="MATHLIB", help="独立生成完整引用记录")
    args = cli.parse_args()
    if args.smoke:
        replay()
        print("[完成] 重复引用、仅题面引用和保留未入库来源的证明替换")
        return
    if args.run:
        data = replay(args.run)
        print(lab.dump({"data": data, "sha256": lab.digest(lab.dump(data))}), end="")
        return
    data = archive.raw("citations")
    require(lab.digest(lab.dump(data)) == carry.read("citations.json")["citations"], "原始引用记录摘要不符")
    results = report(data)
    if args.recheck:
        require(replay(args.recheck) == data, "原证明引用或替换复验不符")
        print("[完成] 691 个原始证明、逐批重建库与全部直接替换")
    elif args.check:
        print("[完成] 691 题的直接引用、模块关系、重建和检索交集")
    elif args.name:
        hits = [r for r in data["rows"] if r["name"] == args.name]
        require(len(hits) == 1, "请输入第二至四批保留的题名")
        print(json.dumps(hits[0], ensure_ascii=False, indent=2))
    elif args.json:
        print(lab.dump(results), end="")
    else:
        print("round sample targets earlier_pairs stored_pairs stored_targets retrieved_pairs matched_pairs")
        for label in (*map(str, reach.ROUNDS), "total"):
            for sample, stats in results[label].items():
                val = stats["value"]
                print(label, sample, stats["targets"], val["earlier"]["pairs"], val["stored"]["pairs"],
                      val["stored"]["targets"], val["retrieved"]["pairs"], val["matched"]["pairs"])


if __name__ == "__main__":
    main()
