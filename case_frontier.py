"""仅按导入头和声明类型确定自主拆题的新题单。"""
import argparse
import json
from pathlib import Path
import tempfile

import carry
import lab
import pilot
from pilot import require
import reach
import search

MODULES = (*reach.MODULES, "Frontier")
SKIP = {"Lean", "Tactic", "Util", "Deprecated", "Testing", "Mathport"}


def layers(seen, edges):
    first = [n for n in search.next_modules(seen, edges) if n.split(".")[1] not in SKIP]
    next_seen = set(seen).union(first)
    data = [n for n in search.next_modules(next_seen, edges) if n.startswith("Mathlib.Data.")]
    return first, data


def headers(env, mathlib):
    """分批传入路径，确保每批都相对于首次研究的同一套已导入模块解析。"""
    paths = sorted(p.relative_to(mathlib).as_posix() for p in (mathlib / "Mathlib").rglob("*.lean"))
    edges = []
    prior = None
    digest = carry.read("layer.json")["prior"]
    program = search.source("Layer", pilot.EXTERNAL, "Search.Layer.inventory")
    for start in range(0, len(paths), 800):
        group = paths[start:start+800]
        args = dict(env, PROOFGARDEN_MATHLIB=str(mathlib.resolve()), PROOFGARDEN_HEADERS=json.dumps(group))
        row, = pilot.records(pilot.invoke(args, "--stdin", source=program))["inventory"]
        prior = sorted(row["prior"])
        require(lab.digest(lab.dump(prior)) == digest, "初始模块闭包改变")
        require([p for p, _ in row["edges"]] == group, "导入清单有遗漏")
        edges.extend(row["edges"])
    require(prior and len(edges) == 4845, "需要 Mathlib v4.12.0 的完整源码")
    return set(prior), edges


def inventory(env, mathlib):
    groups = reach.prepare(env, mathlib)
    prior, edges = headers(env, mathlib)
    prior.update(n for group in groups for n in group)
    first, extra = layers(prior, edges)
    require((len(first), len(extra)) == (33, 5), "新模块边界不同")
    roots = first + extra
    graph = {p.removesuffix(".lean").replace("/", "."): deps for p, deps in edges}
    source = carry.program([*groups, roots]).replace("import Search.Carry\n", "import Search.Frontier\n", 1)
    source += f"run_meta Search.Frontier.headers {carry.names(roots)}\n"
    result = pilot.records(pilot.invoke(env, "--stdin", source=source))
    expected = {n: graph[n] for n in roots}
    require(len(result["header"]) == len(roots) and dict(result["header"]) == expected,
            "选中模块的源码导入与编译产物不一致")
    require(len(result["split"]) == len(result["overlap"]) == len(groups)+1, "缺少批次记录")
    for i, prior_group in enumerate([carry.read("layer.json"), *carry.read("rounds.json")]):
        _, snapshot = search.partition(result["split"][i], groups[i], layer=True)
        require(all(prior_group[k] == v for k, v in snapshot.items()) and
                result["overlap"][i] == prior_group["overlap"], "新导入改变了旧题库存档")
    fresh, overlap = result["split"][-1], result["overlap"][-1]
    _, manifest = search.partition(fresh, roots, layer=True)
    dropped = {n for n, _ in overlap}
    keep = [p for p in fresh["eligible"] if p[1] not in dropped]
    require(len(keep) + len(dropped) == len(fresh["eligible"]), "去重名单越界")
    manifest.update(first=first, extra=extra, imports=expected, graph=lab.digest(lab.dump(edges)),
                    overlap=overlap, retained=len(keep), ordered=lab.digest(lab.dump(keep)))
    return groups + [roots], keep, manifest


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mathlib", type=Path)
    cli.add_argument("--check", action="store_true", help="对照已固定的新题单")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="proofgarden-frontier-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, MODULES)
        _, _, manifest = inventory(search.environment(build, args.mathlib), args.mathlib)
    if args.check:
        require(manifest == carry.read("frontier.json"), "自主拆题评估集有所改变")
        print("[完成] 导入图、签名、重合类型和新题单")
    else:
        print(json.dumps(manifest, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
