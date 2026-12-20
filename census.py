"""对每组、每题的最少调用证明去重重放，独立统计表达式和证明项。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import controls
import forge
import lab
import transfer

SNAPSHOT = controls.FOLDER / "census.json"
PREFIX = "import Forge.Count\nimport Forge.Candidates\nimport Transfer.Model\n" + forge.PRELUDE


def inputs():
    own = [Path(__file__), controls.FOLDER / "CENSUS.md"]
    earlier = [controls.SNAPSHOT / s for s in ("plan.json", "Candidates.lean", "measured.json")]
    return {**controls.fingerprint(), **{str(f.relative_to(lab.ROOT)): lab.digest(f.read_text(encoding="utf-8"))
                                        for f in own + earlier}}


def generate(batch, rules):
    # 每个目标各自去重，保留所有库到实际声明的映射。
    sources = [PREFIX]
    expected = []
    owners = [[] for _ in rules]
    for name, statement, tree, facts in batch:
        variants = {}
        for index, pair in enumerate(rules):
            count, body = forge.plan(tree, facts, pair)
            uses = re.findall(r"\bpacked_([rsx]+)\b", body)
            if not set(uses) <= pair.keys():
                raise ValueError("出现库外模板")
            if body not in variants:
                alias = f"{name}_v{len(variants)}"
                variants[body] = len(expected)
                sources.append("\n" + statement.replace("theorem " + name, "theorem " + alias, 1)
                               + " :=\n  " + body + "\n")
                expected.append((alias, count, uses, len(body.encode("utf-8"))))
            pos = variants[body]
            if expected[pos][1] != count:
                raise ValueError("同一证明计数不一致")
            owners[index].append((pos, int(name.split("_")[2]), statement + " :=\n  " + body + "\n"))
    sources += ["#count_proof " + row[0] + "\n" for row in expected]
    return "".join(sources), expected, owners


def verify(expected, reports):
    metrics = []
    for (name, calls, uses, size), report in zip(expected, reports, strict=True):
        measured = report["footprint"]
        used = {d for d in report["audit"]["dependencies"] if d.startswith("Garden.packed_")}
        if (report["name"] != name or not set(report["audit"]["axioms"]) <= lab.AXIOMS
                or used != {"Garden.packed_" + p for p in uses}
                or measured["calls"] != calls or measured["packed"] != len(uses)):
            raise ValueError("实测证明与规划不符 " + name)
        metrics.append({**measured, "bytes": size})
    return metrics


def record(batch, rules):
    source, expected, owners = generate(batch, rules)
    metrics = verify(expected, lab.lean(source))
    pairs = []
    for mapping in owners:
        totals = Counter()
        by_size = [0] * 4
        for index, size, _ in mapping:
            totals.update(metrics[index])
            by_size[size-4] += metrics[index]["calls"]
        pairs.append({"total": dict(totals), "bySize": by_size,
                      "proofs": lab.digest("".join(x[2] for x in mapping))})
    return {"source": lab.digest(source), "unique": len(expected), "pairs": pairs}


def aggregate(records, plan, measured):
    pairs = []
    original = measured["base"]["total"]["calls"]
    sizes = [2*sum(map(len, forge.shapes(n))) for n in range(4, 8)]
    if sum(sizes) != original or len(records) != 226 or len(plan["pairs"]) != 132:
        raise ValueError("枚举范围错误")
    for i, choice in enumerate(plan["pairs"]):
        chunks = [r["pairs"][i] for r in records]
        total = sum((Counter(b["total"]) for b in chunks), Counter())
        by_size = [baseline - sum(b["bySize"][j] for b in chunks) for j, baseline in enumerate(sizes)]
        if original-total["calls"] != choice["saved"] or by_size != choice["bySize"]:
            raise ValueError("逐规模实测与前缀算法不一致")
        for key, reference in [("learned", plan["learned"]), ("oracle", plan["pairs"][0])]:
            if choice == reference and dict(total) != measured[key]["total"]:
                raise ValueError("不同引理环境中的计量不一致")
        pairs.append({"patterns": choice["patterns"], "total": dict(total),
                      "proofs": lab.digest("".join(b["proofs"] for b in chunks))})
    return {"pairs": pairs, "unique": sum(r["unique"] for r in records),
            "sources": [r["source"] for r in records]}


def cached(path, key):
    try:
        obj = json.loads(path.read_text(encoding="utf-8"))
        if obj["hash"] == lab.digest(key + lab.dump(obj["record"])):
            return obj["record"]
    except (FileNotFoundError, ValueError, TypeError, KeyError):
        pass
    return None


def run(fresh=False, pilot=False, export=None):
    before = inputs()
    info = controls.reference()
    version = lab.execute(["lean", "--version"]).strip()
    if version != info["lean"]:
        raise ValueError("编译器不匹配")
    key = lab.digest(lab.dump(before) + version)
    root = lab.ROOT / ".runs" / ("census-" + key[:16])
    plan = json.loads((controls.SNAPSHOT / "plan.json").read_text(encoding="utf-8"))
    if plan != {"inputs": controls.fingerprint(), **controls.comparison(info)}:
        raise ValueError("输入和规划不一致")
    measured = json.loads((controls.SNAPSHOT / "measured.json").read_text(encoding="utf-8"))
    lab.execute(["lake", "build"])
    transfer.build()
    files = controls.make_rules(plan)
    source = controls.SNAPSHOT / "Candidates.lean"
    if files["Candidates.lean"] != source.read_text(encoding="utf-8"):
        raise ValueError("候选引理源码已改变")
    controls.compile_helper(controls.FOLDER / "Count.lean", "Count")
    controls.compile_helper(source, "Candidates")
    rules = [{p: forge.parse(p) for p in row["patterns"]} for row in plan["pairs"]]
    cases = list(forge.targets())
    if len(cases) != 21696 or info["batch"] != 96:
        raise ValueError("目标集合错误")

    def stable():
        if before != inputs():
            raise ValueError("重放期间输入变动")

    records = []
    for i, start in enumerate(range(0, len(cases), info["batch"])):
        stable()
        path = root / f"part_{i:03}.json"
        cache_key = f"{key}:{i}:"
        row = None if fresh else cached(path, cache_key)
        if row is None:
            row = record(cases[start:start+info["batch"]], rules)
            stable()
            lab.atomic(path, lab.dump({"record": row, "hash": lab.digest(cache_key + lab.dump(row))}))
        records.append(row)
        if i == 0 or (i+1) % 10 == 0 or i == 225:
            print("[完成]", i+1, "/ 226 批，累计", sum(x["unique"] for x in records), "个声明", flush=True)
        if pilot:
            return
    result = {"inputs": before, **aggregate(records, plan, measured["measurements"])}
    stable()
    if lab.execute(["lean", "--version"]).strip() != version:
        raise ValueError("编译器发生变化")
    if export:
        with export.open("x", encoding="utf-8") as out:
            out.write(lab.dump(result))
    elif SNAPSHOT.read_text(encoding="utf-8") != lab.dump(result):
        raise ValueError("全部组合核验与快照不一致")
    print("[完成] 132 组全部证明覆盖，共", result["unique"], "个去重声明")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fresh", action="store_true")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--pilot", action="store_true", help="仅做第一批")
    mode.add_argument("--export", type=Path, help="写入一个新文件")
    run(**vars(cli.parse_args()))
