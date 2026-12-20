"""只在检索后添加操作结构筛选，对相同目录重跑并独立验收。"""
import argparse
import json
from pathlib import Path

import arena
from arena import DIR, ROOT, LIMITS, require
import arena_report
import lab

SNAPSHOT = DIR / "filtered"

# 插在原检索之后。使用定理的类型作为匹配模式，名字只标识适用范围。
BRANCH = """  let mut kept := #[]
  let mut checks := 0
  let mut visits := 0
  for hit in hits do
    if hit.name.toString.startsWith "Garden.packed_" then
      let (accept, cost) ← Garden.Match.check hit.name target
      if cost > 0 then checks := checks + 1
      visits := visits + cost
      if accept then kept := kept.push hit
    else
      kept := kept.push hit
  let hits := kept
"""


def engine(src):
    anchor = "  let hits := retrieve facts target\n"
    goal = '    ("goal", toJson before), ("found",'
    require(src.count(anchor) == 1 and src.count(goal) == 1, "搜索器插入位置有变动")
    modified = src.replace(anchor, anchor+BRANCH).replace(
        goal, '    ("screen", toJson #[checks, visits]),\n'+goal)
    return "import Arena.Match\n" + modified


def inputs():
    paths = [Path(__file__), DIR/"FILTER.md", DIR/"Match.lean", DIR/"Counterexample.lean",
             ROOT/"arena_report.py"]
    return {**arena.inputs(),
            **{str(f.relative_to(ROOT)): lab.digest(f.read_text(encoding="utf-8")) for f in paths}}


def build(folder):
    lab.execute(["lake", "build"])
    lib = ROOT/".lake/build/lib/Arena"
    lib.mkdir(exist_ok=True, parents=True)
    for name in ("Match","Model"):
        lab.execute(["lean","-o",str(lib/(name+".olean")),f"Arena/{name}.lean"])
    ax = lab.execute(["lean","Arena/Counterexample.lean"])
    require("safe_whole_bad_parts" in ax and "sorryAx" not in ax and "warning:" not in ax,
            "反例验收失败")
    src = folder/"Filtered.lean"
    lab.atomic(src, engine((ROOT/"Reuse/Search.lean").read_text(encoding="utf-8")))
    lab.execute(["lean","-o",str(lib/"Filtered.olean"),str(src)])


def paired(group, batch):
    samples = []
    for budget in LIMITS:
        src = arena.experiment(group,batch,budget)
        require(src.startswith("import Reuse.Search\n"), "原脚本导入变化")
        rows = lab.lean("import Arena.Filtered\n"+src.removeprefix("import Reuse.Search\n"))
        arena.validate(group,batch,budget,rows)
        samples.append(rows)
    for a, b in zip(*samples, strict=True):
        arena.compare(a,b,LIMITS[0])
    return samples[-1]


def compact(row):
    summary = arena.compact(row)
    for k, n in zip(("short","long"), LIMITS, strict=True):
        costs = [e["screen"] for e in row["events"][:n] if "found" in e]
        require(all(0 <= checks <= visits for checks, visits in costs), "结构检查计数错误")
        summary[k]["checks"] = sum(p[0] for p in costs)
        summary[k]["visits"] = sum(p[1] for p in costs)
    return summary


def normalize(row):
    # 基线下没有模板。对 late 擦掉候选中多出来的模板，剩下的检索与动作应完全相同。
    events = []
    for event in row["events"]:
        if "found" in event:
            base = {k:v for k,v in event.items() if k != "screen"}
            base["found"] = [s for s in event["found"] if not s.startswith("Garden.packed_")]
            events.append(base)
        else:
            events.append(event)
    return {**row, "events":events}


def check_reference(raw, previous):
    for g in ("base","late"):
        for r, old in zip(raw[g],previous["rows"]["base"],strict=True):
            require(arena.compact(normalize(r)) == old, "对照动作或结果改变 "+r["id"])
    for x, y in zip(previous["rows"]["late"], previous["rows"]["base"], strict=True):
        require(x["proof"] == y["proof"] and not x["long"]["tried"], "后置组行为超出预期")


def snapshot(previous):
    base = SNAPSHOT
    result = json.loads((base/"results.json").read_text(encoding="utf-8"))
    require(result["inputs"] == inputs() and result["lean"] == previous["lean"], "结构筛选输入不匹配")
    require(result["original"] == lab.digest(lab.dump(previous["rows"])), "对照组发生变化")
    data = previous["cases"]
    rows = result["rows"]
    require(set(rows) == set(arena.GROUPS), "结构筛选有组别缺失")
    require(result["stats"] == arena.summarize(data, rows), "统计结果不匹配")
    for g, records in rows.items():
        arena_report.validate_metrics(records)
        for r in records:
            for x in (r["short"],r["long"]):
                require(0 <= x["checks"] <= x["visits"], "访问计数不匹配")
        script = arena.replay(g, data, [{"id":r["id"],"audit":r["long"]["solved"],
                                         "script":r["proof"]} for r in records])
        require(script == (base/(g+".lean")).read_text(encoding="utf-8"), "筛选后重放脚本不一致")
    require(set(result["examples"]) == set(arena.GROUPS), "缺少筛选轨迹")
    for g, sample in result["examples"].items():
        index = {r["id"]: r for r in rows[g]}
        require([r["id"] for r in sample] == [r["id"] for r in previous["examples"][g]], "示例未配对")
        for r in sample:
            require(compact(r) == index[r["id"]], "结构筛选示例不一致")
    return result


def run(fresh=False, export=None, pilot=False):
    before = inputs()
    version = lab.execute(["lean", "--version"]).strip()
    seed = lab.digest(lab.dump(before)+version)
    root = ROOT/".runs"/("filter-"+seed[:16])
    arena.check_sources()
    build(root)
    data = arena.cases()
    files, raw, table = {}, {}, {}

    def stable():
        require(inputs() == before, "筛选器或实验输入发生变化")

    for g in arena.GROUPS:
        rows = []
        for start in range(0,len(data),arena.CHUNK):
            stable()
            batch = data[start:start+arena.CHUNK]
            path = root/f"{g}-{start:03}.json"
            key = f"{seed}:{g}:{start}:"
            part = None if fresh else arena.read_batch(path,key,g,batch)
            if part is None:
                part = paired(g,batch)
                stable()
                lab.atomic(path,lab.dump({"rows":part,"checksum":lab.digest(key+lab.dump(part))}))
            rows.extend(part)
            if pilot:
                break
        script = arena.replay(g, data[:len(rows)], rows)
        lab.verify_proofs(script, rows)
        files[g+".lean"] = script
        raw[g] = rows
        table[g] = [compact(r) for r in rows]
        print("[完成]",g, [arena.total(table[g], key)["solved"] for key in ("short","long")],flush=True)
    if pilot:
        return
    old = arena_report.snapshot()
    require(version == old["lean"], "原始搜索编译器不同")
    check_reference(raw,old)
    keys = {r["id"] for r in old["examples"]["base"]}
    sample = {g:[r for r in rows if r["id"] in keys] for g,rows in raw.items()}
    files["results.json"] = lab.dump({"inputs":before,"lean":version,"rows":table,
                                     "stats":arena.summarize(data,table),"examples":sample,
                                     "original":lab.digest(lab.dump(old["rows"]))})
    stable()
    require(version == lab.execute(["lean", "--version"]).strip(), "编译器版本变化")
    if export:
        export.mkdir(parents=True,exist_ok=False)
        for k,v in files.items():
            lab.atomic(export/k,v)
    else:
        for k,v in files.items():
            require(v == (SNAPSHOT/k).read_text(encoding="utf-8"), k+" 的筛选版本不一致")
    print("[完成] 结构筛选、原始对照核对与独立重放")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fresh",action="store_true")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--export",type=Path)
    mode.add_argument("--pilot",action="store_true")
    run(**vars(cli.parse_args()))
