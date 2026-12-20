"""对相同通过率的四组做本地计量，验证每份轨迹与先前实验一致。"""
import argparse
import json
from pathlib import Path
from statistics import median

import arena
from arena import require
import arena_filter
import arena_report
import lab

ARMS = {"A": ("base",False), "B": ("early",False), "C": ("early",True), "D": ("largeFirst",True)}
ORDER = ["ABDC", "BCAD", "CDBA", "DACB"] * 2
FIELDS = ["searchHB","auditHB","searchNS","auditNS"]
SNAPSHOT = arena.DIR/"timing.json"


def inputs():
    paths = [Path(__file__), arena.DIR/"TIMING.md", arena.SNAPSHOT/"results.json",
             arena_filter.SNAPSHOT/"results.json"]
    return {**arena_filter.inputs(),
            **{str(f.relative_to(lab.ROOT)):lab.digest(f.read_text(encoding="utf-8")) for f in paths}}


def trial(key, batch, expected):
    group, screen = ARMS[key]
    source = arena.experiment(group,batch,arena.LIMITS[1])
    if screen:
        source = source.replace("import Reuse.Search\n","import Arena.Filtered\n")
    src = source.replace("set_option garden.induct 0\n",
                         "set_option garden.induct 0\nset_option garden.measure true\n")
    lines = lab.execute(["lean","-j1","--stdin"],source=src).splitlines()
    require(not any("warning:" in line for line in lines), "计量存在编译警告")
    rows = [json.loads(s[7:]) for s in lines if s.startswith("GARDEN ")]
    counters = [json.loads(s[8:]) for s in lines if s.startswith("MEASURE ")]
    for item, r, prior, reading in zip(batch,rows,expected,counters,strict=True):
        require(item["id"] == reading["id"] == r["id"] == prior["id"], "计量顺序变化")
        require(r["audit"] and lab.digest(lab.dump(r)) == prior["trace"], "搜索轨迹变化 "+r["id"])
    return [[c[k] for k in FIELDS] for c in counters]


def summarize(samples, size):
    require(len(samples) == len(ORDER), "计量轮数不对")
    all_totals = {key: [] for key in ARMS}
    for run, order in zip(samples, ORDER, strict=True):
        require([r["key"] for r in run] == list(order), "计量组别顺序错误")
        for entry in run:
            rows = entry["values"]
            require(len(rows) == size and all(len(row)==len(FIELDS) and
                    all(type(v) is int and v > 0 for v in row) for row in rows), "原始计数不完整")
            sums = {name:sum(row[j] for row in rows) for j,name in enumerate(FIELDS)}
            sums["totalNS"] = sums["searchNS"] + sums["auditNS"]
            sums["totalHB"] = sums["searchHB"] + sums["auditHB"]
            all_totals[entry["key"]].append(sums)
    return {key:{k:{"min":min(v), "median":median(v), "max":max(v)}
                 for k in rows[0] for v in [[r[k] for r in rows]]} for key,rows in all_totals.items()}


def verify():
    record = json.loads(SNAPSHOT.read_text(encoding="utf-8"))
    require(record["inputs"] == inputs() and record["fields"] == FIELDS, "计量输入不一致")
    require(record["ids"] == [c["id"] for c in arena.cases()], "计量目标不一致")
    require(record["summary"] == summarize(record["samples"],len(record["ids"])), "统计量不一致")
    return record


def run(path, pilot=False):
    before = inputs()
    standard = arena_report.snapshot()
    screened = arena_filter.snapshot(standard)
    version = lab.execute(["lean","--version"]).strip()
    require(version == standard["lean"], "工具链不同")
    arena_filter.build(lab.ROOT/".runs"/"clock")
    data = standard["cases"]
    samples = []
    for i, order in enumerate(ORDER):
        entries = []
        for key in order:
            group, filtered = ARMS[key]
            records = (screened if filtered else standard)["rows"][group]
            require(all(r["long"]["solved"] for r in records), "样本通过率不一致")
            counters = []
            for start in range(0,len(data),arena.CHUNK):
                end = start+arena.CHUNK
                counters.extend(trial(key,data[start:end],records[start:end]))
                if pilot:
                    break
            entries.append({"key":key, "values":counters})
            require(before == inputs(),"计量期间输入变化")
            print("[完成] 第",i+1,"轮",key,len(counters),"题",flush=True)
        samples.append(entries)
        if pilot:
            return
    summary = summarize(samples,len(data))
    result = {"inputs":before, "lean":version, "fields":FIELDS, "ids":[c["id"] for c in data],
              "samples":samples, "summary":summary}
    require(before == inputs() and lab.execute(["lean","--version"]).strip() == version,
            "计量期间输入或编译器变化")
    with path.open("x",encoding="utf-8") as output:
        output.write(lab.dump(result))
    return summary


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--export", type=Path, help="执行八轮新计量并写入新文件")
    mode.add_argument("--pilot", action="store_true", help="只检查四组第一批")
    args = cli.parse_args()
    summary = run(args.export,args.pilot) if args.export or args.pilot else verify()["summary"]
    if summary:
        print("组别  搜索毫秒  审计毫秒  合计毫秒  合计原始 Heartbeats")
        for g, s in summary.items():
            print(g, *(round(s[f]["median"]/1e6,2) for f in ("searchNS","auditNS","totalNS")),
                  s["totalHB"]["median"])
