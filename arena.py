"""固定 Lean 搜索器和检索预算，比较不同模板库在新领域的真实搜索。"""
import argparse
import json
from pathlib import Path

import forge
import lab

ROOT = lab.ROOT
DIR = ROOT / "Arena"
SNAPSHOT = DIR / "evidence"
LIMITS = (40, 96)
CHUNK = 32
DOMAINS = {
    "tank": ("conserved", "pour", "exchange"),
    "pal": ("palindrome", "frame", "echoList"),
}
STEPS = tuple(f + "_ok" for _, a, b in DOMAINS.values() for f in (a, b))
BASIC = ("chain", "repeat_ok")
SMALL, LARGE = forge.shapes(2), forge.shapes(3)
HISTORY = ("rsxx", "srxrx")
PRIOR = ("ssxxx", "sxsxsxx")
GROUPS = {
    "base": (),
    "late": HISTORY,
    "early": HISTORY,
    "prior": PRIOR,
    "smallFirst": SMALL + LARGE,
    "largeFirst": LARGE + SMALL,
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def inputs():
    files = [Path(__file__), DIR/"Model.lean", DIR/"PROTOCOL.md", ROOT/"lab.py", ROOT/"forge.py",
             ROOT/"lakefile.toml", ROOT/"lake-manifest.json", ROOT/"lean-toolchain",
             *(ROOT/"Reuse"/(name+".lean") for name in ("Core", "Chain", "Repeat", "Search")),
             ROOT/"Forge/evidence/Packed.lean", ROOT/"Forge/controls/Best.lean",
             ROOT/"Forge/controls/Candidates.lean", ROOT/"Forge/controls/plan.json"]
    return {str(p.relative_to(ROOT)): lab.digest(p.read_text(encoding="utf-8")) for p in files}


def library(keys):
    return forge.library({key: forge.parse(key) for key in keys})


def check_sources():
    # 直接重建第三轮已经核验的模板，保证传给搜索器的定理没有被替换。
    for keys, path in [(HISTORY, "evidence/Packed.lean"), (PRIOR, "controls/Best.lean"),
                       (SMALL + LARGE, "controls/Candidates.lean")]:
        require(library(keys) == (ROOT/"Forge"/path).read_text(encoding="utf-8"), path+" 与重建结果不同")
    plan = json.loads((ROOT/"Forge/controls/plan.json").read_text(encoding="utf-8"))
    require(list(HISTORY) == plan["learned"]["patterns"] and list(PRIOR) == plan["pairs"][0]["patterns"],
            "模板选择偏离了原有对照")


def cases():
    words = forge.shapes(8)
    data = []
    for k in range(128):
        idx = (2*k+1)*len(words)//256
        word = words[idx]
        tree = forge.parse(word)
        variables = forge.binders(tree)
        quantifier = "∀" + variables + ", " if variables else ""
        for domain, (pred, first, second) in DOMAINS.items():
            leaf_ids = [pos for kind, pos, _ in forge.subtree(tree) if kind == "x"]
            ops = {pos: (first, second)[j % 2] for j, pos in enumerate(leaf_ids)}
            goal = quantifier + "Preserves " + pred + " " + forge.operation(tree, ops)
            data.append({"id": f"{domain}_{idx}", "goal": goal, "word": word})
    require(len({c["goal"] for c in data}) == 256, "固定题目有重复")
    return data


def catalog(group):
    packed = tuple("packed_" + key for key in GROUPS[group])
    order = BASIC + packed if group == "late" else packed + BASIC
    return ["Garden." + name for name in STEPS + order]


def prelude(group):
    # 两个全库组使用逐字相同的声明顺序，只有传给检索器的目录顺序不同。
    keys = GROUPS["smallFirst"] if group == "largeFirst" else GROUPS[group]
    model = (DIR/"Model.lean").read_text(encoding="utf-8").removeprefix("import Reuse.Core\n")
    return library(keys) + "\n" + model + "\nopen Garden\n"


def experiment(group, batch, budget):
    forbidden = ["packed_" + key for key in SMALL + LARGE if key not in GROUPS[group]]
    absent = forbidden + list(lab.HISTORY) + list(lab.FACTS)
    guard = "run_cmd do\n" + "".join(
        f'  if (← Lean.getEnv).contains `Garden.{name} then throwError "leak: {name}"\n' for name in absent)
    menu = ", ".join(catalog(group))
    commands = "".join(f'#probe "{c["id"]}" {budget} [{menu}] : {c["goal"]}\n' for c in batch)
    return "import Reuse.Search\n" + prelude(group) + "\nset_option garden.induct 0\n" + guard + commands


def validate(group, batch, budget, rows):
    require([r["id"] for r in rows] == [c["id"] for c in batch], "大小或题目顺序不一致")
    pool = set(catalog(group))
    for r in rows:
        events, audit = r["events"], r["audit"]
        require(0 < len(events) <= budget, "搜索预算错误")
        require(not r["limit"] or (len(events) == budget and not audit), "错误的停止条件")
        require(bool(r["script"]) == bool(audit), "证明与审计结果不一致")
        tried, path = set(), {}
        for e in events:
            if "found" in e:
                current = set(e["found"])
                require(current <= pool, "召回越界")
                path[e["depth"]] = current
            elif e["step"].startswith("apply "):
                name = e["step"][6:]
                # 回退后最近的检索可能属于子目标，检查同一深度的实际记录。
                require(name in path[e["depth"]], "尝试了本层未检索到的定理")
                tried.add(name)
        if audit:
            require(set(audit["axioms"]) <= lab.AXIOMS, "出现额外公理")
            used = {d for d in audit["dependencies"] if d.startswith("Garden.packed_") or d in pool}
            require(used <= tried, "证明项含有目录外或未尝试的依赖")


def paired(group, batch):
    short, long = (lab.lean(experiment(group, batch, b)) for b in LIMITS)
    for b, rows in zip(LIMITS, (short, long), strict=True):
        validate(group, batch, b, rows)
    for a, b in zip(short, long, strict=True):
        compare(a, b, LIMITS[0])
    return long


def compare(a, b, budget):
    require(a["id"] == b["id"] and a["events"] == b["events"][:budget], "两次运行的搜索前缀不同")
    if len(b["events"]) <= budget:
        require(a == b, "预算内的终态不同")
    else:
        require(a["limit"] and not a["audit"] and not a["script"], "小预算提前给出了答案")


def replay(group, data, rows):
    source = prelude(group)
    for case, row in zip(data, rows, strict=True):
        if row["audit"]:
            source += f'\ntheorem proof_{row["id"]} : {case["goal"]} := by\n'
            source += "".join("  " + step + "\n" for step in row["script"])
    return source


def metric(row, budget):
    events = row["events"][:budget]
    solved = bool(row["audit"]) and len(row["events"]) <= budget
    retrievals = [e for e in events if "found" in e]
    attempts = [e for e in events if "step" in e]
    uses = [n for n in row["audit"]["dependencies"] if n.startswith("Garden.packed_")] if solved else []
    return {
        "solved": int(solved), "cost": len(events), "retrievals": len(retrievals),
        "attempts": len(attempts), "failed": sum(e["error"] is not None for e in attempts),
        "found": int(any(n.startswith("Garden.packed_") for e in retrievals for n in e["found"])),
        "tried": int(any(e["step"].startswith("apply Garden.packed_") for e in attempts)),
        "used": int(bool(uses)),
    }


def compact(row):
    return {"id": row["id"], "short": metric(row, LIMITS[0]), "long": metric(row, LIMITS[1]),
            "proof": row["script"], "limit": row["limit"],
            "trace": lab.digest(lab.dump(row))}


def total(rows, key):
    names = rows[0][key].keys()
    return {name: sum(r[key][name] for r in rows) for name in names}


def curve(rows):
    return [sum(r["long"]["solved"] and r["long"]["cost"] <= b for r in rows)
            for b in range(LIMITS[1]+1)]


def differences(base, other):
    win, loss = [], []
    for a, b in zip(base, other, strict=True):
        require(a["id"] == b["id"], "配对目标不一致")
        delta = b["short"]["solved"] - a["short"]["solved"]
        if delta > 0:
            win.append(a["id"])
        if delta < 0:
            loss.append(a["id"])
    return {"gain": win, "loss": loss}


def read_batch(path, key, group, batch):
    try:
        record = json.loads(path.read_text(encoding="utf-8"))
        rows = record["rows"]
        if record["checksum"] == lab.digest(key + lab.dump(rows)):
            validate(group, batch, LIMITS[1], rows)
            return rows
    except (FileNotFoundError, KeyError, ValueError, TypeError, AttributeError, IndexError):
        pass
    return None


def summarize(data, compacted):
    stats = {}
    base = compacted["base"]
    for group, rows in compacted.items():
        require([r["id"] for r in rows] == [c["id"] for c in data], "顺序变化")
        aggregate = {k: total(rows, k) for k in ("short", "long")}
        points = curve(rows)
        require([points[b] for b in LIMITS] == [v["solved"] for v in aggregate.values()], "曲线校验失败")
        aggregate["curve"] = points
        aggregate["changes"] = differences(base, rows)
        aggregate["build"] = sum(len(s)-s.count("x") for s in GROUPS[group])
        aggregate["domains"] = {
            name: [sum(r[k]["solved"] for r in rows if r["id"].startswith(name+"_"))
                   for k in ("short", "long")] for name in DOMAINS
        }
        stats[group] = aggregate
    return stats


def exhibit(stats, raw):
    # 先取预先规定的进退样例，再取首个同形状不同业务状态的分歧供排查。
    keys = []
    for values in stats["early"]["changes"].values():
        if values:
            keys.append(values[0])
    for group in ("prior", "smallFirst", "largeFirst"):
        rows = raw[group]
        for a, b in zip(rows[::2], rows[1::2], strict=True):
            if len(a["events"]) != len(b["events"]):
                keys.extend([a["id"], b["id"]])
                break
    wanted = set(keys)
    return {g: [v for v in rows if v["id"] in wanted] for g, rows in raw.items()}


def run(fresh=False, export=None, inspect=None):
    before = inputs()
    version = lab.execute(["lean", "--version"]).strip()
    check_sources()
    lab.execute(["lake", "build"])
    data = cases()
    if inspect:
        group, identifier = inspect
        require(group in GROUPS, "组别未知")
        index = next((i for i, item in enumerate(data) if item["id"] == identifier), None)
        require(index is not None, "题号未知")
        start = index//CHUNK*CHUNK
        batch = data[start:start+CHUNK]
        rows = paired(group, batch)
        lab.verify_proofs(replay(group, batch, rows), rows)
        reference = json.loads((SNAPSHOT/"results.json").read_text(encoding="utf-8"))
        r = rows[index-start]
        require(reference["inputs"] == before == inputs() and reference["lean"] == version
                and compact(r) == reference["rows"][group][index], "复现轨迹与证据不同")
        print(json.dumps(r, ensure_ascii=False, indent=2))
        return
    seed = lab.digest(lab.dump(before)+version)
    root = ROOT/".runs"/("arena-"+seed[:16])

    def stable():
        require(inputs() == before, "搜索期间输入发生变化")

    files, raw, compacted = {}, {}, {}
    for group in GROUPS:
        rows = []
        for start in range(0, len(data), CHUNK):
            stable()
            batch = data[start:start+CHUNK]
            key = f"{seed}:{group}:{start}:"
            path = root/f"{group}-{start:03}.json"
            part = None if fresh else read_batch(path, key, group, batch)
            if part is None:
                part = paired(group, batch)
                stable()
                lab.atomic(path, lab.dump({"rows": part, "checksum": lab.digest(key+lab.dump(part))}))
            rows.extend(part)
            print("[完成]", group, len(rows), "/", len(data), flush=True)
        source = replay(group, data, rows)
        lab.verify_proofs(source, rows)
        files[group+".lean"] = source
        raw[group] = rows
        compacted[group] = [compact(r) for r in rows]
        print("[完成] 搜索与重放", group,
              [total(compacted[group], k)["solved"] for k in ("short", "long")], flush=True)
    stats = summarize(data, compacted)
    files["results.json"] = lab.dump({"lean": version, "inputs": before, "cases": data,
                                      "stats": stats, "rows": compacted})
    files["examples.json"] = lab.dump(exhibit(stats, raw))
    stable()
    require(version == lab.execute(["lean", "--version"]).strip(), "Lean 版本变化")
    if export:
        export.mkdir(parents=True, exist_ok=False)
        for k, v in files.items():
            lab.atomic(export/k, v)
    else:
        for k, v in files.items():
            require(v == (SNAPSHOT/k).read_text(encoding="utf-8"), k+" 与随附结果不一致")
    print("[完成] 6 组各 256 个目标，40 格与 96 格前缀及全部成功脚本均通过核对")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fresh", action="store_true", help="从头搜索，忽略检查点")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--export", type=Path, help="写入新目录")
    mode.add_argument("--inspect", nargs=2, metavar=("GROUP", "ID"), help="重跑指定组的一个批次，打印目标轨迹")
    run(**vars(cli.parse_args()))
