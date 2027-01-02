"""等通过率比较，以及对预算滑块的独立重跑检查。"""
import argparse
import json
from pathlib import Path
from statistics import median
import time

import lab

ARMS = ("A2", "B2", "C2")


def check_version(snapshot):
    actual = lab.execute(["lean", "--version"]).strip()
    if actual != snapshot["meta"]["lean"]:
        raise ValueError("测量所用 Lean 与快照版本不一致")
    return actual


def load_snapshot(directory):
    content = (directory / "results.json").read_text(encoding="utf-8")
    snapshot = json.loads(content)
    if snapshot["meta"]["inputs"] != lab.inputs() or snapshot["cases"] != lab.cases():
        raise ValueError("快照和源码不匹配，请先导出新快照")
    return snapshot, lab.digest(content)


def sample(arm, snapshot):
    data = snapshot["cases"]
    budget = snapshot["meta"]["budget"]
    source = lab.experiment(arm, data, budget).replace(
        "open Garden\n", "open Garden\nset_option garden.measure true\n")
    lines = lab.execute(["lean", "-j1", "--stdin"], source=source).splitlines()
    rows = [json.loads(line[7:]) for line in lines if line.startswith("GARDEN ")]
    counters = [json.loads(line[8:]) for line in lines if line.startswith("MEASURE ")]
    if rows != snapshot["results"][arm] or [r["id"] for r in counters] != [c["id"] for c in data]:
        raise ValueError(f"{arm} 计量时轨迹变化或缺失")
    return counters


def measurement(snapshot, rounds):
    main = {case["id"] for case in snapshot["cases"] if case["shape"] != "诊断"}
    for arm in ARMS:
        solved = {r["id"] for r in snapshot["results"][arm] if r["audit"]}
        if not main <= solved:
            raise ValueError(f"{arm} 未通过全部主任务，无法等通过率比较")
    samples = {g: [] for g in ARMS}
    # 每次启动新进程，轮换第一组，避免总是由同一组承担冷启动。
    for n in range(rounds):
        offset = n % len(ARMS)
        for arm in ARMS[offset:] + ARMS[:offset]:
            samples[arm].append(sample(arm, snapshot))
        print(f"[完成] 测量 {n+1}/{rounds}", flush=True)
    summary = {}
    for arm, runs in samples.items():
        summary[arm] = {}
        for field in ("searchHB", "auditHB", "searchNS", "auditNS"):
            totals = [sum(r[field] for r in batch if r["id"] in main) for batch in runs]
            summary[arm][field] = {"median": median(totals), "min": min(totals), "max": max(totals)}
        print(arm, summary[arm])
    return {"samples": samples, "summary": summary, "main": sorted(main)}


def sweep(snapshot):
    # 一旦搜索自然终止，继续增加预算不会再执行动作。复跑每个实际分界点和下一格。
    for group, rows in snapshot["results"].items():
        max_step = max(len(r["events"]) for r in rows)
        upper = min(max_step + 1, snapshot["meta"]["budget"])
        for start in range(1, upper + 1, 4):
            budgets = range(start, min(start + 4, upper + 1))
            chunks = [lab.experiment(group, snapshot["cases"], b) for b in budgets]
            source = chunks[0] + "".join(s[s.index("#probe "):] for s in chunks[1:])
            checks = lab.lean(source)
            if len(checks) != len(rows) * len(budgets):
                raise ValueError(f"{group} 记录缺失")
            for i, actual in enumerate(checks):
                budget = budgets[i // len(rows)]
                row = rows[i % len(rows)]
                expected = dict(row)
                if len(row["events"]) > budget:
                    expected.update(events=row["events"][:budget], script=[], audit=None, limit=True)
                if actual != expected:
                    raise ValueError(f'{group} {row["id"]} 在 {budget} 格的轨迹不符')
        print(f"[完成] {group} 逐格复验 1..{upper}，共 {len(rows) * upper} 次", flush=True)
        yield group, upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, default=lab.ROOT / "evidence")
    parser.add_argument("--sweep", action="store_true", help="额外逐格检查所有预算前缀")
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--out", type=Path, help="导出到新文件")
    args = parser.parse_args()
    if not 1 <= args.rounds <= 100:
        parser.error("重复数应为 1 至 100")
    if args.out and args.out.exists():
        parser.error("请选择新文件")
    start = time.monotonic()
    snapshot, reference = load_snapshot(args.snapshot)
    version = check_version(snapshot)
    lab.execute(["lake", "build"])
    result = {"snapshot": reference, "lean": version,
              "script": lab.digest(Path(__file__).read_text(encoding="utf-8"))}
    result.update(measurement(snapshot, args.rounds))
    if args.sweep:
        result["sweep"] = dict(sweep(snapshot))
    if load_snapshot(args.snapshot)[1] != reference:
        raise ValueError("测量期间快照变动")
    check_version(snapshot)
    if args.out:
        with args.out.open("x", encoding="utf-8") as output:
            output.write(lab.dump(result))
    print(f"[完成] 共 {time.monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
