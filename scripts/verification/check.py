"""一条命令完成离线验收。"""
import argparse
import json
import os
import shutil
from statistics import median
import subprocess
import sys

import arena_time
import lab
from scripts import layout
import measure
import reader


def require(value, why):
    if not value:
        raise ValueError(why)


def check_snapshot():
    folder = lab.ROOT / "evidence"
    snapshot, ref = measure.load_snapshot(folder)
    costs = json.loads((folder / "measurements.json").read_text(encoding="utf-8"))
    require(costs["snapshot"] == ref, "计量结果与快照不匹配")
    require(costs["lean"] == snapshot["meta"]["lean"], "计量编译器不匹配")
    require(costs["script"] == lab.digest(layout.script_path("measure.py").read_text(encoding="utf-8")),
            "测量程序已更新")
    main = sorted(c["id"] for c in snapshot["cases"] if c["shape"] != "诊断")
    require(costs["main"] == main, "计量范围与主任务不匹配")
    for g, rows in snapshot["results"].items():
        upper = min(snapshot["meta"]["budget"], max(len(r["events"]) for r in rows) + 1)
        require(costs["sweep"][g] == upper, f"{g} 的预算覆盖不完整")
    for arm in measure.ARMS:
        batches = costs["samples"][arm]
        require(len(batches) == 9, f"{arm} 需要 9 轮")
        for batch in batches:
            require([r["id"] for r in batch] == [c["id"] for c in snapshot["cases"]],
                    f"{arm} 的题目发生变化")
        for field in ("searchHB", "auditHB", "searchNS", "auditNS"):
            totals = [sum(t[field] for t in run if t["id"] in main) for run in batches]
            require(costs["summary"][arm][field] ==
                    {"min": min(totals), "median": median(totals), "max": max(totals)},
                    f"{arm} {field} 的统计量不一致")
    print("[完成] 计量原始值、快照关联和统计量")


def check_play():
    lab.execute(["lean", "Play/Contracts.lean"])
    source = (lab.ROOT / "Play/Garden.lean").read_text(encoding="utf-8")
    output = lab.execute(["lean", "--stdin"], source=source)
    suggestions = [line.removeprefix("Try this: ") for line in output.splitlines()
                   if line.startswith("Try this: ")]
    require(len(suggestions) == 3, "练习没有生成预期数量的建议")
    for pattern, solution in zip(["  garden?\n", "  garden? 15\n", "  garden?\n"], suggestions):
        source = source.replace("\n" + pattern, "\n  " + solution + "\n", 1)
    # 只保留普通证明与依赖模块，去掉自定义 tactic，验证建议可复制。
    body = source.split("end Garden.Search\n", 1)[1].replace("  fail_if_success garden? 14\n", "")
    lab.lean(lab.imports("C") + "open Garden\n" + body)
    print("[完成] 两份 Lean 练习和三条脱离搜索器的证明建议")


def replay(full):
    env = os.environ.copy()
    if (lab.LOCAL / "lean").is_file():
        env["PATH"] = str(lab.LOCAL) + os.pathsep + env["PATH"]

    def run(*args):
        print("[进行中]", " ".join(args), flush=True)
        if len(args) > 1 and args[0] == sys.executable and args[1].endswith(".py"):
            args = (args[0], str(layout.script_path(args[1])), *args[2:])
        subprocess.run(args, cwd=lab.ROOT, env=env, check=True)

    run(sys.executable, "search_report.py", "--check")
    run(sys.executable, "premises.py", "--check")
    run(sys.executable, "reach_report.py", "--check")
    run(sys.executable, "branch_report.py", "--check")
    run(sys.executable, "citations.py", "--check")
    run(sys.executable, "repair.py", "--check")
    run(sys.executable, "case_report.py", "--check")
    run(sys.executable, "search.py", "--smoke")
    run(sys.executable, "carry.py", "--smoke")
    run(sys.executable, "reach.py", "--smoke")
    run(sys.executable, "branch.py", "--smoke")
    run(sys.executable, "citations.py", "--smoke")
    run(sys.executable, "repair.py", "--smoke")
    run(sys.executable, "cases.py", "--smoke")
    if shutil.which("node"):
        run("node", "tests/model.cjs")
        run("node", "tests/reader.cjs")
        run("node", "tests/atlas.cjs")
        run("node", "tests/search.cjs")
        run("node", "tests/branch.cjs")
        run("node", "tests/repair.cjs")
        run("node", "tests/cases.cjs")
        # Node 只生成源码，交由现有 Lean 执行通道统一验证。
        generated = lab.execute(["node", "tests/planner.cjs", "--samples"])
        samples = []
        for line in generated.splitlines():
            if line.startswith("SAMPLE "):
                samples.append(json.loads(line.removeprefix("SAMPLE ")))
            else:
                print(line)
        require(len(samples) == 5, "缺少独立文件")
        for item in samples:
            out = lab.execute(["lean", "--stdin"], source=item["input"])
            require(item["name"] in out and "sorryAx" not in out and "warning:" not in out,
                    "阅读器独立文件未通过核验")
        print("[完成] 阅读器导出的五份独立 Lean 文件")
        if full:
            run("node", "tests/planner.cjs", "--all")
    else:
        print("[跳过] 未安装 Node.js，已跳过阅读器的交互和导出测试")
    run(sys.executable, "profiles.py", *(["--full"] if full else []))
    if full:
        run(sys.executable, "search.py", "--witness")
        run(sys.executable, "search_report.py", "--recheck")
        run(sys.executable, "premises.py", "--recheck")
        run(sys.executable, "horizon.py", "--check")
        run(sys.executable, "forge.py", "--fresh")
        run(sys.executable, "controls.py", "--fresh", "--replay")
        run(sys.executable, "census.py", "--fresh")
        run(sys.executable, "arena.py", "--fresh")
        run(sys.executable, "arena_filter.py", "--fresh")
        run(sys.executable, "arena_compare.py", "--late")
        run(sys.executable, "boundary.py")
        run(sys.executable, "minimum.py")
        run(sys.executable, "planned.py")
    else:
        run(sys.executable, "forge.py", "--fresh", "--pilot")
        run(sys.executable, "controls.py")
        run(sys.executable, "census.py", "--fresh", "--pilot")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="另重放第三至五轮全部目标和候选库、位向量消融及 Lean 搜索命中题")
    args = parser.parse_args()
    print(lab.execute(["lean", "--version"]).strip(), flush=True)
    lab.execute(["lake", "build"])
    lab.execute([sys.executable, "-m", "unittest", "discover", "-s", "tests"])
    print("[完成] 单元与集成测试", flush=True)
    check_play()
    check_snapshot()
    timing = arena_time.verify()
    require(timing["lean"] == lab.execute(["lean","--version"]).strip(), "第四轮计量版本不同")
    print("[完成] 第四轮 8 轮原始计量与统计量")
    require(reader.render() == (layout.EXHIBITS / "index.html").read_text(encoding="utf-8"),
            "离线阅读器与证据不一致")
    print("[完成] 离线阅读器与证据一致")
    print(lab.execute([sys.executable, str(layout.script_path("lab.py")), "--verify"]), end="")
    print(lab.execute([sys.executable, str(layout.script_path("transfer.py"))]), end="")
    replay(args.full)
    print("[完成] 离线验收通过")
