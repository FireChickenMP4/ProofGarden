"""将已核验的 Lean 结果打成可离线打开的单文件阅读器。"""
import argparse
from collections import Counter
import json
from pathlib import Path

import arena_compare
import arena_time
import boundary_report
import census
import controls
import forge
import lab
from scripts import layout
import measure
import planned
import transfer

ROOT = layout.ROOT
READER = layout.EXHIBITS / "reader"


def forge_data(lean):
    history = controls.reference()
    plan = json.loads((controls.SNAPSHOT / "plan.json").read_text(encoding="utf-8"))
    actual = json.loads((controls.SNAPSHOT / "measured.json").read_text(encoding="utf-8"))
    if history["lean"] != lean or plan["inputs"] != controls.fingerprint():
        raise ValueError("提取实验和对照输入不一致")
    if plan != {"inputs": plan["inputs"], **controls.comparison(history)}:
        raise ValueError("对照规划结果不一致")
    candidates = (controls.SNAPSHOT / "Candidates.lean").read_text(encoding="utf-8")
    if candidates != controls.rule_source(forge.shapes(2) + forge.shapes(3)):
        raise ValueError("候选定理源码不一致")
    theorems = {s.split()[1].removeprefix("packed_"): s for s in candidates.split("\n\n")
                if s.startswith("theorem packed_")}
    for previous, current in zip(history["batches"], actual["batches"], strict=True):
        for mode, original in [("base", "base"), ("learned", "packed")]:
            if (current[mode]["proofs"] != previous["proofs"][original]
                    or current[mode]["total"]["calls"] != previous[original]):
                raise ValueError("提取实验和对照重放不一致")
        for mode in controls.MODES:
            if any(sum(a) != previous["n"] for a in current[mode]["direction"].values()):
                raise ValueError("计量样本数量不一致")
    totals = actual["measurements"]
    for mode in controls.MODES:
        chunks = [b[mode] for b in actual["batches"]]
        total = sum((Counter(b["total"]) for b in chunks), Counter())
        direction = {k: [sum(b["direction"][k][j] for b in chunks) for j in range(3)]
                     for k in ("calls", "bytes", "nodes")}
        if totals[mode] != {"total": dict(total), "direction": direction}:
            raise ValueError("证明项统计与原始批次不一致")
    for mode, row in [("learned", plan["learned"]), ("oracle", plan["pairs"][0])]:
        if totals["base"]["total"]["calls"] - totals[mode]["total"]["calls"] != row["saved"]:
            raise ValueError("规划和重放结果不一致")
    all_rules = json.loads(census.SNAPSHOT.read_text(encoding="utf-8"))
    if (all_rules["inputs"] != census.inputs() or len(all_rules["sources"]) != len(history["batches"])
            or not 21696 <= all_rules["unique"] <= 21696*len(plan["pairs"])):
        raise ValueError("完整核验与当前输入不匹配")
    for pair, record in zip(plan["pairs"], all_rules["pairs"], strict=True):
        if (pair["patterns"] != record["patterns"]
                or totals["base"]["total"]["calls"] - record["total"]["calls"] != pair["saved"]):
            raise ValueError("候选组合或调用总数不一致")
        for mode, reference in [("learned", plan["learned"]), ("oracle", plan["pairs"][0])]:
            if pair["patterns"] == reference["patterns"] and record["total"] != totals[mode]["total"]:
                raise ValueError("独立环境与共享环境的实测总数不一致")
        pair["total"] = record["total"]
    return {"plan": plan, "measurements": totals, "history": history["history"],
            "theorems": theorems, "unique": all_rules["unique"]}


def data():
    directory = ROOT / "evidence"
    snapshot, digest = measure.load_snapshot(directory)
    timings = json.loads((directory / "measurements.json").read_text(encoding="utf-8"))
    if timings["snapshot"] != digest or timings["lean"] != snapshot["meta"]["lean"]:
        raise ValueError("报告的计量与实验快照不匹配")
    sources = {name: (ROOT / "Reuse" / f"{name}.lean").read_text(encoding="utf-8")
               for name in ["Core", "Facts", "Repeat", "Chain", "Story"]}
    for group, rows in snapshot["results"].items():
        lab.validate(group, snapshot["cases"], snapshot["meta"]["budget"], rows)
        expected = lab.replay(group, snapshot["cases"], rows)
        if expected != (directory / f"{group}.lean").read_text(encoding="utf-8"):
            raise ValueError(f"{group} 证明与轨迹不一致")
    study = json.loads((ROOT / "Transfer/evidence/transfer.json").read_text(encoding="utf-8"))
    if study["files"] != transfer.inputs() or study["lean"] != snapshot["meta"]["lean"]:
        raise ValueError("迁移证据与当前代码或 Lean 版本不一致")
    study["model"] = (ROOT / "Transfer/Model.lean").read_text(encoding="utf-8")
    arena = arena_compare.reader_data(snapshot["meta"]["lean"])
    local_timing = arena_time.verify()
    if local_timing["lean"] != snapshot["meta"]["lean"]:
        raise ValueError("第四轮计时版本与重放版本不同")
    arena["timing"] = local_timing["summary"]
    arena["boundary"] = boundary_report.reader_data(snapshot["meta"]["lean"])
    arena["planned"] = planned.verify(snapshot["meta"]["lean"])
    return {**snapshot, "timings": timings, "sources": sources, "digest": digest, "transfer": study,
            "forge": forge_data(snapshot["meta"]["lean"]),
            "arena": arena}


def render():
    template = (READER / "page.html").read_text(encoding="utf-8")
    # 嵌入 JSON 时转义标签，避免说明文本意外结束 script 元素。
    payload = lab.dump(data()).replace("<", r"\u003c").replace(">", r"\u003e").replace("&", r"\u0026")
    pieces = {"STYLE": (READER / "style.css").read_text(encoding="utf-8"),
              "APP": "\n".join((READER / name).read_text(encoding="utf-8")
                                for name in ("model.js", "transfer.js", "patterns.js", "forge.js", "arena.js", "app.js")),
              "DATA": payload}
    for key, value in pieces.items():
        token = f"<!--{key}-->"
        if template.count(token) != 1:
            raise ValueError(f"模板缺少唯一位置 {key}")
        template = template.replace(token, value)
    return template


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="只检查当前页面与数据是否一致")
    args = parser.parse_args()
    page = render()
    path = layout.EXHIBITS / "index.html"
    if args.check:
        if path.read_text(encoding="utf-8") != page:
            raise ValueError("页面与数据不一致，请执行 python3 tools/research.py run reader")
        print("[完成] 离线页与证据一致")
    else:
        lab.atomic(path, page)
        print("[完成] 已生成 archive/exhibits/index.html")
