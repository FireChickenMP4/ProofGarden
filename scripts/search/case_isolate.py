"""只编译原定理之前的源码，独立核对自主拆题新增的三个完整证明。"""
import argparse
from itertools import islice
from pathlib import Path
import tempfile

import carry
import cases
import lab
import pilot
from pilot import require
import search
import search_report as archive

# 保留定义所在模块的导入和前段命令。长度和摘要固定在 Mathlib v4.12.0。
PART = "Mathlib.Data.Part"
EDIT = "Mathlib.Data.List.EditDistance.Defs"
PREFIXES = {
    PART: (315, "4492d034e983024d509ee52abc9514591a16f903ae0c733c425f4d0fe4ef9f20", "end Part"),
    EDIT: (202, "5983d980c0c6bc41b9d7736704630fb85abc524764837bc4a5d0c032ebe86de2", ""),
}
GOALS = {
    PART: [("Part.to_ofOption", """∀ {α : Type u_1} (o : Option α),
    Part.toOption (Part.ofOption o) = o""")],
    EDIT: [
        ("levenshtein_nil_cons", """∀ {α : Type u_1} {β : Type u_2} {δ : Type u_3}
    [_a : AddZeroClass δ] [_m : Min δ] {C : Levenshtein.Cost α β δ} (y : β) (ys : List β),
    levenshtein C [] (y :: ys) = C.insert y + levenshtein C [] ys"""),
        ("suffixLevenshtein_nil'", """∀ {α : Type u_1} {β : Type u_2} {δ : Type u_3}
    [_a : AddZeroClass δ] [_m : Min δ] {C : Levenshtein.Cost α β δ} (ys : List β),
    (suffixLevenshtein C [] ys).1 = [levenshtein C [] ys]"""),
    ],
}


def prefix(mathlib, module):
    count, digest, close = PREFIXES[module]
    file = mathlib.joinpath(*module.split(".")).with_suffix(".lean")
    with file.open(encoding="utf-8") as source:
        lines = list(islice(source, count))
    require(len(lines) == count and lab.digest("".join(lines)) == digest, f"{module} 的源码前段有变化")
    # 限制上游文件的局部变量作用域，让两次核对采用完全相同的题面。
    pos = max(i for i, line in enumerate(lines) if line.startswith("import ")) + 1
    lines.insert(pos, "section PartialSource\n")
    return "".join(lines) + f"\n{close}\nend PartialSource\n"


def program(module, text, isolated):
    goals = GOALS[module]
    levels = "{u_1}" if module == PART else "{u_1, u_2, u_3}"
    props = "\n".join(f"def goal{i}.{levels} : Prop :=\n  {body}" for i, (_, body) in enumerate(goals))
    names = ", ".join(f"(``goal{i}, `{n})" for i, (n, _) in enumerate(goals))
    return ("import Search.CaseIsolation\n" + text + "\nnamespace Search.CaseIsolation\n" + props +
            "\nset_option maxHeartbeats 0 in\n" +
            f"run_meta run #[{names}] {str(isolated).lower()}\nend Search.CaseIsolation\n")


def compare(rows, records):
    gains = [r for r in rows if "children" in r and carry.solved(r["parent"]) and not carry.solved(r["base"])]
    expected = {r["name"]: r for r in gains}
    names = [r["name"] for r in records]
    require(len(gains) == len(expected) == len(names) == 3 and set(names) == expected.keys(),
            "未完整重放三道新增题")
    for row in records:
        old = {k: v for k, v in expected[row["name"]].items() if k not in ("root", "round")}
        # 仅带原库。两个历史库槽位也传入原库，故结果应与对应原库搜索完全相同。
        old.update(growing=old["base"], reuse=old["local"])
        require(lab.dump(row) == lab.dump(old), f"{row['name']} 截断前后的原库记录不同")


def replay(env, mathlib):
    records = []
    for module in PREFIXES:
        cut = program(module, prefix(mathlib, module), True)
        isolated = pilot.records(pilot.invoke(env, "--stdin", source=cut))
        full = program(module, f"import {module}\n", False)
        reference = pilot.records(pilot.invoke(env, "--stdin", source=full))
        expected = [n for n, _ in GOALS[module]]
        require(set(isolated) == {"isolated", "statement"} and set(reference) == {"statement"} and
                [x["name"] for x in isolated["isolated"]] == expected and
                [x["name"] for x in isolated["statement"]] == expected and
                isolated["statement"] == reference["statement"], "题目顺序或两次展开的表达式不同")
        records.extend(isolated["isolated"])
    rows = archive.raw("cases-evaluation")
    require(lab.digest(lab.dump(rows)) == carry.read("cases.json")["cases-evaluation"], "评估记录摘要变化")
    cases.validate(rows, "evaluation")
    compare(rows, records)
    for r in records:
        print("[完成]", r["name"], r["parent"]["probes"], "次，题面与原库重放一致")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mathlib", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="proofgarden-isolated-") as tmp:
        build = Path(tmp)
        search.compile_modules(build, (*cases.MODULES, "CaseIsolation"))
        replay(search.environment(build, args.mathlib), args.mathlib)


if __name__ == "__main__":
    main()
