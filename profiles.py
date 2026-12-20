"""从源文件重建最坏值证明，逐棵核对 Lean 与 Python 的最小调用数。"""
import argparse
import os
import subprocess
import tempfile

import compose
import controls
import forge
import lab


SEVEN = ("sxsxx", "ssxxx", "sxsxsxx", "sxssxxx", "ssxxsxx", "ssxsxxx", "sssxxxx")
LIBS = {"trio": compose.LIBRARIES["trio"], "seven": SEVEN, "eight": ("rsxx", *SEVEN),
        "all": compose.LIBRARIES["all"]}
THEOREMS = {
    "Eight": ("upper", "sharp", "optimal"),
    "Unique": ("forced_seven", "mirror", "small_unique", "necessary"),
    "Profile": ("fixed_optimal", "unique_minimum", "trio_worst", "odd_gap", "pointwise_gap"),
}
CAPACITY = {
    "Packing": ("packing", "hard_tree"),
    "Cutting": ("cutting", "exact_worst"),
    "Catalog": ("catalog_worst", "agrees", "mandatory"),
}


def audit(name, text):
    if "warning:" in text or "sorryAx" in text:
        raise ValueError(f"{name} 产生警告或证明缺口")
    group, statements = ("Capacity", CAPACITY) if name in CAPACITY else ("Eight", THEOREMS)
    for theorem in statements.get(name, ()):
        label = f"'Garden.{group}.{theorem}'"
        lines = [s for s in text.splitlines() if s.startswith(label)]
        if lines == [label + " does not depend on any axioms"]:
            continue
        prefix = label + " depends on axioms: ["
        if len(lines) != 1 or not lines[0].startswith(prefix) or not lines[0].endswith("]"):
            raise ValueError(f"公理清单缺失或格式异常 {label}")
        actual = set(lines[0][len(prefix):-1].split(", "))
        if not actual <= lab.AXIOMS:
            raise ValueError(f"额外公理 {label} {actual - lab.AXIOMS}")


def build():
    packages = {"Boundary": ("Bounds", "Minimum", "Small", "Tally", *THEOREMS),
                "Capacity": tuple(CAPACITY)}
    for package, names in packages.items():
        folder = lab.ROOT / ".lake/build/lib" / package
        folder.mkdir(parents=True, exist_ok=True)
        for name in names:
            text = lab.execute(["lean", "-o", str(folder / f"{name}.olean"), f"{package}/{name}.lean"])
            audit(name, text)
            if name in THEOREMS or name in CAPACITY:
                print(text, end="", flush=True)


def verify(lines, limit):
    for rules in LIBS.values():
        if lines.readline().strip() != "LIB " + ",".join(rules):
            raise ValueError(f"目录与 Lean 不一致 {rules}")
    tables = [{"x": 1} for _ in LIBS]
    print("size shapes   worst(trio seven eight all)   totals(trio seven eight all)")
    for n in range(limit + 1):
        words = forge.shapes(n)
        worst = [0] * len(tables)
        sums = [0] * len(tables)
        for w in words:
            if w != "x":
                base = controls.holes(w, "rx" if w[0] == "r" else "sxx")
                alts = {p: args for p in LIBS["all"] if (args := controls.holes(w, p)) is not None}
                for table, rules in zip(tables, LIBS.values(), strict=True):
                    parts = [base] + [args for p, args in alts.items() if p in rules]
                    table[w] = 1 + min(sum(table[x] for x in args) for args in parts)
            costs = [t[w] for t in tables]
            expected = w + " " + " ".join(map(str, costs))
            if lines.readline().strip() != expected:
                raise ValueError(f"Lean 逐树最小值不一致，期望 {expected}")
            for i, k in enumerate(costs):
                sums[i] += k
                worst[i] = max(worst[i], k)
        full = n + 1 + n // 2 + (n == 1)
        trio = n + 1 + (n+1) // 2
        if worst != [trio, trio, full, full]:
            raise ValueError(f"最坏值不一致 {n} {worst}")
        print(n, len(words), worst, sums, flush=True)
    if lines.read(1):
        raise ValueError("Lean 输出多余记录")
    print(f"[完成] {len(tables[0])} 种形状，{len(tables[0])*len(tables)} 项最小值")


def replay(limit):
    env = dict(os.environ, LEAN_PATH=str(lab.ROOT / ".lake/build/lib"))
    if (lab.LOCAL / "lean").is_file():
        env["PATH"] = str(lab.LOCAL) + os.pathsep + env["PATH"]
    # 九节点的全部逐树输出单独限时，独立于单元测试的短时限。
    with tempfile.TemporaryFile("w+", encoding="utf-8", dir=lab.ROOT / ".lake") as rows:
        subprocess.run(["lean", "--run", "Boundary/Counts.lean", str(limit)],
                       cwd=lab.ROOT, env=env, stdout=rows, check=True, timeout=1800)
        rows.seek(0)
        verify(rows, limit)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="把逐树核对范围从 5 个内部节点扩至 9 个")
    args = cli.parse_args()
    build()
    replay(9 if args.full else 5)
