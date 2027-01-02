"""从源文件重建最坏值证明，逐棵核对 Lean 与 Python 的最小调用数。"""
import argparse
from math import comb
import os
import subprocess
import tempfile

import compose
import controls
import distribution_d4 as d4
import forge
import lab
import ninth_rule_d3 as ninth
import small_suite as suites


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
    "Sparse": ("sparse_upper", "sparse_worst"),
    "Library": ("compact_worst",),
    "Obstructions": ("library_floor",),
    "Four": ("four_lower", "four_optima"),
    "Examples": ("minimal5", "minimal6", "minimal7", "minimal8"),
    "FourAll": (
        "sevenOptima4_spec",
        "sevenOptima4_distinct",
        "sevenOptima4_worst",
        "suite29_lower",
        "suite29_classification",
        "four_classification",
        "four_minimal_classification",
    ),
    "Suite": (
        "nineSuites4_spec",
        "nineSuites4_distinct",
        "nineSuites4_lower",
        "nineSuites4_classification",
        "nineSuites4_upTo",
        "nineSuites4_minimal",
        "firstMissSuite_some",
        "firstMissSuite_iff",
    ),
    "Matching": ("cost_le_of_transfer",),
    "LoopCosts": (
        "sevenOptima4_named", "single_loop_BCDE", "single_loop_FG",
        "loopChain_size", "cost_cons_eight_loopChain", "cost_append_eight_loopChain",
        "cost_empty_loopChain", "cost_rrx_loopChain", "cost_rrrx_loopChain",
        "rrrx_candidate", "loopChain_rrrx_strict", "loopChain_rrrx_strict_append",
    ),
    "SuiteLower": (
        "hitting_set_lower",
        "hitting_set_exact",
        "validSuite4_iff_size",
        "validSuite4_iff_classification",
        "validSuite4_iff_minimal",
        "nineSuites4_valid",
        "blocks29_spec",
        "validSuite4_hits_blocks29",
        "validSuite4_hits_extras",
        "validSuite4_mandatory25",
        "suite4_lower",
        "no_smaller_suite4",
        "suite4_exact_classification",
        "suite4_min_iff",
        "suite4_lower_explicit",
        "suite4_exact_explicit",
    ),
    "Mandatory": (
        "fixed25_spec",
        "fixed27_spec",
        "mem_fixed27_iff",
        "hitWithout",
        "validSuite4_shapes4_erase_v",
        "validSuite4_shapes4_erase_w",
        "validSuite4_shapes4_erase",
        "mandatory_validSuite4_iff",
        "mem_all_nineSuites4_iff",
        "mandatory_minSuite4_iff",
        "mandatory_len29Suite4_iff",
        "mandatory_shortestSuite4_iff",
    ),
    "Catalan": ("exactCtx_length", "catalan_step", "below_ratio_mono"),
    "General": (
        "optimal_threshold",
        "general_lower",
        "general_minimal",
        "general_unique_or_tie",
        "general_unique_no_tie",
        "unique_eight",
    ),
    "MidUnique": ("unique_two", "unique_five", "unique_six", "unique_seven"),
    "NoTie": ("catalan_tie_iff", "no_tie"),
    "Classification": ("unique_tight", "finite_criterion", "minimal_iff", "classification", "unique_iff"),
    "Check": ("firstMiss_some", "firstMiss_iff", "check_four"),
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


def capacities():
    """实际构造 Lean 中的目录，再用有序二叉树计数独立复核长度。"""
    out = lab.execute(["lean", "--stdin"], source="""
import Capacity.Examples
import Capacity.Four
open Garden.Capacity
#eval show IO Unit from do
  for (lo,hi) in [(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3),(2,4)] do
    let d := lo+hi+2
    let w := (List.range 19).map fun n => toString (worst d n)
    IO.println s!"{d} {lo} {hi} {(series 2 d).length} {(compact lo hi).length} {String.intercalate " " w}"
""")
    cases = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 3), (2, 4)]
    binary = [comb(2*n, n)//(n+1) for n in range(9)]
    for (lo, hi), line in zip(cases, out.splitlines(), strict=True):
        d = lo + hi + 2
        pure = sum(binary[2:d+1])
        mixed = sum(binary[1:hi+1]) + sum(comb(2*n, n) for n in range(1, lo+1))
        curve = [1] + [n + 1 + max(1, (2*n+1)//(d+1)) for n in range(1, 19)]
        if line.split() != list(map(str, [d, lo, hi, pure, pure+mixed, *curve])):
            raise ValueError(f"容量 {d} 的目录或最坏值不一致 {line}")
        print(f"[完成] 容量 {d}，阈值 ({lo},{hi})，串联 {pure}，含循环 {mixed}，共 {pure+mixed}")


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


def verify_d4(lines, limit):
    """逐库核对 Lean 的七个代表，库内排列不影响调用成本。"""
    seen = set()
    for name, mixed in d4.LIBRARIES_D4:
        label, sep, row = lines.readline().strip().partition(" ")
        rules = tuple(sorted(row.split(",")))
        expected = tuple(sorted(d4.pure_d4() + mixed))
        if label != "LIB" or not sep or rules != expected or rules in seen:
            raise ValueError(f"容量四目录重复或与 Lean 不一致 {name}")
        seen.add(rules)
    if len(seen) != 7:
        raise ValueError("容量四需要七组互异的最小库")
    table = d4.compute_costs(limit)
    d4.verify_worst(table, limit)
    for n in range(limit + 1):
        for w in forge.shapes(n):
            expected = w + " " + " ".join(str(costs[w]) for costs in table.values())
            if lines.readline().strip() != expected:
                raise ValueError(f"容量四逐树最小值不一致，期望 {expected}")
    if lines.read(1):
        raise ValueError("容量四输出多余记录")
    count = len(next(iter(table.values())))
    print(f"[完成] 容量四，七套最小库，{count} 种形状，{7 * count} 项最小值")


def read_set(codes):
    words = codes.split(",")
    if not all(words) or len(set(words)) != len(words):
        raise ValueError("Lean 输出中存在空树或重复树")
    return frozenset(words)


def verify_finite(lines, limit):
    """核对实际定理中的测试集和下界见证，以及添加第九条规则后的逐题代价。"""
    def header(label, expected):
        key, _, row = lines.readline().strip().partition(" ")
        if key != label or read_set(row) != set(expected):
            raise ValueError(f"Lean 的 {label} 与 Python 不一致")
        return row.split(",")

    required, optimal = suites.verify()
    header("FIXED", required)
    pending = set(optimal)
    for _ in optimal:
        key, _, row = lines.readline().strip().partition(" ")
        suite = read_set(row)
        if key != "SUITE" or suite not in pending:
            raise ValueError("Lean 的最小测试集重复或与 Python 不一致")
        pending.remove(suite)
    trees = header("TREES", suites.TREES)
    witnesses = set(suites.witnesses())
    count = len(witnesses)
    for _ in range(count):
        key, codes, failed, *row = lines.readline().split()
        rules = read_set(codes)
        if key != "WIT" or rules not in witnesses or read_set(failed) != suites.failures(rules):
            raise ValueError("下界反例库或失败集不一致")
        witnesses.remove(rules)
        costs = controls.costs(suites.INDEX, sorted(rules))
        if row != [str(costs[t]) for t in trees]:
            raise ValueError(f"下界反例库逐树代价不一致 {codes}")
    print(f"[完成] {len(optimal)} 套最小测试集，{count} 个反例库，{count * len(trees)} 项最小值")

    base = header("BASE", ninth.base_eight())
    extra = header("EXTRA", ninth.candidates())
    index = ninth.cost_index(limit)
    tables = [controls.costs(index, base)] + [controls.costs(index, base + [p]) for p in extra]
    words = forge.shapes(limit)
    for t in words:
        expected = t + " " + " ".join(str(table[t]) for table in tables)
        if lines.readline().strip() != expected:
            raise ValueError(f"第九条规则逐树代价不一致，期望 {expected}")
    if lines.read(1):
        raise ValueError("Lean 输出多余记录")
    print(f"[完成] 第九条规则，含基线共 {len(tables)} 个库，{len(words) * len(tables)} 项最小值")


def replay_rows(args, verifier, limit):
    env = dict(os.environ, LEAN_PATH=str(lab.ROOT / ".lake/build/lib"))
    if (lab.LOCAL / "lean").is_file():
        env["PATH"] = str(lab.LOCAL) + os.pathsep + env["PATH"]
    # 九节点的全部逐树输出单独限时，独立于单元测试的短时限。
    with tempfile.TemporaryFile("w+", encoding="utf-8", dir=lab.ROOT / ".lake") as rows:
        subprocess.run(["lean", "--run", *args],
                       cwd=lab.ROOT, env=env, stdout=rows, check=True, timeout=1800)
        rows.seek(0)
        verifier(rows, limit)


def replay(limit, *, four=False):
    args = ["Boundary/Counts.lean", str(limit)]
    if four:
        args.append("four")
    replay_rows(args, verify_d4 if four else verify, limit)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="容量三逐树核对至 9 个节点，容量四至 8 个节点")
    args = cli.parse_args()
    build()
    capacities()
    print(lab.execute(["lean", "Play/Profiles.lean"]), end="")
    print(lab.execute(["lean", "Play/CheckLibrary.lean"]), end="")
    replay(9 if args.full else 5)
    replay(8 if args.full else 5, four=True)
    size = 8 if args.full else 4
    replay_rows(["Capacity/Counts.lean", str(size)], verify_finite, size)
