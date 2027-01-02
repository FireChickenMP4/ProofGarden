"""容量四全部 7 组 24 模板最小库的期望调用数与分布反转分析（Open Problem 1）。

本脚本给出有限规模上的精确动态规划统计，不替代 Lean 的任意规模最坏值证明。
"""
import argparse
import json
from math import fsum, isfinite
from numbers import Rational

import controls
import forge


LIBRARIES_D4 = (
    ("compact 0 2", ("rsxx", "rsxsxx", "rssxxx")),
    ("compact 1 1", ("rsxx", "srxx", "sxrx")),
    ("hybridL", ("rsxx", "srsxxx", "sxrx")),
    ("hybridR", ("rsxx", "srxx", "sxrsxx")),
    ("symTwo", ("rsxx", "srsxxx", "sxrsxx")),
    ("doubleLoopSmall", ("rrx", "srsxxx", "sxrsxx")),
    ("doubleLoopBig", ("rrsxx", "srsxxx", "sxrsxx")),
)

ALPHAS = (0.1, 0.25, 0.3, 0.5, 0.75, 1.0, 2.0, 5.0, 10.0)


def worst_d4(n):
    if n == 0:
        return 1
    return n + 1 + max(1, (2 * n + 1) // 5)


def pure_d4():
    return tuple(w for n in range(2, 5) for w in forge.shapes(n) if "r" not in w)


def compute_costs(max_size=8):
    """计算 7 组容量四最小库在内部节点数 0..max_size 上的全部最小调用数。"""
    if max_size < 0:
        raise ValueError("内部节点数需要为非负整数")
    pure = pure_d4()
    libraries = {name: pure + mixed for name, mixed in LIBRARIES_D4}
    menu = tuple(dict.fromkeys(p for rules in libraries.values() for p in rules))
    # 七套库共享一次根匹配。规模上限只属于本次枚举，保留旧实验的输入指纹。
    index = {}
    for n in range(1, max_size + 1):
        for w in forge.shapes(n):
            base = controls.holes(w, "rx" if w[0] == "r" else "sxx")
            index[w] = base, {p: args for p in menu if (args := controls.holes(w, p)) is not None}
    return {name: controls.costs(index, rules) for name, rules in libraries.items()}


def verify_worst(table, max_size=8):
    for n in range(max_size + 1):
        limit = worst_d4(n)
        shapes = forge.shapes(n)
        for name, _ in LIBRARIES_D4:
            actual = max(table[name][w] for w in shapes)
            if actual != limit:
                raise ValueError(f"{name} at size {n}: expected worst {limit}, got {actual}")


def uniform_means(table, max_size=8):
    shapes_by_size = {n: forge.shapes(n) for n in range(1, max_size + 1)}
    out = {}
    for name, _ in LIBRARIES_D4:
        costs = table[name]
        out[name] = {
            n: sum(costs[w] for w in shapes) / len(shapes)
            for n, shapes in shapes_by_size.items()
        }
    return out


def by_loops(table, size=8):
    """第 r 项是有 r 个循环的形状数量、各套库的调用总数。保留整数以便精确比较。"""
    if size < 0:
        raise ValueError("内部节点数需要为非负整数")
    counts = [0] * (size + 1)
    totals = {name: [0] * (size + 1) for name in table}
    for word in forge.shapes(size):
        r = word.count("r")
        counts[r] += 1
        for name, costs in table.items():
            totals[name][r] += costs[word]
    return counts, totals


def census(table, size):
    counts, totals = by_loops(table, size)
    return {"size": size, "counts": counts, "totals": totals, "mixed": dict(LIBRARIES_D4)}


def weighted_means(table, size=8, alphas=ALPHAS):
    counts, totals = by_loops(table, size)
    out = {name: {} for name in table}
    for alpha in alphas:
        rational = isinstance(alpha, Rational)
        if (not rational and not isfinite(alpha)) or alpha < 0:
            raise ValueError("循环权重需要是有限非负数")
        # 有理输入保留精确幂，浮点大权重用最高次项归一化。
        add = sum if rational else fsum
        weights = [alpha ** r if rational or alpha <= 1 else (1 / alpha) ** (size - r)
                   for r in range(size + 1)]
        denom = add(c * w for c, w in zip(counts, weights, strict=True))
        for name, row in totals.items():
            out[name][alpha] = add(c * w for c, w in zip(row, weights, strict=True)) / denom
    return out


def pairwise_wl(table, name_a, name_b, size=8):
    """返回 (a 胜, 平, b 胜) 的形状数。"""
    win_a = tie = win_b = 0
    ca, cb = table[name_a], table[name_b]
    for w in forge.shapes(size):
        if ca[w] < cb[w]:
            win_a += 1
        elif ca[w] > cb[w]:
            win_b += 1
        else:
            tie += 1
    return win_a, tie, win_b


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-size", type=int, default=8, help="精确枚举的最大内部节点数（默认 8）")
    cli.add_argument("--json", action="store_true", help="输出最大规模下按循环数汇总的整数数据")
    args = cli.parse_args()
    if args.max_size < 4:
        raise ValueError("--max-size must be at least 4")

    table = compute_costs(args.max_size)
    verify_worst(table, args.max_size)
    if args.json:
        print(json.dumps(census(table, args.max_size), separators=(",", ":")))
        return

    sizes = list(range(1, args.max_size + 1))
    print(f"[完成] 7 组容量四最小库在 n=0..{args.max_size} 上均达到精确最坏值 W(4, n)")
    print()
    print("Uniform mean call count (all ordered shapes of size n):")
    header = f"{'Library':18s}" + "".join(f"{'n=' + str(n):>9s}" for n in sizes)
    print(header)
    umeans = uniform_means(table, args.max_size)
    for name, _ in LIBRARIES_D4:
        row = f"{name:18s}" + "".join(f"{umeans[name][n]:9.4f}" for n in sizes)
        print(row)

    print()
    wsize = min(8, args.max_size)
    print(f"Loop-biased expected call count at size n={wsize} (weight proportional to alpha^#r):")
    header_a = f"{'Library':18s}" + "".join(f"{'a=' + f'{a:g}':>9s}" for a in ALPHAS)
    print(header_a)
    wmeans = weighted_means(table, size=wsize, alphas=ALPHAS)
    for name, _ in LIBRARIES_D4:
        row = f"{name:18s}" + "".join(f"{wmeans[name][a]:9.4f}" for a in ALPHAS)
        print(row)

    print()
    print(f"Pairwise shape comparison at size n={wsize} (win_A, tie, win_B; total={len(forge.shapes(wsize))}):")
    pairs = (
        ("compact 1 1", "compact 0 2"),
        ("doubleLoopSmall", "compact 1 1"),
        ("doubleLoopSmall", "compact 0 2"),
    )
    for na, nb in pairs:
        wa, t, wb = pairwise_wl(table, na, nb, size=wsize)
        print(f"  {na:16s} vs {nb:16s}: {wa:6d} / {t:6d} / {wb:6d}")


if __name__ == "__main__":
    main()
