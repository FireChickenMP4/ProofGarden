"""容量三（8 模板唯一最优库）添加第 9 条候选模板的收益分析（新版 Open Problem 3）。

本脚本在 n = 0..max_size（默认 8）的全部有序形状上做精确动态规划，
比较全部 20 条容量 ≤ 3 的合格第 9 条规则相对 8 模板基线的节省调用数：
1. 等形状权重（all shapes in 0..max_size）；
2. 等规模权重（sizes 1..max_size 各占相等权重，给出单规模平均节省）；
3. 循环偏置工作负载（n = max_size，权重 proportional to alpha^#r）；
4. 仅在 n = 0..max_size 有限枚举上成立，不替代任意规模证明。
"""
import argparse
import json
from math import isfinite
from numbers import Rational

import controls
import forge


ALPHAS = (0.1, 0.25, 0.5, 0.75, 1.0, 2.0, 5.0, 10.0, 20.0)


def base_eight():
    """容量三唯一最优 8 模板库（compact 0 1）。"""
    pure = [w for n in range(2, 4) for w in forge.shapes(n) if "r" not in w]
    return pure + ["rsxx"]


def candidates():
    """全部符合容量三（2 ≤ size ≤ 3）且不在基线库中的候选第 9 条模板。"""
    base = set(base_eight())
    return [w for n in range(2, 4) for w in forge.shapes(n) if w not in base]


def cost_index(max_size):
    """在同一张根匹配表上计算基线与各候选，供枚举和逐树复核共用。"""
    menu = base_eight() + candidates()
    index = {}
    for n in range(1, max_size + 1):
        for w in forge.shapes(n):
            root = controls.holes(w, "rx" if w[0] == "r" else "sxx")
            index[w] = root, {p: args for p in menu if (args := controls.holes(w, p)) is not None}
    return index


def analyze(max_size=8, alphas=ALPHAS, *, include_census=False):
    """返回基线统计及全部 20 条候选规则在各权重下的精确对比结果。"""
    if max_size < 3:
        raise ValueError("max_size must be at least 3")
    base = base_eight()
    cands = candidates()
    shapes_by_n = {n: forge.shapes(n) for n in range(0, max_size + 1)}

    alphas = tuple(alphas)
    if any((not isinstance(a, Rational) and not isfinite(a)) or a < 0 for a in alphas):
        raise ValueError("循环权重需要是有限非负数")

    index = cost_index(max_size)
    base_cost = controls.costs(index, base)
    counts = [0] * (max_size + 1)
    for w in shapes_by_n[max_size]:
        counts[w.count("r")] += 1
    savings = {}

    base_by_n = {n: sum(base_cost[w] for w in shapes_by_n[n]) for n in range(0, max_size + 1)}
    base_total = sum(base_by_n.values())
    total_shapes = sum(len(shapes_by_n[n]) for n in range(0, max_size + 1))

    rows = []
    for cand in cands:
        cost = controls.costs(index, base + [cand])
        savings[cand] = [0] * len(counts)
        for w in shapes_by_n[max_size]:
            savings[cand][w.count("r")] += base_cost[w] - cost[w]
        saved_by_n = {
            n: base_by_n[n] - sum(cost[w] for w in shapes_by_n[n])
            for n in range(0, max_size + 1)
        }
        total_saved = sum(saved_by_n.values())
        mean_saved_by_n = {n: saved_by_n[n] / len(shapes_by_n[n]) for n in range(1, max_size + 1)}
        equal_size_saved = sum(mean_saved_by_n.values()) / max_size
        equal_shape_saved = total_saved / total_shapes
        rows.append({
            "rule": cand,
            "size": cand.count("r") + cand.count("s"),
            "loops": cand.count("r"),
            "total_saved": total_saved,
            "equal_shape_saved": equal_shape_saved,
            "equal_size_saved": equal_size_saved,
            "saved_by_n": saved_by_n,
        })
    rows.sort(key=lambda r: (-r["total_saved"], r["rule"]))

    biased_rankings = {}
    for alpha in alphas:
        # 消去共同分母，用整数比较收益，输出均值时才舍入。
        num, den = alpha.as_integer_ratio()
        weights = [num ** r * den ** (max_size - r) for r in range(max_size + 1)]
        denom = sum(c * w for c, w in zip(counts, weights, strict=True))
        scores = {cand: sum(c * w for c, w in zip(row, weights, strict=True))
                  for cand, row in savings.items()}
        key = "0" if num == 0 else str(alpha).removesuffix(".0")
        biased_rankings[key] = [
            {"rule": cand, "mean_saved": scores[cand] / denom}
            for cand in sorted(cands, key=lambda c: (-scores[c], c))
        ]

    result = {
        "max_size": max_size,
        "base_library": base,
        "total_shapes": total_shapes,
        "base_total_cost": base_total,
        "candidate_count": len(cands),
        "rows": rows,
        "biased_rankings_at_max_size": biased_rankings,
    }
    if include_census:
        result["census"] = {"counts": counts, "savings": savings}
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-size", type=int, default=8, help="精确枚举的最大内部节点数（默认 8）")
    cli.add_argument("--json", action="store_true", help="输出 JSON 格式结果")
    args = cli.parse_args()

    result = analyze(max_size=args.max_size)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return

    nmax = result["max_size"]
    print(f"[完成] 容量三 8 模板基线，n=0..{nmax} 共 {result['total_shapes']} 种形状，基线总调用 {result['base_total_cost']}")
    print(f"比较全部 {result['candidate_count']} 条合格第 9 条模板（有限枚举，权重在每列标明）：")
    print()
    print(f"{'rule':8s} {'sz':>2s} {'#r':>2s} {'total':>8s} {'eq_shape':>10s} {'eq_size':>10s}  " +
          " ".join(f"{'n='+str(n):>7s}" for n in range(2, nmax + 1)))
    for row in result["rows"]:
        print(
            f"{row['rule']:8s} {row['size']:2d} {row['loops']:2d} "
            f"{row['total_saved']:8d} {row['equal_shape_saved']:10.5f} {row['equal_size_saved']:10.5f}  " +
            " ".join(f"{row['saved_by_n'][n]:7d}" for n in range(2, nmax + 1))
        )

    print()
    print(f"Loop-biased expected calls saved at size n={nmax} (weight proportional to alpha^#r), top 3:")
    for alpha_str, ranking in result["biased_rankings_at_max_size"].items():
        top3 = ", ".join(f"{r['rule']}:{r['mean_saved']:.4f}" for r in ranking[:3])
        print(f"  alpha={alpha_str:>4s}: {top3}")


if __name__ == "__main__":
    main()
