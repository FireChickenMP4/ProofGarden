"""用整数多项式在正实轴上比较总代价。只在一次变号或系数支配已充分时作结论。"""
from fractions import Fraction
from math import comb


def split(row):
    """把正实轴在 1 分开。分别代入 x/(2+x) 和 1+2x，左边乘以 (2+x)^n。"""
    n = len(row) - 1
    left = tuple(sum(row[k] * comb(n-k, j-k) for k in range(j+1)) << (n-j)
                 for j in range(n+1))
    right = tuple(sum(row[k] * comb(k, j) for k in range(j, n+1)) << j
                  for j in range(n+1))
    return left, right


def homogenize(row, p, q):
    """精确计算 q^n P(p/q)。"""
    value, power = 0, 1
    for c in reversed(row):
        value = value * p + c * power
        power *= q
    return value


def isolate(diff, index, scale):
    """输入区间按 t=a/(1+a) 二分。已知原变量 a 上的差值在此区间内由负转正一次。"""
    for _ in range(160):
        mid = 2 * index + 1
        scale *= 2
        sign = homogenize(diff, mid, scale - mid)
        if sign == 0:
            root = str(Fraction(mid, scale - mid))
            return [root, root]
        index = mid if sign < 0 else mid - 1
        q = scale - index
        if index and q > 1 and scale * 10**10 < q * (q - 1):
            if homogenize(diff, index, q) < 0 < homogenize(diff, index + 1, q - 1):
                return [str(Fraction(index, q)), str(Fraction(index + 1, q - 1))]
    raise ValueError("未能隔离唯一正根")


def envelope(rows):
    """返回最小代价的全部并列者和有理分界区间。无法认证的情形显式报错。"""
    if not rows or len({len(row) for row in rows.values()}) != 1 or any(
            not row or any(type(c) is not int for c in row) for row in rows.values()):
        raise ValueError("需要等长的非空整数系数向量")
    groups = {}
    for name in sorted(rows):
        groups.setdefault(tuple(rows[name]), []).append(name)
    original = {tuple(names): row for row, names in groups.items()}

    def visit(active, index, scale):
        # 当前区间为 index/scale < t < (index+1)/scale。
        # 只需在开区间比较，分割点单独考察，以免漏掉只在一点上的并列。
        live = {k: v for k, v in active.items()
                if not any(u != v and all(a <= b for a, b in zip(u, v, strict=True))
                           for u in active.values())}
        first = min(live, key=live.get)
        if len(live) == 1:
            return first, []
        if len(live) == 2:
            second = next(k for k in live if k != first)
            signs = [a > b for a, b in zip(live[first], live[second], strict=True) if a != b]
            # 消掉零系数后，前一段为负、后一段为正。除以最后一个负项的幂即严格递增。
            if signs == sorted(signs):
                diff = [a-b for a, b in zip(original[first], original[second], strict=True)]
                return first, [{"interval": isolate(diff, index, scale),
                                "tie": sorted(first + second), "after": list(second)}]
        if scale >= 1 << 48:
            raise ValueError("存在尚未分离的重根或交点")
        left, right = {}, {}
        for key, row in live.items():
            left[key], right[key] = split(row)
        start, lower = visit(left, 2*index, 2*scale)
        next_start, upper = visit(right, 2*index+1, 2*scale)
        minimum = min(map(sum, live.values()))
        tied = [k for k, row in live.items() if sum(row) == minimum]
        if len(tied) > 1:
            mid = 2*index + 1
            root = str(Fraction(mid, 2*scale-mid))
            lower.append({"interval": [root, root], "tie": sorted(k for g in tied for k in g),
                          "after": list(next_start)})
        return start, lower + upper

    first, crossings = visit(original, 0, 1)
    least = min(row[0] for row in rows.values())
    return {"zero": sorted(k for k, row in rows.items() if row[0] == least),
            "first": list(first), "crossings": crossings}
