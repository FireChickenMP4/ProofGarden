"""给定正有理循环权重，严格包围无限规模时每个内部节点的平均调用数。"""
from fractions import Fraction
from math import isqrt


def critical_floor(alpha, scale):
    """p 为叶和串联各自的概率，满足 alpha*p² + 2p = 1。"""
    if not isinstance(alpha, (int, Fraction)) or alpha <= 0:
        raise ValueError("权重必须是正有理数")
    a, b = alpha.numerator, alpha.denominator
    return (isqrt(b*(a+b)*scale*scale) - b*scale) // a


def residual(machine, k, scale):
    """v/scale 是概率向量。每步重新计算残差，取整和停止条件只影响包围精度。"""
    s = scale
    v = [s] + [0] * (len(machine.loop)-1)
    for _ in range(3000):
        image = [k*s*s] + [0] * (len(v)-1)
        reward = image[0]
        for i, vi in enumerate(v):
            q, d = machine.loop[i]
            weight = (s-2*k)*vi*s
            image[q] += weight
            reward += d * weight
            for j, vj in enumerate(v):
                q, d = machine.seq[i][j]
                weight = k*vi*vj
                image[q] += weight
                reward += d * weight
        defect = sum(abs(x*s*s-y) for x, y in zip(v, image, strict=True))
        if defect <= 1000*s*s:
            return v, Fraction(defect, s**3) + Fraction(4, s), Fraction(reward, (s-k)*s*s)
        v = [x // (s*s) for x in image]
        v[0] += s - sum(v)
    raise ValueError("未找到足够精确的概率向量")


def mixing(machine, v, k, s):
    """用真实误差传播矩阵的逐项下界证明零和向量的收缩率。每步分母为 s²。"""
    if (not 0 < k or 2*(k+1) > s or len(v) != len(machine.loop)
            or any(x < 0 for x in v) or sum(v) != s):
        raise ValueError("需要有效概率向量和非负的逐项下界")
    states = range(len(v))
    lower = [[0] * len(v) for _ in states]
    for i in states:
        row = lower[i]
        row[machine.loop[i][0]] += (s - 2*k - 2)*s
        # 真实分布在叶状态的质量至少为 p，下取整后仍是有效下界。
        row[machine.seq[0][i][0]] += k*k
        for j in states:
            row[machine.seq[i][j][0]] += k*v[j]
    power = lower
    for m in range(1, 13):
        overlap = min(sum(min(a, b) for a, b in zip(x, y, strict=True))
                      for x in power for y in power)
        if overlap > 0:
            return m, Fraction(overlap, s**(2*m))
        power = [[sum(power[i][h]*lower[h][j] for h in states) for j in states]
                 for i in states]
    raise ValueError("未证得严格收缩")


def limit_interval(machine, alpha, scale=10**32):
    """返回严格有理上下界。只用整数和 Fraction。"""
    if type(scale) is not int or scale <= 0:
        raise ValueError("概率精度必须为正整数")
    k = critical_floor(alpha, scale)
    if k <= 0 or 2*(k+1) > scale:
        raise ValueError("请提高概率精度")
    v, defect, center = residual(machine, k, scale)
    m, overlap = mixing(machine, v, k, scale)
    bound = max(1, *(abs(d) for row in (machine.loop, *machine.seq) for _, d in row))
    radius = bound * (2*m*defect/overlap + Fraction(12, scale))
    return center-radius, center+radius


# 每项依次给出容量四与新增规则两组比较，各自列出规模 64 和最终赢家。
POINTS = {
    "0.1": ("B", "B", "srxx/sxrx", "srxx/sxrx"),
    "0.6": ("B", "F", "srxx/sxrx", "srxx/sxrx"),
    "0.677": ("F", "F", "rrx", "srxx/sxrx"),
    "1": ("F", "F", "rrx", "rrx"),
    "10.8": ("F", "F", "rrrx", "rrx"),
    "11": ("F", "F", "rrrx", "rrrx"),
}


def strict_group(bounds):
    """镜像对由逐棵反射保证均值相等。其余未分离的候选不能断言并列。"""
    best_upper = min(hi for lo, hi in bounds.values())
    winners = sorted(name for name, (lo, hi) in bounds.items() if lo <= best_upper)
    if len(winners) > 1 and winners not in (["srxx", "sxrx"], ["C", "D"]):
        raise ValueError(f"候选区间仍有交叠 {winners}")
    others = [lo for name, (lo, hi) in bounds.items() if name not in winners]
    gap = min(others) - max(bounds[name][1] for name in winners)
    if gap <= 0:
        raise ValueError("未证得严格间隔")
    return "/".join(winners), gap


def compare(data, alpha):
    from envelope import homogenize
    from horizon import Automaton
    from ninth_rule_d3 import candidates
    result = []
    for names in ("ABCDEFG", candidates()):
        finite = {name: homogenize(data["costs"][name][64], alpha.numerator, alpha.denominator)
                  for name in names}
        first = min(finite.values())
        winners = "/".join(sorted(k for k in names if finite[k] == first))
        intervals = {k: limit_interval(Automaton(**data["machines"][k]), alpha) for k in names}
        eventual, gap = strict_group(intervals)
        result.append((winners, eventual, gap))
    return result


def check_points(data):
    for text, expected in POINTS.items():
        row = compare(data, Fraction(text))
        if tuple(x for a, b, _ in row for x in (a, b)) != expected:
            raise ValueError(f"规模 64 或极限赢家不符 {text}")
        if any(gap <= Fraction(1, 100000) for _, _, gap in row):
            raise ValueError(f"极限胜差过小 {text}")


if __name__ == "__main__":
    import argparse
    import horizon
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alpha", type=Fraction, help="正有理数，例如 3/5，默认复核六个权重")
    args = parser.parse_args()
    if args.alpha is not None and args.alpha <= 0:
        parser.error("权重应为正数")
    data = horizon.compute(64)
    for a in [args.alpha] if args.alpha is not None else map(Fraction, POINTS):
        for label, (now, later, gap) in zip(("容量四", "第九条"), compare(data, a), strict=True):
            digits = gap.numerator * 10**9 // gap.denominator
            print(f"{a} {label}  规模 64 {now}  最终 {later}  极限胜差下界 {digits}/10^9")
