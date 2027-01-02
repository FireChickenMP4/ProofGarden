"""以有理误差界认证充分大规模时三处选库分界的一阶偏移。"""
from fractions import Fraction as F

import horizon
from limit_cost import mixing, residual
from phase_limit import CUT, END, SCALE, Comparison, estimate, inverse, norm


PAIRS = (("B", "F"), ("srxx", "rrx"), ("rrx", "rrrx"))


def second(machine, p, h):
    """包围局部成本分子 H 在 w² 项的系数，w²=1-z，参数落在 p±h。"""
    k, rem = divmod(p*SCALE, 1)
    if rem or h < 0 or not CUT <= p-h <= p+h < END:
        raise ValueError("需要范围内的二进有理中点和非负半径")
    vector, defect, _ = residual(machine, k, SCALE)
    m, overlap = mixing(machine, vector, k, SCALE)
    v = [F(x, SCALE) for x in vector]
    states = range(len(v))
    q = 1-2*p
    J = [[F() for _ in states] for _ in states]
    gradient = [F() for _ in states]
    reward = F()
    bound = 1
    for i, (out, d) in enumerate(machine.loop):
        J[i][out] += q
        gradient[i] += q*d
        reward += q*d*v[i]
        bound = max(bound, abs(d))
        for j, (target, e) in enumerate(machine.seq[i]):
            J[i][target] += p*v[j]
            J[j][target] += p*v[i]
            gradient[i] += p*v[j]*e
            gradient[j] += p*v[i]*e
            reward += p*v[i]*v[j]*e
            bound = max(bound, abs(e))

    # 补全逆作用于任意行向量，故取全空间算子范数。
    K = inverse([[int(i == j)-J[i][j]+int(j == 0) for j in states] for i in states])
    D = max(map(norm, K))
    radius = 2*(m*defect/overlap + D*(defect+4*h))
    change = 4*h + 2*(p+h)*radius
    if 2*D*change >= 1:
        raise ValueError("区间过宽，无法包围逆矩阵")

    # 一阶向量为 -sqrt((1-p)/p) 乘以 t。二阶方程只用到其平方。
    t = K[0]
    if min(t) < 0 or sum(t) != 1:
        raise ValueError("一阶归一化向量异常")
    rhs = [-x for x in v]
    rhs[0] += p + 1/(2*p)
    local = F()
    for i in states:
        for j, (target, e) in enumerate(machine.seq[i]):
            weight = (1-p)*t[i]*t[j]
            rhs[target] += weight
            local += weight*e
    u = [sum(rhs[i]*K[i][j] for i in states) for j in states]
    value = sum(x*y for x, y in zip(gradient, u, strict=True)) + local - reward

    # 分别传播一阶向量、二阶方程右边、二阶向量以及局部增量的误差。
    dt = D*change
    dr = 2*dt + radius + 2*h + h/(2*(p-h)**2)
    du = D*(dr+change*norm(u))/(1-D*change)
    error = bound*(du+change*norm(u)+2*dt+4*h+radius)
    return value, error


def shift(left, right, lo, hi):
    """给定已认证的交点括区，包围 n 乘以原权重的分界偏移的极限。"""
    p, h = (lo+hi)/2, (hi-lo)/2
    a, b = (estimate(machine, p, h) for machine in (left, right))
    if a is None or b is None:
        raise ValueError("斜率未获认证")
    slope, ds = a.slope-b.slope, a.slope_error+b.slope_error
    if abs(slope) <= ds:
        raise ValueError("交点非横截或斜率范围过宽")
    x, ex = second(left, p, h)
    y, ey = second(right, p, h)
    # (1-p)/p³ 在正概率区间单调，另两个因子各自取包围区间两端。
    values = [-(1-r)*numerator/(r**3*denominator)
              for r in (lo, hi)
              for numerator in (x-y-ex-ey, x-y+ex+ey)
              for denominator in (slope-ds, slope+ds)]
    return min(values), max(values)


def brackets():
    rules = dict(horizon.libraries())
    machines = {k: horizon.canonical(rules[k]) for k in sorted({x for ab in PAIRS for x in ab})}
    compare = Comparison(machines)
    for a, b in PAIRS:
        # 原权重递增时 p 递减，故 p 坐标中的赢家顺序颠倒。
        lo, hi = compare.bracket(b, a)
        yield a, b, shift(machines[a], machines[b], lo, hi)


if __name__ == "__main__":
    for first, last, (lower, upper) in brackets():
        scale = 10**6
        print(first, last, (lower*scale)//1, -((-upper*scale)//1), "单位 10^-6")
