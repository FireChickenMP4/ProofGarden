"""用有理数覆盖所有正循环权重，验证两组极限平均成本的赢家与交点。"""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
import json

import horizon
import ninth_rule_d3 as d3
from limit_cost import limit_interval, mixing, residual


# 变量 p 是叶与串联各自的概率，权重 a=(1-2p)/p² 随 p 增大而下降。
CUT = Fraction(1, 32)
END = Fraction(1, 2)
SCALE = 1 << 100
TAIL_LIMITS = {"F": 2, "rrrx": 22}


def alpha(p):
    return (1-2*p) / p**2


def norm(v):
    return sum(map(abs, v))


def inverse(rows):
    """Gauss-Jordan 消元，所有运算精确。"""
    n = len(rows)
    mat = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
           for i, row in enumerate(rows)]
    for i in range(n):
        pivot = next((j for j in range(i, n) if mat[j][i]), None)
        if pivot is None:
            raise ValueError("中点线性化矩阵奇异")
        mat[i], mat[pivot] = mat[pivot], mat[i]
        diag = mat[i][i]
        mat[i] = [x/diag for x in mat[i]]
        for j in range(n):
            if j != i and mat[j][i]:
                value = mat[j][i]
                mat[j] = [a-value*b for a, b in zip(mat[j], mat[i], strict=True)]
    return [row[n:] for row in mat]


def loop_bound(machine):
    """用循环边上的势消去未知分布。只接受每个状态上均满足同一等式的势。"""
    n = len(machine.loop)

    def walk(i, steps):
        value = 0
        for _ in range(steps):
            i, d = machine.loop[i]
            value += d
        return value

    # 机器的循环周期整除六。平均六个截断长度，寻找常数项和有理势。
    mean = Fraction(walk(0, n+6) - walk(0, n), 6)
    potential = [sum(walk(i, k) - k*mean for k in range(n, n+6))/6 for i in range(n)]
    if any(d + potential[j] - potential[i] != mean
           for i, (j, d) in enumerate(machine.loop)):
        raise ValueError("循环增量无法由统一势表示")
    slopes = [1 + potential[0] - 2*mean + d + potential[t] - potential[i] - potential[j]
              for i, row in enumerate(machine.seq) for j, (t, d) in enumerate(row)]
    boundary = [1 + potential[0] - v for v in potential]
    return mean, min(slopes), max(slopes), min(boundary), max(boundary)


def binary_overlap(machine):
    """找两棵规模相邻、根状态相同的纯串联树，排除单位圆上额外的奇点。"""
    levels = [{0}]
    for n in range(1, 7):
        row = {machine.seq[i][j][0] for l in range(n)
               for i in levels[l] for j in levels[n-1-l]}
        if row & levels[-1]:
            return n-1, n
        levels.append(row)
    raise ValueError("未证得相邻规模的纯串联树能达到同一状态")


def tail_cutoff(machines, names, winner):
    """高权重端的平均差至少为 n 乘正斜率再减去根状态的有限代价差。"""
    mu, _, high, _, upper = loop_bound(machines[winner])
    threshold = 1
    for rival in sorted(set(names) - {winner}):
        other, low, _, lower, _ = loop_bound(machines[rival])
        margin = min(other-mu, other-mu + CUT*(low-high))
        if margin <= 0:
            raise ValueError(f"循环主导区间未分离 {winner}, {rival}")
        threshold = max(threshold, (upper-lower)//margin + 1)
    return threshold


@dataclass(frozen=True)
class Estimate:
    value: Fraction
    slope: Fraction
    error: Fraction
    slope_error: Fraction


def estimate(machine, center, h):
    """用驻点方程在中点的逆矩阵，认证半宽 h 上的仿射近似和导数界。"""
    if not (CUT <= center-h <= center+h <= END and center < END):
        raise ValueError("区间超出证明范围")
    k, rem = divmod(center * SCALE, 1)
    if rem:
        raise ValueError("需要二进有理中点")
    v, defect, rate = residual(machine, k, SCALE)
    m, overlap = mixing(machine, v, k, SCALE)
    anchor = m*defect/overlap
    v = [Fraction(x, SCALE) for x in v]
    n, p = len(v), center
    states = range(n)
    # J 是 F 对概率向量的导数。行 i 表示沿第 i 个坐标变化时的输出。
    J = [[Fraction() for _ in states] for _ in states]
    b = [Fraction(i == 0) for i in states]
    reward_p = Fraction(1)
    reward_v = [Fraction() for _ in states]
    bound = 1
    for i, (t, d) in enumerate(machine.loop):
        bound = max(bound, abs(d))
        J[i][t] += 1-2*p
        reward_v[i] += (1-2*p)*d
        b[t] -= 2*v[i]
        reward_p -= 2*v[i]*d
        for j, (u, delta) in enumerate(machine.seq[i]):
            bound = max(bound, abs(delta))
            J[i][u] += p*v[j]
            J[j][u] += p*v[i]
            reward_v[i] += p*v[j]*delta
            reward_v[j] += p*v[i]*delta
            b[u] += v[i]*v[j]
            reward_p += v[i]*v[j]*delta
    # 加上各行均为 e_0 的矩阵，使逆在零和空间外也有定义。
    inv = inverse([[int(i == j) - J[i][j] + int(j == 0) for j in states] for i in states])
    D = max((norm(x-y for x, y in zip(row1, row2, strict=True))/2
             for row1, row2 in combinations(inv, 2)), default=Fraction())
    w = [sum(b[i]*inv[i][j] for i in states) for j in states]
    speed = norm(w)
    slope = reward_p + sum(w[i]*reward_v[i] for i in states)
    upper = center+h
    radius = 2*(anchor + D*defect + h*speed)
    change = 4*h + 2*upper*radius
    if 2*D*change >= 1:
        return None
    # 先约束驻点偏移，再单独保留线性项；两者均用同一个逆范数界。
    remainder = 4*h*radius + upper*radius**2
    error = bound * (D*defect + (1+D)*remainder)
    forcing = 4*radius + change*speed
    slope_error = bound * forcing * (1 + D/(1-D*change))
    return Estimate(rate*(1-p), slope, error, slope_error)


def reflect(rule):
    if rule == "x":
        return rule
    a, b = horizon.children(rule)
    if rule[0] == "r":
        return "r" + reflect(a)
    return "s" + reflect(b) + reflect(a)


class Comparison:
    def __init__(self, machines):
        self.machines = machines
        self.point = cache(self._point)
        self.box = cache(self._box)
        self.leaves = 0

    def _point(self, name, p):
        return limit_interval(self.machines[name], alpha(p))

    def _box(self, name, lo, hi):
        return estimate(self.machines[name], (lo+hi)/2, (hi-lo)/2)

    def cheaper(self, a, b, p):
        return self.point(a, p)[1] < self.point(b, p)[0]

    def bracket(self, a, b):
        """寻找窄区间。此处只认证端点的顺序，唯一性由全区间覆盖另证。"""
        lo, hi = CUT, END
        for _ in range(45):
            mid = (lo+hi)/2
            if self.cheaper(a, b, mid):
                lo = mid
            elif self.cheaper(b, a, mid):
                hi = mid
            else:
                raise ValueError("交点端点无法分离")
        if not (CUT < lo < hi < END and self.cheaper(a, b, lo) and self.cheaper(b, a, hi)):
            raise ValueError("交点未被严格包围")
        return lo, hi

    def cover(self, a, b, lo, hi, *, crossing=False, depth=0):
        """证明 g_b-g_a 为正，或在交点段证明它的导数为负。"""
        estimates = [self.box(name, lo, hi) for name in (a, b)]
        if all(estimates):
            x, y = estimates
            slope = y.slope - x.slope
            error = x.slope_error + y.slope_error
            if crossing:
                proved = slope + error < 0
            elif hi == END:
                # 两库在端点相等，需要在端点附近证得严格负导数。
                proved = slope + error < 0
            else:
                proved = (y.value - x.value > x.error + y.error + abs(slope)*(hi-lo)/2)
                if not proved and slope + error < 0:
                    proved = self.cheaper(a, b, hi)
                if not proved and slope - error > 0:
                    proved = self.cheaper(a, b, lo)
            if proved:
                self.leaves += 1
                return
        if depth >= 30:
            raise ValueError(f"无法证明 {a} 与 {b} 在 [{lo},{hi}] 的关系")
        mid = (lo+hi)/2
        self.cover(a, b, lo, mid, crossing=crossing, depth=depth+1)
        self.cover(a, b, mid, hi, crossing=crossing, depth=depth+1)

    def group(self, names, order):
        """order 按 p 递增排列。普通段和交点段必须完整拼接。"""
        names = set(names)
        if not set(order) <= names:
            raise ValueError("比较范围缺少指定赢家")
        if tail_cutoff(self.machines, names, order[0]) > TAIL_LIMITS[order[0]]:
            raise ValueError("高权重区间的有限规模界超过已报告范围")
        start = CUT
        roots = []
        for a, b in zip(order, order[1:]):
            left, right = self.bracket(a, b)
            if start >= left:
                raise ValueError("交点顺序异常")
            for rival in sorted(names - {a}):
                self.cover(a, rival, start, left if rival == b else right)
            self.cover(a, b, left, right, crossing=True)
            roots.append((alpha(right), alpha(left)))
            start = right
        for rival in sorted(names - {order[-1]}):
            self.cover(order[-1], rival, start, END)
        return roots


def verify(machines):
    rules = dict(horizon.libraries())
    if set(machines) != set(rules):
        raise ValueError("自动机目录不完整")
    for name, library in rules.items():
        expected = horizon.canonical(library)
        actual = machines[name]
        # JSON 把列表和元组统一成数组，同时可区分布尔、整数和浮点数。
        if json.dumps([actual.loop, actual.seq]) != json.dumps([expected.loop, expected.seq]):
            raise ValueError(f"自动机未绑定到对应规则库 {name}")
        binary_overlap(actual)
    if {reflect(t) for t in rules["srxx"]} != set(rules["sxrx"]):
        raise ValueError("基础库与新增镜像规则不再对称")
    comparison = Comparison(machines)
    result = {}
    for key, names, order in [
        ("four", "ABCDEFG", ["F", "B"]),
        ("ninth", d3.candidates(), ["rrrx", "rrx", "srxx"]),
    ]:
        pure = {frozenset(p for p in rules[name] if "r" not in p) for name in names}
        if len(pure) != 1:
            raise ValueError("零权重端点的纯串联库不一致")
        roots = comparison.group(set(names) - {"sxrx"}, order)
        result[key] = list(reversed(roots))
    return result, comparison.leaves


def chart_limits(tables):
    """与离线图使用同一批转移，交点按原权重 a 从小到大排列。"""
    roots, _ = verify({k: horizon.Automaton(**m) for k, m in tables.items()})
    result = {}
    for label, order in [("four", [["B"], ["F"]]),
                         ("ninth", [["srxx", "sxrx"], ["rrx"], ["rrrx"]])]:
        result[label] = {"first": order[0], "crossings": [
            {"interval": [str(lo), str(hi)], "tie": sorted(a+b), "after": b}
            for (lo, hi), a, b in zip(roots[label], order[:-1], order[1:], strict=True)
        ]}
    return result


if __name__ == "__main__":
    table = {k: horizon.canonical(lib) for k, lib in horizon.libraries()}
    intervals, count = verify(table)
    for key, roots in intervals.items():
        for lo, hi in roots:
            print(key, lo, hi)
    print(f"[完成] 全部正权重的极限成本比较，{count} 次区间证明")
