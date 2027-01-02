"""按内部节点数和循环数，精确汇总容量三与四的最少定理调用数。"""
import argparse
from dataclasses import asdict, dataclass
from functools import cache
import json
from math import comb
from pathlib import Path

import controls
import distribution_d4 as d4
import ninth_rule_d3 as d3
from envelope import envelope


LIMIT = 64
from scripts import layout

VIEWER_DATA = layout.EXHIBITS / "docs" / "atlas-data.js"


def ninth_libraries():
    base = tuple(d3.base_eight())
    yield "base", base
    for rule in d3.candidates():
        yield rule, (*base, rule)


def libraries():
    yield from ninth_libraries()
    for letter, (_, mixed) in zip("ABCDEFG", d4.LIBRARIES_D4, strict=True):
        yield letter, (*d4.pure_d4(), *mixed)


@dataclass(frozen=True)
class Automaton:
    """叶子状态为 0，代价为 1。每项转移返回 (目标状态, 相对直接子树的代价增量)。"""
    loop: tuple
    seq: tuple

    def minimize(self):
        """仅当放到任意父节点两侧都产生相同增量与等价状态时才合并。"""
        states = range(len(self.loop))
        part = [0] * len(states)

        def edge(transition):
            state, delta = transition
            return part[state], delta

        while True:
            classes = {}
            refined = []
            for i in states:
                signature = (part[i], edge(self.loop[i]),
                             tuple(edge(self.seq[i][j]) for j in states),
                             tuple(edge(self.seq[j][i]) for j in states))
                refined.append(classes.setdefault(signature, len(classes)))
            if refined == part:
                break
            part = refined
        reps = [part.index(i) for i in range(len(classes))]
        return Automaton(tuple(edge(self.loop[i]) for i in reps),
                         tuple(tuple(edge(self.seq[i][j]) for j in reps) for i in reps))


def children(word):
    if word[0] == "r":
        return word[1:], "x"
    split = controls.boundary(word, 1)
    return word[1:split], word[split:]


def compile_rules(rules):
    """每个真子模式记录 代价(树) - 各洞代价之和。失配用 None，洞恒为 0。"""
    slots = {"x": 0}
    sub = {"r": [], "s": []}
    roots = {"r": [], "s": []}

    def slot(p):
        if p not in slots:
            i, j = map(slot, children(p))
            slots[p] = len(slots)
            sub[p[0]].append((slots[p], i, j))
        return slots[p]

    for rule in rules:
        try:
            complete = controls.boundary(rule) == len(rule)
        except (IndexError, KeyError):
            complete = False
        if rule == "x" or not complete:
            raise ValueError("需要完整的非叶模板")
        roots[rule[0]].append(tuple(map(slot, children(rule))))
    leaf = (0,) + (None,) * (len(slots) - 1)
    states, ids = [leaf], {leaf: 0}

    def step(op, a, b=leaf):
        best = 0  # 单节点基本规则始终可用。
        for i, j in roots[op]:
            if a[i] is not None and b[j] is not None:
                best = max(best, a[i] + b[j])
        delta = 1 - best
        child = list(leaf)
        for q, i, j in sub[op]:
            if a[i] is not None and b[j] is not None:
                child[q] = delta + a[i] + b[j]
        key = tuple(child)
        if key not in ids:
            ids[key] = len(states)
            states.append(key)
        return ids[key], delta

    # 每个新状态只需与它自己及更早的状态配对，保留串联的两个方向。
    loop, seq = [], []
    for i, state in enumerate(states):
        loop.append(step("r", state))
        seq.append([step("s", state, states[j]) for j in range(i + 1)])
        for j in range(i):
            seq[j].append(step("s", states[j], state))
    return Automaton(tuple(loop), tuple(map(tuple, seq)))


def multiplicities(n):
    """串联骨架有 b 个内部节点，r 个循环分配到骨架的 2b+1 个位置。"""
    return [comb(2*b, b) // (b+1) * comb(n+b, n-b) for b in range(n, -1, -1)]


def totals(machine, limit):
    """第 n 行第 r 项是全部 n 个内部节点、r 个循环的有序树的最小代价之和。"""
    if limit < 0:
        raise ValueError("规模应非负")
    # 在足够大的二进制基数上代入循环变量，一次整数乘法完成一次多项式卷积。
    # 每棵树总有逐节点方案。所有最终系数都非负且小于基数，中间增量可以为负。
    width = ((2*limit + 1) * sum(multiplicities(limit))).bit_length()
    base = 1 << width

    def unpack(value, n):
        row = [(value >> (width*r)) % base for r in range(n + 1)]
        if value >> (width*(n + 1)):
            raise ValueError("总代价超出系数范围")
        return row

    counts = [[(0, 1)]]
    mass, cost = [1], [1]
    for n in range(1, limit + 1):
        row = [0] * len(machine.loop)
        total = cost[-1]
        for q, c in counts[-1]:
            target, delta = machine.loop[q]
            row[target] += c * base
            total += c * delta
        total *= base
        for left in range(n):
            right = n - 1 - left
            # 左右子树的总代价与根状态无关。对称求和后只需保留一侧乘二。
            total += 2 * cost[left] * mass[right]
            for i, a in counts[left]:
                edges = machine.seq[i]
                for j, b in counts[right]:
                    target, delta = edges[j]
                    pairs = a * b
                    row[target] += pairs
                    total += pairs * delta
        counts.append([(q, c) for q, c in enumerate(row) if c])
        mass.append(sum(row))
        if unpack(mass[-1], n) != multiplicities(n):
            raise ValueError(f"规模 {n} 的循环数分布不一致")
        cost.append(total)
    return [unpack(value, n) for n, value in enumerate(cost)]


@cache
def canonical(rules):
    """按不可变规则元组缓存小型约化机器，供数值计算与定理验证共用。"""
    return compile_rules(rules).minimize()


def compute(limit):
    """分别构建所有机器，保留最小化的转移表以便独立计算任意有理权重。"""
    machines, costs = {}, {}
    for name, rules in libraries():
        machine = canonical(rules)
        machines[name] = asdict(machine)
        costs[name] = totals(machine, limit)
    phases = {}
    for label, names in [("four", "ABCDEFG"), ("ninth", d3.candidates())]:
        phases[label] = [envelope({k: costs[k][n] for k in names}) for n in range(limit+1)]
    return {"limit": limit, "machines": machines, "phases": phases, "costs": costs,
            "counts": [multiplicities(n) for n in range(limit+1)]}


def verify_small(data, limit):
    """独立枚举，逐库逐规模逐循环数核对。原始算法始终计入所有可匹配模板。"""
    if limit > data["limit"]:
        raise ValueError("核对范围超出计算范围")
    costs = data["costs"]
    if set(costs) != set(dict(libraries())):
        raise ValueError("需要两个实验的全部规则库")
    series = d4.compute_costs(limit)
    for n in range(limit+1):
        counts, table = d4.by_loops(series, n)
        if data["counts"][n] != counts:
            raise ValueError(f"规模 {n} 的树数不符")
        for k, (name, _) in zip("ABCDEFG", d4.LIBRARIES_D4, strict=True):
            if costs[k][n] != table[name]:
                raise ValueError(f"容量四逐项核对失败 {n} {k}")
    index = d3.cost_index(limit)
    for name, rules in ninth_libraries():
        rows = [[0] * (n+1) for n in range(limit+1)]
        for tree, cost in controls.costs(index, rules).items():
            loops = tree.count("r")
            rows[loops + tree.count("s")][loops] += cost
        if rows != costs[name][:limit+1]:
            raise ValueError(f"容量三逐项核对失败 {name}")


def viewer_data(data):
    # 前端只需转移表和有理分界，选中一个权重后再用 BigInt 计算均值。
    from phase_limit import chart_limits

    subset = {k: data[k] for k in ("limit", "phases", "machines")}
    subset["limits"] = chart_limits(data["machines"])
    body = json.dumps(subset, separators=(",", ":"))
    return "// python3 horizon.py --viewer\nconst atlasData = " + body + ";\n"


def describe(phase):
    text = ",".join(phase["first"])
    for cut in phase["crossings"]:
        a, b = cut["interval"]
        root = a if a == b else f"({a}, {b})"
        text += f" -> {root} [{','.join(cut['tie'])}] -> {','.join(cut['after'])}"
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-size", type=int, default=LIMIT)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="输出所有整数系数、转移和有理分界")
    mode.add_argument("--viewer", action="store_true", help="输出离线页面所用数据")
    mode.add_argument("--check", action="store_true", help="复核小规模枚举与离线数据")
    args = parser.parse_args()
    if args.max_size < 0:
        parser.error("--max-size 应非负")
    if (args.check or args.viewer) and args.max_size != LIMIT:
        parser.error(f"页面使用固定上限 {LIMIT}")
    data = compute(args.max_size)
    if args.json:
        from phase_limit import chart_limits

        data["limits"] = chart_limits(data["machines"])
        print(json.dumps(data, separators=(",", ":")))
    elif args.viewer:
        print(viewer_data(data), end="")
    elif args.check:
        from limit_cost import check_points

        verify_small(data, 8)
        check_points(data)
        if VIEWER_DATA.read_text(encoding="utf-8") != viewer_data(data):
            raise ValueError("离线选库图与计算结果不一致")
        print(f"[完成] {len(data['machines'])} 个库逐项核对至规模 8，正权重分界复核至规模 {LIMIT}，全正权重极限分界")
    else:
        print("每行从左至右按正权重递增排列，方括号列出分界上的并列者。")
        for n in range(args.max_size+1):
            print(n, "容量四", describe(data["phases"]["four"][n]))
            print(n, "第九条", describe(data["phases"]["ninth"][n]))


if __name__ == "__main__":
    main()
