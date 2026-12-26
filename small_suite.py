"""容量四的最少逐题检查数。精确验证下界见证，并求出通过给定测试的极小库。"""
from functools import cache
from itertools import product

import controls
import distribution_d4 as d4
import forge


TREES = tuple(t for n in range(5) for t in forge.shapes(n))
POOL = frozenset(TREES) - {"x", "rx", "sxx"}
PURE = frozenset(d4.pure_d4())
LARGE = PURE - {"sxsxx", "ssxxx"}
OPTIMA = tuple(PURE.union(extra) for _, extra in d4.LIBRARIES_D4)
INDEX = {}
for tree in TREES[1:]:
    root = "rx" if tree[0] == "r" else "sxx"
    INDEX[tree] = controls.holes(tree, root), {
        p: args for p in sorted(POOL) if (args := controls.holes(tree, p)) is not None}


def limit(t):
    return d4.worst_d4(t.count("r") + t.count("s"))


def failures(library):
    costs = controls.costs(INDEX, library)
    return frozenset(t for t in TREES if costs[t] > limit(t))


def witnesses():
    """前 29 个失败集两两不交。最后两个约束等号情况。"""
    for t in sorted(LARGE):
        if t.count("s") == 4:
            yield (OPTIMA[0] - {t}) | {"rrx"}
    for old, new in zip("sssxxxx ssxsxxx ssxxsxx sxssxxx sxsxsxx".split(),
                        "ssxxrx srxsxx rsxsxx sxsxrx sxsrxx".split(), strict=True):
        yield (OPTIMA[1] - {old}) | {new}
    for old, new in product(("rssxxx", "rsxsxx"), ("sxrx", "srxx")):
        yield (OPTIMA[0] - {old}) | {new}
    yield (OPTIMA[2] - {"rsxx"}) | {"sxrsxx"}
    yield (OPTIMA[3] - {"rsxx"}) | {"srsxxx"}
    for extra in (
        "srsxxx srxx ssxxx sxrsxx sxrx", "srsxxx srxx sxrsxx sxrx sxsxx",
        "srxx ssxxx sxrsxx sxrx sxsxx", "rrsxx srsxxx ssxxx sxrx sxsxx",
        "rsxx srsxxx srxx ssxxx sxrsxx", "rsxx srsxxx sxrsxx sxrx sxsxx",
    ):
        yield LARGE.union(extra.split())


@cache
def plans(tree):
    """保留每个切法用过的附加规则及实际成本。同一条规则可多次使用。"""
    if tree == "x":
        return [(frozenset(), 1)]
    plain, extra = INDEX[tree]
    out = []
    for p, holes in [(None, plain), *extra.items()]:
        root = frozenset([p]) if p else frozenset()
        for children in product(*(plans(x) for x in holes)):
            rules = root.union(*(s for s, _ in children))
            out.append((rules, 1 + sum(c for _, c in children)))
    return out


def minimal(sets):
    kept = []
    for s in sorted(set(sets), key=len):
        if not any(t <= s for t in kept):
            kept.append(s)
    return frozenset(kept)


@cache
def requirements(tree):
    return minimal(s for s, cost in plans(tree) if cost <= limit(tree))


def passing_bases(suite):
    """逐题合取，去掉超预算项及已有更小可行子集的项。"""
    forced = PURE.intersection(suite)
    bases = frozenset([forced])
    for t in sorted(suite - forced, key=lambda x: (len(requirements(x)), x)):
        options = requirements(t)
        if frozenset() in options:
            continue
        bases = minimal(a | b for a in bases for b in options if len(a | b) <= 24)
    return bases


def verify():
    for p in PURE:
        if requirements(p) != {frozenset([p])}:
            raise ValueError("纯串联测试未能强制其模板")
    misses = []
    for library in witnesses():
        if len(library) != 24 or not library <= POOL:
            raise ValueError("无效的下界见证")
        misses.append(failures(library))
    blocks = misses[:29]
    if len(misses) != 31 or not all(misses) or sum(map(len, blocks)) != len(frozenset.union(*blocks)):
        raise ValueError("需要 29 个非空且两两不交的失败集以及两个约束")
    candidates = [frozenset(s) for s in product(*map(sorted, blocks))
                  if all(m.intersection(s) for m in misses[29:])]
    if len(candidates) != 9:
        raise ValueError("等号候选数不符")
    for suite in candidates:
        if passing_bases(suite) != set(OPTIMA):
            raise ValueError("存在额外通过测试的库")
    # 检验所有最小方案的交集。两道纯串联小题在更大的合格方案中可以分别省去。
    mandatory = frozenset.union(*(s for s in misses if len(s) == 1))
    for t in frozenset.intersection(*candidates) - mandatory:
        if passing_bases(frozenset(TREES) - {t}) != set(OPTIMA):
            raise ValueError("还有未记录的必选测试")
    return mandatory, candidates


if __name__ == "__main__":
    required, suites = verify()
    print(f"[完成] 全集 {len(TREES)}，必选 {len(required)}，最小 {len(suites[0])}，方案 {len(suites)}")
    for i, suite in enumerate(suites, 1):
        print(i, " ".join(sorted(suite - PURE)))
