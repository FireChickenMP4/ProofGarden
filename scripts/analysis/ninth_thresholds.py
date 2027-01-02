"""固定 n = 8，把第九条规则的全部正实权重比较化成两个整数多项式。"""
import argparse
from fractions import Fraction
import json

import ninth_rule_d3 as d3


# 端点以十进制字符串保存。Fraction 会精确读取，不经过浮点数。
BRACKETS = (("0.68808711", "0.68808712"), ("13.05974002", "13.05974003"))


def evaluate(coefficients, x):
    value = 0
    for c in reversed(coefficients):
        value = value * x + c
    return value


def difference(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


def crossing(diff, bounds):
    """除以最后一个负系数对应的正幂，所得函数在正半轴严格递增。"""
    signs = [c > 0 for c in diff if c]
    if not signs or signs[0] or not signs[-1] or signs != sorted(signs):
        raise ValueError("系数必须先负后正且只变号一次")
    left, right = map(Fraction, bounds)
    if not (0 < left < right and evaluate(diff, left) < 0 < evaluate(diff, right)):
        raise ValueError("分界端点不能隔离唯一正根")
    return {"difference": diff, "interval": list(bounds)}


def certify(census, brackets=BRACKETS):
    counts, savings = census["counts"], census["savings"]
    if set(savings) != set(d3.candidates()) or len(counts) != 9 or sum(counts) != 41586:
        raise ValueError("需要规模八的全部形状及全部二十条规则")
    for row in [counts, *savings.values()]:
        if len(row) != 9 or any(type(x) is not int or x < 0 for x in row):
            raise ValueError("需要九项非负整数向量")
    if not counts[0] or any(row[0] for row in savings.values()):
        raise ValueError("零循环的分母或收益不符")
    if savings["srxx"] != savings["sxrx"]:
        raise ValueError("镜像规则收益不同")
    leaders = ("srxx", "rrx", "rrrx")
    dominated = {}
    for key in sorted(set(savings) - {*leaders, "sxrx"}):
        for better in leaders:
            diff = difference(savings[better], savings[key])
            if min(diff) >= 0 and max(diff) > 0:
                dominated[key] = better
                break
        else:
            raise ValueError(f"缺少逐项支配证据 {key}")
    if Fraction(brackets[0][1]) >= Fraction(brackets[1][0]):
        raise ValueError("分界区间必须分离且递增")
    crossings = [crossing(difference(savings[b], savings[a]), bounds)
                 for a, b, bounds in zip(leaders[:-1], leaders[1:], brackets, strict=True)]
    return {"dominated": dominated, "crossings": crossings}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    data = d3.analyze(8, (), include_census=True)["census"]
    proof = certify(data)
    if args.json:
        print(json.dumps({"census": data, **proof}, indent=2))
    else:
        print("[完成] α = 0 时 20 条并列，α > 0 时排除 16 条")
        for i, item in enumerate(proof["crossings"], 1):
            lo, hi = item["interval"]
            print(f"{lo} < α{i} < {hi}，差多项式从常数项到最高次项 {item['difference']}")
        print("随 α 增大，srxx 与 sxrx 并列 -> rrx -> rrrx。分界处相邻两组并列。")
