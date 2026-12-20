"""把 Lean 已证明正确的最小值，与生成器和历史对照的每个规划值逐一比较。"""
import argparse
from collections import Counter
import json

import arena
from arena import require
import boundary
import census
import compose
import controls
import forge
import lab


def build():
    boundary.build()
    lib = lab.ROOT/".lake/build/lib/Boundary"
    for part in ("Minimum","Small","Audit","Tally","PairCheck"):
        text = lab.execute(["lean","-j1","-o",str(lib/(part+".olean")),"Boundary/"+part+".lean"])
        require("warning:" not in text and "sorryAx" not in text and "ofReduceBool" not in text,
                "存在警告或额外依赖 "+part)
        if part == "Minimum":
            for theorem in ("least","larger_library","no_worse","at_most_schedule","strict_gap"):
                require("Garden.Minimum."+theorem in text,"缺少定理 "+theorem)
        if part == "Tally":
            baseline = text.splitlines()
    return baseline


def check_programs(lines, model):
    ax, sharp, same, *rows = lines
    require("thirteen_calls" in ax and "sharp" in sharp and "same_worst" in same and
            all(s not in ax+sharp+same for s in ("sorryAx","ofReduceBool")), "八节点定理核对失败")
    rules = []
    for keys in compose.LIBRARIES.values():
        require(rows.pop(0) == "LIB "+",".join(keys),"目录或排序不同")
        rules.append(compose.rules(keys))
    cursor = 0
    last = []
    hard_ids = {c["index"] for c in model["hard"]}
    for n in range(9):
        totals = Counter()
        for i,word in enumerate(forge.shapes(n)):
            tree = forge.parse(word)
            leaves = {k:"leaf" for op,k,_ in forge.subtree(tree) if op=="x"}
            values = [forge.plan(tree,leaves,r)[0] for r in rules]
            expected = "MIN "+word+" "+" ".join(map(str,values))
            require(rows[cursor] == expected,f"Lean 最小值与生成器不一致 {word}")
            require(values[-1] <= values[-2] <= 13,"三模板或完整库超过理论界")
            totals.update(dict(zip(compose.LIBRARIES,values,strict=True)))
            cursor += 1
            if n == 8 and i in hard_ids:
                last.append((word,values[-1]))
        require(totals["all"] == model["levels"][n]["totals"]["minimum"],"全库最小值总计错误")
        print(f"[完成] {n} 个内部节点，{len(forge.shapes(n))} 种形状",dict(totals),flush=True)
    require(cursor == len(rows) == 52465, "生成器覆盖范围变化")
    require(last == [(r["word"],r["minimum"]) for r in model["hard"]],"边界最小值变化")
    print("[完成] 五个目录逐题核对",cursor*len(rules),"个最小值",flush=True)


def check_pair(lines, short, index, original):
    cursor = 0
    for long in forge.shapes(3):
        keys = (short,long)
        values = controls.costs(index,keys)
        total = 0
        for size in range(4,8):
            words = forge.shapes(size)
            row = [values[w] for w in words]
            expected = "PAIR "+short+" "+long+" "+" ".join(map(str,row))
            require(lines[cursor] == expected,f"对照组最小值不同 {short} {long} {size}")
            total += sum(row)
            cursor += 1
        # 两个领域逐个实例化了相同形状。按总数再核对已审计的实际 Lean 声明。
        require(original[keys] == 2*total,"实际调用总数与证书不同")
    require(cursor == len(lines),"对照枚举范围错误")


def check_pairs():
    index = controls.build_index(arena.SMALL+arena.LARGE)
    evidence = json.loads(census.SNAPSHOT.read_text(encoding="utf-8"))
    require(evidence["inputs"] == census.inputs(),"原始对照输入不一致")
    original = {tuple(r["patterns"]):r["total"]["calls"] for r in evidence["pairs"]}
    require(len(original)==len(evidence["pairs"])==132,"原始对照数量错误")
    for i,small in enumerate(arena.SMALL):
        command = f"import Boundary.PairCheck\n#eval Garden.Compare.showPairs {i}\n"
        lines = lab.execute(["lean","-j1","--stdin"],source=command).splitlines()
        check_pair(lines,small,index,original)
        print("[完成] 对照组最小值",(i+1)*len(arena.LARGE),"/",len(original),flush=True)
    count = sum(len(forge.shapes(n)) for n in range(4,8))
    print("[完成] 132 个库逐形状核对",len(original)*count,"个最小值，按库核对双领域实测总数")


def run():
    baseline = build()
    snapshot = json.loads((boundary.EVIDENCE/"results.json").read_text(encoding="utf-8"))
    require(snapshot["inputs"] == boundary.inputs() and
            snapshot["lean"] == lab.execute(["lean","--version"]).strip(), "边界输入或版本不同")
    model,_,_ = boundary.plans(baseline)
    require(model == snapshot["model"],"边界规划快照变化")
    lines = lab.execute(["lean","-j1","Boundary/Compare.lean"]).splitlines()
    check_programs(lines,model)
    check_pairs()


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    run()
