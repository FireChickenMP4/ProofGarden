"""验算边界复测，把相同限额下的成本与完整成功轨迹分开。"""
from collections import Counter
from functools import cache
import json

import arena
from arena import require
import arena_filter
import boundary
import forge
import lab

KINDS = ("fixed", "upward")
PATTERNS = {key:forge.parse(key) for key in boundary.RULES}


def match_visits(pattern,tree):
    # 先左后右，遇到首个冲突就停。任何一次触及洞或冲突都访问了一个节点。
    op,_,branches = pattern
    if op == "x" or op != tree[0]:
        return op == "x",1
    visits = 1
    for p,t in zip(branches,tree[2],strict=True):
        ok,n = match_visits(p,t)
        visits += n
        if not ok:
            return False,visits
    return True,visits


@cache
def footprint(word,upward):
    tree = forge.parse(word)
    steps = iter(boundary.expected(tree,upward))
    matcher = planning = 0

    def visit(t):
        nonlocal matcher, planning
        step = next(steps)
        tags = [op for op,_,_ in forge.subtree(t)]
        if upward:
            planning += len(tags)
        # 原检索按目标里出现的操作符召回，筛选器仅处理打包的候选。
        matcher += sum(match_visits(PATTERNS[key],t)[1]
                       for key in arena.GROUPS[boundary.GROUP] if key[0] in tags)
        if t[0] == "x":
            require(step == t[1],"叶子应用顺序变化")
            return
        key = {"repeat_ok":"rx","chain":"sxx"}.get(step,step.removeprefix("packed_"))
        holes = []
        require(forge.match(PATTERNS[key],t,[],holes),"调用与操作树不匹配")
        for sub in holes:
            visit(sub)
    visit(tree)
    require(next(steps,None) is None,"多余的定理调用")
    return matcher,planning


def check_model(model):
    hard = Counter()
    for row in model["hard"]:
        hard[(row["fixed"], row["upward"], row["minimum"])] += 1
    require(len(model["levels"]) == 9 and len(model["hard"]) == 8, "边界范围有变化")
    for n, level in enumerate(model["levels"]):
        total, over, count = Counter(), Counter(), 0
        for a,b,c,k in level["histogram"]:
            require(1 <= c <= min(a,b) and b <= n+1+(n+1)//2 and k > 0, "调用数或频数错误")
            count += k
            total.update({"fixed":a*k, "upward":b*k, "minimum":c*k,
                          "better":k*(b<a), "worse":k*(b>a), "same":k*(a==b)})
            if a*3 > boundary.CAP:
                over[(a,b,c)] += k
        require(n == level["size"] and count == level["count"] == len(forge.shapes(n)),
                "形状数量错误")
        require(dict(total) == level["totals"], "调用数统计错误")
        require(over == (hard if n == 8 else Counter()), "超限形状与统计不一致")


def script(case, upward):
    tree = forge.parse(case["word"])
    domain = case["id"].split("_")[0]
    _,left,right = arena.DOMAINS[domain]
    ids = [i for op,i,_ in forge.subtree(tree) if op == "x"]
    facts = {i:(left,right)[k%2]+"_ok" for k,i in enumerate(ids)}
    return ["apply Garden."+facts.get(step,str(step)) for step in boundary.expected(tree,upward)]


def verify(record, lean):
    require(record["lean"] == lean and record["inputs"] == boundary.inputs(), "边界复测输入不一致")
    check_model(record["model"])
    hard = record["cases"]
    require(hard == boundary.expand(record["model"]["hard"]), "边界实例不符")
    original = arena.cases()
    items = original + hard
    require(len({r["id"] for r in items}) == len({r["goal"] for r in items}) == 272,
            "目标或题号重叠")
    ref = json.loads((arena_filter.SNAPSHOT/"results.json").read_text(encoding="utf-8"))
    require(ref["inputs"] == arena_filter.inputs() and ref["lean"] == lean, "原筛选组已改变")
    for a,b in zip(record["runs"]["fixed"][:len(original)], ref["rows"][boundary.GROUP], strict=True):
        require(a == {"id":b["id"], "trace":b["trace"], "cost":b["long"]["cost"],
                      "matcher":b["long"]["visits"], "planning":0}, "原样本的固定轨迹发生变化")
    for kind in KINDS:
        rows = record["runs"][kind]
        upward = kind == "upward"
        replay = []
        for i,(item,row) in enumerate(zip(items,rows,strict=True)):
            steps = script(item,upward)
            require(row["id"] == item["id"] and row["cost"] == 3*len(steps),
                    "题号或预测成本不一致")
            require((row["matcher"],row["planning"]) == footprint(item["word"],upward),
                    "访问次数错误 "+item["id"])
            if i < len(original):
                require(row["cost"] <= boundary.CAP, "原样本超限")
            else:
                prediction = record["model"]["hard"][(i-len(original))//2]
                require(3*prediction[kind] == row["cost"], "模型与实测不一致")
                replay.append({"id":item["id"], "audit":True, "script":steps})
        src = arena.replay(boundary.GROUP,hard,replay)
        require(src == (boundary.EVIDENCE/(kind+".lean")).read_text(encoding="utf-8"),
                "新增题的普通证明与预测不一致")
        example = record["example"][kind]
        arena.validate(boundary.GROUP,hard[:1],40 if upward else 42,[example])
        require(boundary.metrics(example) == rows[len(original)], "新增样例的逐步轨迹不一致")
        boundary.check_actions(hard[0],example,upward,record["model"]["hard"][0][kind])


def cost(rows, cap):
    # 上限为 40 时，固定排序的最后两格没有发生，不能把 42 全算进去。
    return {"solved":sum(r["cost"] <= cap for r in rows),
            "spent":sum(min(cap,r["cost"]) for r in rows)}


def reader_data(lean):
    data = json.loads((boundary.EVIDENCE/"results.json").read_text(encoding="utf-8"))
    verify(data,lean)
    hard = len(data["cases"])
    groups = {}
    for name in KINDS:
        rows = data["runs"][name]
        groups[name] = {"original":cost(rows[:-hard],boundary.CAP),
                        "extra":[row["cost"] for row in rows[-hard:]],
                        "both":cost(rows,boundary.CAP),
                        "matcher":sum(r["matcher"] for r in rows),
                        "planning":sum(r["planning"] for r in rows)}
    return {"groups":groups, "example":data["example"], "item":data["cases"][0],
            "hard":data["model"]["hard"], "level":data["model"]["levels"][-1]}


if __name__ == "__main__":
    report = reader_data(lab.execute(["lean","--version"]).strip())
    print("策略 40格通过 累计花费 完整轨迹模式访问 完整轨迹规划访问")
    for name,row in report["groups"].items():
        print(name,row["both"]["solved"],row["both"]["spent"],row["matcher"],row["planning"])
