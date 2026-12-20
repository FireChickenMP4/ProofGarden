"""核对八节点预算边界，在相同模板库中重放固定排序和自底向上排序。"""
import argparse
from collections import Counter
import json
from pathlib import Path

import arena
from arena import require
import arena_filter
import controls
import forge
import lab

DIR = lab.ROOT / "Boundary"
EVIDENCE = DIR / "evidence"
GROUP = "largeFirst"
RULES = arena.GROUPS[GROUP] + ("rx", "sxx")
CAP = 40

# 保留原候选集合，首选项若能匹配就移到最前。额外计入当前操作子树的遍历次数。
PRIORITIZE = """  let choice := Garden.Policy.select target
  let hits := if let some preferred := choice.prefer then
    hits.filter (fun h => h.name == preferred) ++ hits.filter (fun h => h.name != preferred)
  else hits
"""


def inputs():
    local = [Path(__file__), lab.ROOT/"controls.py", DIR/"DESIGN.md",
             *(DIR/(file+".lean") for file in ("Bounds","Tally","Policy"))]
    return {**arena_filter.inputs(),
            **{str(p.relative_to(lab.ROOT)): lab.digest(p.read_text(encoding="utf-8")) for p in local}}


def engine():
    original = (lab.ROOT/"Reuse/Search.lean").read_text(encoding="utf-8")
    src = arena_filter.engine(original)
    anchor = "  let hits := kept\n"
    field = '    ("screen", toJson #[checks, visits]),'
    require(src.count(anchor) == 1 and src.count(field) == 1, "筛选器插入位置变化")
    source = src.replace(anchor, anchor+PRIORITIZE).replace(
        field, field+'\n    ("planning", toJson choice.visits),')
    return "import Boundary.Policy\n"+source


def build():
    arena.check_sources()
    source = lab.ROOT/".runs"/"boundary"
    arena_filter.build(source)
    lib = lab.ROOT/".lake/build/lib/Boundary"
    lib.mkdir(exist_ok=True,parents=True)
    generated = source/"Scheduled.lean"
    lab.atomic(generated,engine())
    for path in (DIR/"Bounds.lean", DIR/"Policy.lean", generated):
        output = lab.execute(["lean","-o",str(lib/(path.stem+".olean")),str(path)])
        require("warning:" not in output and "sorryAx" not in output, "编译或公理审计异常")
        if path.stem == "Bounds":
            for thm in ("fixed_order_limit","stable","bottom_up","separation"):
                require("Garden.Boundary."+thm in output,"缺少定理 "+thm)


def tally():
    """读取 Lean 独立生成的所有形状，逐题比较两种策略。"""
    text = lab.execute(["lean","-j1","Boundary/Tally.lean"])
    return text.splitlines()


def plans(lines):
    # 第一个匹配和全局最优由前缀串匹配计算。自底向上另行记账。
    greedy, optimum, upward = {}, {}, {}
    pending = {}
    levels, cases = [], []
    cursor = 0
    for n in range(9):
        counts = Counter()
        histogram = Counter()
        for index, word in enumerate(forge.shapes(n)):
            if word == "x":
                greedy[word] = optimum[word] = upward[word] = 1
                pending[word] = False
            else:
                matches = [h for key in RULES if (h := controls.holes(word,key)) is not None]
                greedy[word] = 1 + sum(greedy[part] for part in matches[0])
                optimum[word] = 1 + min(sum(optimum[part] for part in h) for h in matches)
                # 每个尚未合并的孩子交回一次预付的调用，由当前模板一起完成。
                kids = controls.holes(word,"rx" if word[0]=="r" else "sxx")
                held = sum(pending[k] for k in kids)
                pending[word] = held == 0
                upward[word] = 1 + sum(upward[k] for k in kids) - held
            g, b, opt = greedy[word], upward[word], optimum[word]
            require(lines[cursor] == f"{word} {g} {b}", f"Lean 形状或成本不匹配 {word}")
            require(opt <= min(g,b) and b <= word.count("x")+(n+1)//2, "成本超出理论界")
            cursor += 1
            counts.update({"fixed":g, "upward":b, "minimum":opt,
                           "better":int(b<g), "worse":int(b>g), "same":int(b==g)})
            histogram[(g,b,opt)] += 1
            if g*3 > CAP:
                cases.append({"index":index, "word":word, "fixed":g, "upward":b, "minimum":opt})
        levels.append({"size":n, "count":sum(histogram.values()), "totals":dict(counts),
                       "histogram":[[*abc,k] for abc,k in sorted(histogram.items())]})
    require(cursor == len(lines) and len(cases) == 8, "规划数量变化")
    return {"levels":levels,"hard":cases}, greedy, upward


def expand(rows):
    items = []
    for row in rows:
        code = row["word"]
        require(code.count("s") == 8 and code.count("r") == 0
                and forge.shapes(8)[row["index"]] == code, "预算边界形状错误")
        tree = forge.parse(code)
        for name, (pred, a, b) in arena.DOMAINS.items():
            ids = [i for op,i,_ in forge.subtree(tree) if op=="x"]
            leaves = {i:(a,b)[j%2] for j,i in enumerate(ids)}
            goal = "Preserves " + pred + " " + forge.operation(tree,leaves)
            items.append({"id":f'{name}_{row["index"]}', "goal":goal, "word":code})
    require(len(set(c["goal"] for c in items)) == len(items), "边界题重复")
    return items


def search(batch, budget, upward):
    module = "Boundary.Scheduled" if upward else "Arena.Filtered"
    source = arena.experiment(GROUP,batch,budget)
    require(source.startswith("import Reuse.Search\n"),"搜索头不一致")
    source = f"import {module}\n"+source.removeprefix("import Reuse.Search\n")
    rows = lab.lean(source)
    arena.validate(GROUP,batch,budget,rows)
    return rows


def expected(tree, upward):
    # 独立重建每次应用应当选中的模板，避免调用总数相同掩盖错误排序。
    preferred = {}

    def mark(t):
        op,i,kids = t
        if op == "x":
            return "x"
        child = [mark(k) for k in kids]
        key = op + "".join(child)
        preferred[i] = key
        return key if all(c=="x" for c in child) else "x"

    mark(tree)

    def steps(t):
        op,i,_ = t
        if op == "x":
            yield i
            return
        for key in ([preferred[i]] if upward else RULES):
            holes = []
            if forge.match(forge.parse(key),t,[],holes):
                yield {"rx":"repeat_ok","sxx":"chain"}.get(key,"packed_"+key)
                for sub in holes:
                    yield from steps(sub)
                return
        raise ValueError("无法生成期望应用序列")
    return list(steps(tree))


def check_actions(case, row, upward, cost):
    require(row["audit"] and len(row["events"]) == 3*cost,"实际终态与成本预测不一致")
    domain = case["id"].split("_")[0]
    _,a,b = arena.DOMAINS[domain]
    tree = forge.parse(case["word"])
    labels = [i for kind,i,_ in forge.subtree(tree) if kind=="x"]
    leaves = {i:(a,b)[j%2]+"_ok" for j,i in enumerate(labels)}
    commands = ["apply Garden."+leaves.get(step,str(step)) for step in expected(tree,upward)]
    require([s for s in row["script"] if s.startswith("apply ")] == commands, "应用序列变化")
    for i, name in enumerate(commands):
        fetch, fail, apply = row["events"][3*i:3*i+3]
        require("found" in fetch and name[6:] in fetch["found"] and
                fail["step"] == "assumption" and fail["error"] is not None and
                apply["step"] == name and apply["error"] is None, "检索、假设尝试或应用序列变化")
        require(("planning" in fetch) == upward, "排序计量字段变化")


def search_all(items, fixed, upward):
    raw = {"fixed":[], "upward":[]}
    for i in range(0,len(items),arena.CHUNK):
        batch = items[i:i+arena.CHUNK]
        short = search(batch,CAP,False)
        full = search(batch,42,False)
        new = search(batch,CAP,True)
        for case,a,b,c in zip(batch,short,full,new,strict=True):
            arena.compare(a,b,CAP)
            check_actions(case,b,False,fixed[case["word"]])
            check_actions(case,c,True,upward[case["word"]])
        raw["fixed"].extend(full)
        raw["upward"].extend(new)
        print("[完成] 边界复测",len(raw["fixed"]),"/",len(items),flush=True)
    return raw


def metrics(r):
    return {"id":r["id"],"trace":lab.digest(lab.dump(r)),"cost":len(r["events"]),
            "matcher":sum(e["screen"][1] for e in r["events"] if "found" in e),
            "planning":sum(e.get("planning",0) for e in r["events"])}


def run(export=None):
    before = inputs()
    version = lab.execute(["lean","--version"]).strip()
    build()
    lines = tally()
    model, fixed, upward = plans(lines)
    print("[完成] Python 和 Lean 的",len(lines),"个形状与两套成本完全一致",flush=True)
    hard = expand(model["hard"])
    items = arena.cases()+hard
    require(len({c["id"] for c in items})==272, "复测边界与原样本重叠")
    raw = search_all(items, fixed, upward)
    # 额外复现跨过预算线前的最后一步，核对前 41 格都用尽。
    partial = search(hard,41,False)
    for a,b in zip(partial,raw["fixed"][-len(hard):],strict=True):
        arena.compare(a,b,41)
        require(a["limit"] and not a["audit"], "边界提前成功")
    files = {}
    for strategy, rows in raw.items():
        src = arena.replay(GROUP, items, rows)
        lab.verify_proofs(src, rows)
        files[strategy+".lean"] = arena.replay(GROUP,hard,rows[-len(hard):])
        lab.verify_proofs(files[strategy+".lean"],rows[-len(hard):])
    record = {"inputs":before, "lean":version, "model":model, "cases":hard,
              "runs":{g:[metrics(r) for r in rows] for g,rows in raw.items()},
              "example":{g:rows[-len(hard)] for g,rows in raw.items()}}
    files["results.json"] = lab.dump(record)
    require(before == inputs() and version == lab.execute(["lean","--version"]).strip(), "输入已变化")
    if export:
        export.mkdir(parents=True,exist_ok=False)
        for k,v in files.items():
            lab.atomic(export/k,v)
    else:
        for k,v in files.items():
            require((EVIDENCE/k).read_text(encoding="utf-8") == v, k+" 与边界证据不符")
    print("[完成] 原样本 256 题和边界 16 题独立重放通过")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--export",type=Path,help="写入一个新的证据目录")
    run(**vars(cli.parse_args()))
