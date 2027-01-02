"""在同一检索和结构筛选后分别用三个模板与完整库按最少调用排序。"""
import argparse
import json
from pathlib import Path
import re

import arena
from arena import require
import boundary
import boundary_report
import compose
import forge
import lab
from scripts import layout

DATA = boundary.DIR/"planned"
MODES = ("trio","all")
CAP = 40


def inputs():
    own = ["planned.py","compose.py","boundary_report.py","Boundary/SEARCH.md",
           "Boundary/evidence/results.json", *(f"Boundary/{name}.lean"
           for name in ("Minimum","Small","Audit","Select"))]
    return {**boundary.inputs(),**layout.fingerprint(layout.legacy_path(f) for f in own)}


def items():
    data = json.loads((boundary.EVIDENCE/"results.json").read_text(encoding="utf-8"))
    boundary_report.verify(data,data["lean"])
    return arena.cases()+data["cases"]


def rules(mode):
    return compose.LIBRARIES[mode]


def literal(mode):
    return "["+", ".join(compose.tree_literal(forge.parse(k)) for k in rules(mode))+"]"


def names(mode):
    chosen = ["packed_"+p for p in rules(mode)]
    return ["Garden."+n for n in (*arena.STEPS,*chosen,*arena.BASIC)]


def engine(mode):
    code = boundary.engine()
    old = "  let choice := Garden.Policy.select target"
    field = '    ("planning", toJson choice.visits),'
    require(code.startswith("import Boundary.Policy\n") and code.count(old)==code.count(field)==1,
            "搜索器结构发生变化")
    # 在独立文件里固定规划所见的目录。输入是当前目标，选择后仅调整队首。
    return code.replace("import Boundary.Policy","import Boundary.Select").replace(
        "namespace Garden.Search","namespace Garden.Search\nopen Garden.Boundary.Tree").replace(
        old,"  let choice ← Garden.Select.pick "+literal(mode)+" target").replace(
        field,field+'\n    ("prices", toJson choice.prices),')


def build():
    boundary.build()
    folder = lab.ROOT/".lake/build/lib/Boundary"
    for part in ("Minimum","Small","Audit","Select"):
        out = lab.execute(["lean","-o",str(folder/(part+".olean")),f"Boundary/{part}.lean"])
        require(all(t not in out for t in ("warning:","sorryAx","ofReduceBool")),"规划器编译异常")
    for mode in MODES:
        path = lab.ROOT/".runs"/"planned"/("Pick"+mode+".lean")
        lab.atomic(path,engine(mode))
        lab.execute(["lean","-o",str(folder/(path.stem+".olean")),str(path)])


def experiment(mode,batch):
    # Boundary.Audit 导入了相同的 Arena.Model。只额外声明本组选定的模板。
    pre = "import Boundary.Pick"+mode+"\n"+arena.library(rules(mode))
    absent = ["packed_"+k for k in arena.SMALL+arena.LARGE if k not in rules(mode)]
    guard = "run_cmd do\n"+"".join(
        f'  if (← Lean.getEnv).contains `Garden.{name} then throwError "leak: {name}"\n'
        for name in (*absent,*lab.HISTORY,*lab.FACTS))
    cmd = "".join(f'#probe "{c["id"]}" {CAP} [{", ".join(names(mode))}] : {c["goal"]}\n' for c in batch)
    return pre+"\nset_option garden.induct 0\n"+guard+cmd


def predict(mode,item):
    tree = forge.parse(item["word"])
    leaves = [i for op,i,_ in forge.subtree(tree) if op=="x"]
    _,a,b = arena.DOMAINS[item["id"].split("_")[0]]
    facts = {i:(a,b)[j%2]+"_ok" for j,i in enumerate(leaves)}
    count,term = forge.plan(tree,facts,compose.rules(rules(mode)))
    calls = [n for n in re.findall("[A-Za-z_][A-Za-z_0-9]*",term) if not re.fullmatch("n[0-9]+",n)]
    require(count==len(calls),"生成器表达式与成本不符")
    variables = ["n"+str(i) for op,i,_ in forge.subtree(tree) if op=="r"]
    intro = ["intro "+" ".join(variables)] if variables else []
    script = intro + ["apply Garden."+n for n in calls]
    work = []
    remaining = iter(calls)

    def visit(t):
        name = next(remaining)
        tags = [op for op,_,_ in forge.subtree(t)]
        active = [k for k in rules(mode) if k[0] in tags]
        checks = [boundary_report.match_visits(boundary_report.PATTERNS[k],t) for k in active]
        work.append(([len(active),sum(n for _,n in checks)],len(tags),
                     (len(tags)-tags.count("x"))*(2+len(rules(mode)))))
        if t[0]=="x":
            require(name == facts[t[1]],"单步事实不匹配")
            return
        key = {"chain":"sxx","repeat_ok":"rx"}.get(name,name.removeprefix("packed_"))
        holes = []
        require(forge.match(boundary_report.PATTERNS[key],t,[],holes),"模板与目标不一致")
        for sub in holes:
            visit(sub)

    visit(tree)
    require(len(work)==count and 3*count<=CAP,"预计轨迹超过预算或调用数不符")
    metrics = {"id":item["id"],"calls":count,"cost":3*count,
               "checks":sum(c[0] for c,_,_ in work),"visits":sum(c[1] for c,_,_ in work),
               "positions":sum(n for _,n,_ in work),"prices":sum(n for _,_,n in work)}
    return metrics,script,work


def summary(mode,item,row):
    expected,script,work = predict(mode,item)
    require(row["id"] == item["id"] and row["audit"] and not row["limit"],"未完成 "+item["id"])
    require(row["script"] == script and len(row["events"]) == expected["cost"],"实际调用与规划不一致")
    allowed = set(names(mode))
    for i,(checks,positions,prices) in enumerate(work):
        fetch,fail,apply = row["events"][3*i:3*i+3]
        require(set(fetch["found"]) <= allowed and fetch["found"][0] == apply["step"][6:],
                "未选择队首或候选越界")
        require(fetch["screen"]==checks and fetch["planning"]==positions and fetch["prices"]==prices,
                "检索或规划计量不一致")
        require(fail["step"]=="assumption" and fail["error"] is not None and
                apply["step"]==script[-len(work)+i] and apply["error"] is None,"尝试顺序变化")
    return {**expected,"trace":lab.digest(lab.dump(row))}


def replay(mode,batch,rows,verify):
    standard = arena.prelude(boundary.GROUP)
    source = arena.replay(boundary.GROUP,batch,rows)
    require(source.startswith(standard),"重放头部变化")
    body = source.removeprefix(standard)
    header = arena.library(rules(mode))
    plain = standard.replace(arena.library(arena.GROUPS["smallFirst"]),header)+body
    require(plain.count("theorem packed_")==len(rules(mode)),"重放包含多余模板")
    if verify:
        lab.verify_proofs(plain,rows)
        checks = ["import Boundary.Audit",header,body,"open Garden.Boundary Garden.Boundary.Tree",
                  "def menu_local : List Tree := "+literal(mode)]
        for item,row in zip(batch,rows,strict=True):
            key = item["id"]
            checks.append(f'def shape_{key} : Tree := {compose.tree_literal(forge.parse(item["word"]))}')
            checks.append(f'#verify_plan proof_{key} with shape_{key} in menu_local calls {len(row["events"])//3}')
        out = lab.execute(["lean","-j1","--stdin"],source="\n".join(checks)+"\n")
        require(out.splitlines()==[f'CHECKED proof_{r["id"]} {len(r["events"])//3}' for r in rows],
                "证明项核对不完整")
    return plain


def trial(mode,batch):
    rows = lab.lean(experiment(mode,batch))
    try:
        arena.validate(boundary.GROUP,batch,CAP,rows)
        metrics = [summary(mode,c,r) for c,r in zip(batch,rows,strict=True)]
    except (ValueError,KeyError,IndexError,TypeError):
        # 将检索器返回的完整批次留在本地，便于区分规划、脚本和计量偏差。
        text = lab.dump({"mode":mode,"batch":batch,"rows":rows,"inputs":inputs()})
        path = lab.ROOT/".runs"/"planned"/("failed-"+lab.digest(text)+".json")
        lab.atomic(path,text)
        raise
    return rows,metrics

def totals(metrics):
    def add(rows):
        fields = ("calls","cost","checks","visits","positions","prices")
        return {**{k:sum(r[k] for r in rows) for k in fields},
                "count":len(rows),"max":max(r["calls"] for r in rows)}
    return {"original":add(metrics[:256]),"extra":add(metrics[256:]),"both":add(metrics)}


def verify(lean):
    data = json.loads((DATA/"results.json").read_text(encoding="utf-8"))
    require(data["inputs"] == inputs() and data["lean"]==lean,"最小值检索输入或版本变化")
    targets = items()
    require(len(targets)==272 and set(data["runs"])==set(MODES),"最小值检索样本不全")
    for mode in MODES:
        rows = data["runs"][mode]
        proofs = []
        for item,row in zip(targets,rows,strict=True):
            predicted,script,_ = predict(mode,item)
            require({k:v for k,v in row.items() if k!="trace"}==predicted and
                    re.fullmatch("[0-9a-f]{64}",row["trace"]), "规划结果或轨迹格式变化")
            proofs.append({"id":item["id"],"audit":True,"script":script})
        text = replay(mode,targets,proofs,False)
        require(text == (DATA/(mode+".lean")).read_text(encoding="utf-8"),"普通定理与规划不符")
        require(data["totals"][mode]==totals(rows),"规划实测汇总变化")
    require(all(a["calls"]>=b["calls"] for a,b in zip(data["runs"]["trio"],data["runs"]["all"],strict=True)),
            "全库最少值超过小库")
    return data["totals"]


def run(export=None):
    before = inputs()
    lean = lab.execute(["lean","--version"]).strip()
    build()
    targets = items()
    runs, files = {}, {}
    for mode in MODES:
        scripts, metrics = [], []
        for i in range(0,len(targets),arena.CHUNK):
            batch = targets[i:i+arena.CHUNK]
            raw, records = trial(mode,batch)
            scripts.extend(raw)
            metrics.extend(records)
        print("[完成]",mode,len(metrics),"份搜索",totals(metrics),flush=True)
        files[mode+".lean"] = replay(mode,targets,scripts,True)
        runs[mode] = metrics
        print("[完成]",mode,"普通重放、依赖与实际证明项核对",flush=True)
    files["results.json"] = lab.dump({"inputs":before,"lean":lean,"runs":runs,
                                      "totals":{g:totals(rows) for g,rows in runs.items()}})
    require(before==inputs() and lean==lab.execute(["lean","--version"]).strip(),"检索期间输入发生变化")
    if export:
        export.mkdir(parents=True,exist_ok=False)
        for name,value in files.items():
            lab.atomic(export/name,value)
    else:
        for name,value in files.items():
            require((DATA/name).read_text(encoding="utf-8")==value,name+" 与实测证据不一致")
        verify(lean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export",type=Path,help="写入一个新的证据目录")
    run(**vars(parser.parse_args()))
