"""同等建库调用数下的完整对照，独立核对规划、脚本、证明项。"""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import statistics

import forge
import lab
import transfer

FOLDER = forge.DIR
SNAPSHOT = FOLDER / "controls"
START = 4
END = 7
MODES = ("base", "learned", "oracle")


def boundary(code, index=0):
    """前缀树还需要多少个孩子。s 消耗一格并产生两个，r 刚好替换一格。"""
    todo = 1
    while todo:
        todo += {"s": 1, "r": 0, "x": -1}[code[index]]
        index += 1
    return index


def holes(code, pattern):
    """沿一条前缀串直接匹配；返回各参数对应的完整子串。"""
    i, result = 0, []
    for letter in pattern:
        if letter == "x":
            end = boundary(code, i)
            result.append(code[i:end])
            i = end
        elif code[i] == letter:
            i += 1
        else:
            return None
    if i != len(code):
        raise ValueError("模板未覆盖整个根")
    return tuple(result)


def build_index(menu):
    index = {}
    for n in range(1, END + 1):
        for code in forge.shapes(n):
            root = "rx" if code[0] == "r" else "sxx"
            index[code] = (holes(code, root), {
                p:args for p in menu if (args := holes(code,p)) is not None})
    return index


def costs(index, keys):
    result = {"x": 1}
    for word, (basic, alt) in index.items():
        c = 1 + sum(result[x] for x in basic)
        for pattern in keys:
            if pattern in alt:
                c = min(c, 1 + sum(result[x] for x in alt[pattern]))
        result[word] = c
    return result


def scores(index, keys):
    values = costs(index, keys)
    groups = []
    for n in range(START, END + 1):
        seq = [len(s)-values[s] for s in forge.shapes(n)]
        groups.append(2*sum(seq))
    return {"patterns":list(keys), "saved":sum(groups), "bySize":groups}


def check_batches(info, values):
    # 对照每个实测批次，避免总数相同掩盖排布或计数差异。
    diffs = [len(s) - values[s] for n in range(START,END+1) for s in forge.shapes(n)
             for _ in transfer.DOMAINS]
    group_size = info["batch"]
    hist = Counter()
    for i, rec in enumerate(info["batches"]):
        sub = diffs[i*group_size:(i+1)*group_size]
        if Counter(map(str, sub)) != rec["savings"] or len(sub) != rec["n"]:
            raise ValueError(f"第 {i} 批节省数与独立计算不一致")
        hist.update(map(str, sub))
    if sum(hist.values())!=len(diffs):
        raise ValueError("缺少批次")
    return dict(hist)


def fingerprint():
    files = [Path(__file__),FOLDER/"CONTROL_DESIGN.md", FOLDER/"Count.lean",
             FOLDER/"evidence/batches.json", FOLDER/"evidence/Packed.lean"]
    return {**forge.inputs(), **{str(f.relative_to(lab.ROOT)):lab.digest(f.read_text(encoding="utf-8")) for f in files}}


def reference():
    original = json.loads((FOLDER/"evidence/batches.json").read_text(encoding="utf-8"))
    if forge.inputs() != original["inputs"]:
        raise ValueError("第三轮基础结果已过期")
    return original


def comparison(info):
    learned = list(info["construction"])
    menu = forge.shapes(2) + forge.shapes(3)
    index = build_index(menu)
    observed = costs(index, learned)
    hist = check_batches(info, observed)
    pairs = [scores(index, k) for k in product(forge.shapes(2),forge.shapes(3))]
    pairs.sort(key=lambda x:(-x["saved"],x["patterns"]))
    single = [scores(index, [k]) for k in learned]
    chosen = next(r for r in pairs if r["patterns"]==learned)
    amounts = [r["saved"] for r in pairs]
    if chosen["saved"] != sum(r["base"]-r["packed"] for r in info["batches"]):
        raise ValueError("历史提取库对照错误")
    return {"pairs":pairs, "learned":chosen, "singles":single, "histogram":hist,
            "better":sum(x>chosen["saved"] for x in amounts),
            "tied":amounts.count(chosen["saved"]),
            "worse":sum(x<chosen["saved"] for x in amounts),
            "mean":statistics.mean(amounts), "median":statistics.median(amounts)}


def rule_source(patterns):
    return forge.library({k:forge.parse(k) for k in patterns})


def make_rules(summary):
    codes = forge.shapes(2) + forge.shapes(3)
    candidates = rule_source(codes)
    audited = lab.lean("import Reuse.Search\n" + candidates +
                       "".join(f"#audit Garden.packed_{k}\n" for k in codes))
    if [a["name"] for a in audited] != ["Garden.packed_"+k for k in codes]:
        raise ValueError("候选引理清单不齐")
    if any(a["audit"]["axioms"] for a in audited):
        raise ValueError("候选引理包含额外公理")
    learned = summary["learned"]["patterns"]
    if rule_source(learned)!=(FOLDER/"evidence/Packed.lean").read_text(encoding="utf-8"):
        raise ValueError("提取库的源码不一致")
    return {"Candidates.lean":candidates, "Best.lean":rule_source(summary["pairs"][0]["patterns"])}


def compile_helper(source, name):
    output = transfer.LIB/"Forge"/(name+".olean")
    output.parent.mkdir(exist_ok=True,parents=True)
    lab.execute(["lean","-o",str(output),str(source)])


def counted(batch, rules, module):
    source, expected = forge.source_batch(batch,rules)
    if rules:
        source = source.replace("import Forge.Packed",f"import Forge.{module}")
    names = [t[0] for t in batch]
    commands = "".join(f"#count_proof {name}\n" for name in names)
    result = lab.lean("import Forge.Count\n"+source+commands)
    if [x["name"] for x in result]!=names:
        raise ValueError("未完成证明计量")
    totals = Counter()
    details = []
    for row, count, item in zip(result,expected,batch,strict=True):
        stats = row["footprint"]
        _, proof = forge.plan(item[2],item[3],rules)
        if count!=stats["calls"] or proof.count("packed_")!=stats["packed"]:
            raise ValueError("证明项中命名定理出现次数与预测不符 "+row["name"])
        if not set(row["audit"]["axioms"]) <= lab.AXIOMS:
            raise ValueError("额外公理")
        weights = {**stats, "bytes":len(proof.encode("utf-8"))}
        totals.update(weights)
        details.append(weights)
    return lab.digest(source), dict(totals), details


def replay_chunk(batch, variants, old):
    result = {}
    reference_scripts = {}
    for mode in MODES:
        rules = variants[mode]
        digest, totals, details = counted(batch,rules,"Best" if mode=="oracle" else "Packed")
        if mode in ("base","learned"):
            label = "base" if mode == "base" else "packed"
            if digest != old["proofs"][label] or totals["calls"]!=old[label]:
                raise ValueError("实跑脚本与原实验不一致")
        if mode=="base":
            reference_scripts = details
        improvements = {}
        for metric in ("calls","nodes","bytes"):
            delta = [v[metric]-u[metric] for u,v in zip(details,reference_scripts,strict=True)]
            improvements[metric] = [sum(d>0 for d in delta), delta.count(0), sum(d<0 for d in delta)]
        result[mode] = {"proofs":digest,"total":totals,"direction":improvements}
    return result


def run_verified(summary, info, source, fresh, before):
    def check_inputs():
        if fingerprint() != before:
            raise ValueError("全量核验期间输入变动")

    check_inputs()
    key = lab.digest(lab.dump(before)+info["lean"])[:16]
    root = lab.ROOT/".runs"/("controls-"+key)
    transfer.build()
    lab.atomic(root/"Best.lean",source["Best.lean"])
    compile_helper(FOLDER/"Count.lean","Count")
    compile_helper(FOLDER/"evidence/Packed.lean","Packed")
    compile_helper(root/"Best.lean","Best")
    check_inputs()
    variants = {"base":{}, "learned":{p:forge.parse(p) for p in summary["learned"]["patterns"]},
                "oracle":{p:forge.parse(p) for p in summary["pairs"][0]["patterns"]}}
    all_cases = list(forge.targets())
    # 比较前缀子串算法和树形覆盖算法的逐题最小代价，再由 Lean 独立数证明项。
    options = build_index(forge.shapes(2) + forge.shapes(3))
    predictions = {mode:costs(options,rules) for mode,rules in variants.items()}
    for _,_,tree,proofs in all_cases:
        word = "".join(node[0] for node in forge.subtree(tree))
        for mode, rules in variants.items():
            if forge.plan(tree,proofs,rules)[0] != predictions[mode][word]:
                raise ValueError("两套代价算法不一致 " + word)
    batches = []
    for i,old in enumerate(info["batches"]):
        check_inputs()
        batch = all_cases[i*info["batch"]:(i+1)*info["batch"]]
        if (batch[0][0],batch[-1][0]) != (old["first"],old["last"]):
            raise ValueError("批次顺序错误")
        path = root/f"part_{i:03}.json"
        record = None
        if not fresh and path.is_file():
            try:
                w = json.loads(path.read_text(encoding="utf-8"))
                if w["digest"] == lab.digest(f"{key}:{i}:"+lab.dump(w["record"])):
                    record = w["record"]
            except (ValueError,KeyError,TypeError):
                pass
        if record is None:
            record = replay_chunk(batch, variants, old)
            check_inputs()
            lab.atomic(path,lab.dump({"record":record,"digest":lab.digest(f"{key}:{i}:"+lab.dump(record))}))
        if (i+1)%25==0 or i==0 or i+1==len(info["batches"]):
            print(f"[完成] {i+1} / {len(info['batches'])} 批",flush=True)
        batches.append(record)
    total = {}
    for mode in MODES:
        measurements = sum((Counter(b[mode]["total"]) for b in batches),Counter())
        directions = {metric:[sum(b[mode]["direction"][metric][j] for b in batches) for j in range(3)]
                      for metric in ("calls","nodes","bytes")}
        total[mode] = {"total":dict(measurements),"direction":directions}
    for mode,ref in [("learned",summary["learned"]),("oracle",summary["pairs"][0])]:
        if total["base"]["total"]["calls"] - total[mode]["total"]["calls"] != ref["saved"]:
            raise ValueError("规划与实测调用次数不一致")
    return {"measurements":total,"batches":batches}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--replay",action="store_true",help="核验三组全部证明项，支持断点")
    cli.add_argument("--fresh",action="store_true",help="忽略已完成批次")
    cli.add_argument("--export",type=Path,help="导出到新目录，自动启用全量核验")
    args = cli.parse_args()
    before = fingerprint()
    info = reference()
    if lab.execute(["lean","--version"]).strip()!=info["lean"]:
        raise ValueError("Lean 版本不一致")
    lab.execute(["lake","build"])
    summary = comparison(info)
    files = make_rules(summary)
    print("[完成] 节省数  提取库 / 中位 / 最优 / 最低",summary["learned"]["saved"],
          summary["median"],summary["pairs"][0]["saved"],summary["pairs"][-1]["saved"],flush=True)
    print("[完成] 更好 / 相同 / 更差",summary["better"],summary["tied"],summary["worse"],flush=True)
    files["plan.json"] = lab.dump({"inputs":before,**summary})
    if args.export or args.replay:
        actual = run_verified(summary,info,files,args.fresh,before)
        files["measured.json"] = lab.dump(actual)
        print("[完成] 三组复核",actual["measurements"])
    if before!=fingerprint() or lab.execute(["lean","--version"]).strip()!=info["lean"]:
        raise ValueError("运行期间输入或版本发生变化")
    if args.export:
        args.export.mkdir(parents=True,exist_ok=False)
        for k,v in files.items():
            lab.atomic(args.export/k,v)
    else:
        for k,v in files.items():
            if v!=(SNAPSHOT/k).read_text(encoding="utf-8"):
                raise ValueError(f"{k} 与快照不一致")
        print("[完成] 候选引理和对照结果与快照一致")


if __name__ == "__main__":
    main()
