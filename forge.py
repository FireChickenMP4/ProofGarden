"""从通过检查的证明中提取复用模式，逐批验证更大的操作树。"""
import argparse
from collections import Counter, defaultdict
from functools import cache
import json
from pathlib import Path
import time

import lab
import transfer

ROOT = lab.ROOT
DIR = ROOT / "Forge"
BATCH = 96
PRELUDE = "import Reuse.Chain\nimport Reuse.Repeat\nopen Garden\n"


def parse(code):
    it = iter(enumerate(code))

    def load():
        i, tag = next(it)
        return tag, i, tuple(load() for _ in range({"x":0, "s":2, "r":1}[tag]))
    tree = load()
    if next(it, None) is not None:
        raise ValueError(code)
    return tree


def subtree(t):
    yield t
    for child in t[2]:
        yield from subtree(child)


def learn():
    snapshot = json.loads((ROOT/"evidence/results.json").read_text(encoding="utf-8"))
    old = (ROOT/"evidence/C.lean").read_text(encoding="utf-8")
    if old != lab.replay("C", snapshot["cases"], snapshot["results"]["C"]):
        raise ValueError("历史证明与快照不匹配")
    cases = {"proof_"+c["id"]:c["domain"] for c in snapshot["cases"] if c["shape"] != "诊断"}
    source = (DIR/"Extract.lean").read_text(encoding="utf-8")
    source += "\n" + "\n".join(s for s in old.splitlines() if not s.startswith("import "))
    source += "\n" + "".join("#structure_of "+k+"\n" for k in cases)
    lines = lab.execute(["lean","--stdin"], source=source).splitlines()
    trees = {k:v for _,k,v in (s.split() for s in lines if s.startswith("TREE "))}
    if set(trees) != set(cases):
        raise ValueError("历史证明提取不完整")
    domains = defaultdict(set)
    for name, code in trees.items():
        if len(code) - code.count("x") > 3:
            raise ValueError("历史题和新题大小未隔离")
        for part in subtree(parse(code)):
            key = "".join(n[0] for n in subtree(part))
            if len(key) - key.count("x") >= 2:
                domains[key].add(cases[name])
    return trees, sorted(k for k,v in domains.items() if len(v) >= 2)


@cache
def shapes(size):
    if size == 0:
        return ("x",)
    words = ["r"+s for s in shapes(size-1)]
    for left in range(size):
        words.extend("s"+a+b for a in shapes(left) for b in shapes(size-1-left))
    return tuple(words)


def operation(tree, leaves):
    kind, i, children = tree
    if kind == "x":
        return leaves[i]
    args = " ".join(operation(c, leaves) for c in children)
    return f"(times n{i} {args})" if kind == "r" else f"(follow {args})"


def match(pattern, t, args, holes):
    if pattern[0] == "x":
        holes.append(t)
        return True
    if pattern[0] != t[0]:
        return False
    if t[0] == "r":
        args.append("n"+str(t[1]))
    return all(match(p,c,args,holes) for p,c in zip(pattern[2],t[2],strict=True))


def plan(tree, proofs, rules):
    # 每个参数对应严格更小的子树，先算出所有子树的最优解。
    best = {}
    for t in reversed(list(subtree(tree))):
        kind, i, children = t
        if kind == "x":
            best[i] = (1, proofs[i])
            continue
        prefix = "chain" if kind == "s" else f"repeat_ok n{i}"
        parts = [best[c[1]] for c in children]
        choice = (1+sum(n for n,_ in parts), "("+prefix+" "+" ".join(s for _,s in parts)+")")
        for key,rule in rules.items():
            args, holes = [], []
            if not match(rule,t,args,holes):
                continue
            parts = [best[h[1]] for h in holes]
            count = 1+sum(n for n,_ in parts)
            if count < choice[0]:
                expr = " ".join(["packed_"+key, *args, *(s for _,s in parts)])
                choice = (count,"("+expr+")")
        best[i] = choice
    return best[tree[1]]


def binders(tree):
    return "".join(f" (n{i} : Nat)" for tag,i,_ in subtree(tree) if tag == "r")


def library(rules):
    source = PRELUDE + "\nnamespace Garden\n"
    for key,tree in rules.items():
        leaves = {i:f"f{i}" for tag,i,_ in subtree(tree) if tag=="x"}
        proofs = {i:f"h{i}" for i in leaves}
        source += f"\ntheorem packed_{key} {{S : Type}} {{P : S → Prop}}" + binders(tree)
        source += "\n    {"+" ".join(leaves.values())+" : S → S}"
        source += "".join(f" (h{i} : Preserves P f{i})" for i in leaves)
        source += f" :\n    Preserves P {operation(tree,leaves)} :=\n  {plan(tree,proofs,{})[1]}\n"
    return source+"\nend Garden\n"


def targets():
    for size in range(4,8):
        for j,code in enumerate(shapes(size)):
            t = parse(code)
            for domain,(pred,f,g) in transfer.DOMAINS.items():
                leaves = [i for tag,i,_ in subtree(t) if tag=="x"]
                ops = {i:(f,g)[k%2] for k,i in enumerate(leaves)}
                proofs = {i:s+"_ok" for i,s in ops.items()}
                name = f"fresh_{domain}_{size}_{j}"
                statement = f"theorem {name}{binders(t)} : Preserves {pred} {operation(t,ops)}"
                yield name, statement, t, proofs


def source_batch(batch, rules):
    source = "import Transfer.Model\n" + ("import Forge.Packed\n" if rules else "") + PRELUDE
    counts = []
    for name, statement, tree, leaves in batch:
        count, proof = plan(tree, leaves, rules)
        counts.append(count)
        source += "\n"+statement+" :=\n  "+proof+"\n"
    return source, counts


def verify(source, names, expected):
    commands = "".join("#audit "+name+"\n" for name in names)
    start = time.monotonic_ns()
    text = lab.execute(["lean","-j1","--stdin"], source="import Reuse.Search\n"+source+commands)
    elapsed = time.monotonic_ns() - start
    info = [json.loads(s[7:]) for s in text.splitlines() if s.startswith("GARDEN ")]
    if [a["name"] for a in info] != names or "warning:" in text:
        raise ValueError("证明审计不完整或出现警告")
    deps = [{d for d in a["audit"]["dependencies"] if d.startswith("Garden.packed_")} for a in info]
    if deps != expected:
        raise ValueError("计划的调用与 Lean 证明项依赖不符")
    return elapsed


def run_batch(batch, rules, reverse):
    names = [row[0] for row in batch]
    times, costs, references = {}, {}, Counter()
    fingerprints = {}
    for k in (["packed","base"] if reverse else ["base","packed"]):
        selected = rules if k=="packed" else {}
        source, costs[k] = source_batch(batch, selected)
        fingerprints[k] = lab.digest(source)
        expected = []
        for body in source.split("\ntheorem ")[1:]:
            deps = {"Garden.packed_"+p for p in rules if "packed_"+p+" " in body}
            references.update(deps)
            expected.append(deps)
        times[k] = verify(source, names, expected)
    saved = [a-b for a,b in zip(costs["base"],costs["packed"],strict=True)]
    if min(saved) < 0:
        raise ValueError("代价上升")
    return {"first":names[0],"last":names[-1],"n":len(batch),"timeNS":times,
            "base":sum(costs["base"]), "packed":sum(costs["packed"]),
            "savings":dict(Counter(saved)), "references":dict(references), "proofs":fingerprints}


def write_checkpoint(path, record):
    lab.atomic(path,lab.dump({"digest":lab.digest(lab.dump(record)), "record":record}))


def read_checkpoint(path, batch, rules):
    try:
        wrapper = json.loads(path.read_text(encoding="utf-8"))
        record = wrapper["record"]
        if wrapper["digest"] != lab.digest(lab.dump(record)):
            return None
        if (record["first"],record["last"],record["n"]) != (batch[0][0],batch[-1][0],len(batch)):
            return None
        for mode,lib in (("base",{}),("packed",rules)):
            src, counts = source_batch(batch, lib)
            if record["proofs"][mode] != lab.digest(src) or record[mode] != sum(counts):
                return None
        return record
    except (ValueError,TypeError,KeyError,FileNotFoundError):
        return None


def inputs():
    files = [Path(__file__),DIR/"Extract.lean",DIR/"PROTOCOL.md",ROOT/"evidence/C.lean",
             ROOT/"evidence/results.json",ROOT/"transfer.py"]
    return {**transfer.inputs(), **{str(p.relative_to(ROOT)):lab.digest(p.read_text(encoding="utf-8")) for p in files}}


def run(args):
    before = inputs()
    version = lab.execute(["lean","--version"]).strip()
    lab.execute(["lake","build"])
    trees, keys = learn()
    rules = {k:parse(k) for k in keys}
    src = library(rules)
    rule_audit = lab.lean("import Reuse.Search\n"+src+"".join(f"#audit Garden.packed_{k}\n" for k in keys))
    if len(rule_audit) != len(keys) or any(r["audit"]["axioms"] for r in rule_audit):
        raise ValueError("生成引理含有额外公理或审计不完整")
    print("[完成] 从证明项提取",keys, flush=True)
    # 先完成库的提取与检查，再引入迁移题中的业务模型。
    transfer.build()
    meta = {"history":trees,"library":rule_audit,"lean":version,"inputs":before,"batch":BATCH}
    meta["construction"] = {k:len(k)-k.count("x") for k in keys}
    work = ROOT/".runs"/("forge-"+lab.digest(lab.dump(meta))[:16])
    artifact = work/"Packed.lean"
    lab.atomic(artifact, src)
    output = transfer.LIB/"Forge/Packed.olean"
    output.parent.mkdir(parents=True, exist_ok=True)
    lab.execute(["lean", "-o", str(output), str(artifact)])
    if before != inputs():
        raise ValueError("构建期间输入变动")
    items = list(targets())
    if len(items) != 21696:
        raise ValueError("枚举数量不正确")
    records = []
    for i in range(0, len(items), BATCH):
        j = i//BATCH
        path = work/f"part_{j:03}.json"
        record = None if args.fresh else read_checkpoint(path,items[i:i+BATCH],rules)
        if record is None:
            record = run_batch(items[i:i+BATCH],rules,j%2)
            write_checkpoint(path,record)
        records.append(record)
        if j%20 == 0:
            print(f"[完成] {i+record['n']} / {len(items)} 对",flush=True)
        if args.pilot and j==1:
            print(records[-1])
            return
    if inputs()!=before or lab.execute(["lean","--version"]).strip()!=version:
        raise ValueError("实验期间输入变动")
    meta["batches"] = records
    demo = [next(t for t in items if t[0].startswith(f"fresh_stats_{s}_") and
                 plan(t[2],t[3],rules)[0] < plan(t[2],t[3],{})[0]) for s in range(4,8)]
    files = {"Packed.lean": src, "batches.json":lab.dump(meta),
             "Plain.lean":source_batch(demo,{})[0], "Using.lean":source_batch(demo,rules)[0]}
    if args.export:
        args.export.mkdir(exist_ok=False,parents=True)
        for k,v in files.items():
            lab.atomic(args.export/k,v)
    else:
        for k,v in files.items():
            actual = (DIR/"evidence"/k).read_text(encoding="utf-8")
            if k=="batches.json":
                def stable(content):
                    d = json.loads(content)
                    for b in d["batches"]:
                        del b["timeNS"]
                    return d
                if stable(v)!=stable(actual):
                    raise ValueError("批次记录不一致")
            elif actual!=v:
                raise ValueError(f"{k} 内容不一致")
    print("[完成] 目标数、基线调用、压缩调用", *(sum(r[k] for r in records) for k in ("n","base","packed")))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--fresh",action="store_true")
    cli.add_argument("--pilot",action="store_true")
    cli.add_argument("--export",type=Path)
    run(cli.parse_args())
