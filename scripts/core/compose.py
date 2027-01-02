"""用 seq 和 loop 编写小程序，生成调用次数最少的独立 Lean 证明。"""
import argparse
import ast
from pathlib import Path

import arena
import arena_report
import arena_filter
import forge
import lab

ACTIONS = {op: (domain,pred) for domain,(pred,*ops) in arena.DOMAINS.items() for op in ops}
LIBRARIES = {"plain": (), "history":arena.HISTORY, "prior":arena.PRIOR,
             "trio": ("ssxxsxx","sxsxx","ssxxx"),
             "all": arena.GROUPS["largeFirst"]}


def parse(text):
    # 只读语法树，所有输出符号均取自已知操作名。每次循环引入独立自然数参数。
    if len(text) > 4096:
        raise ValueError("请将表达式控制在 4096 个字符内")
    expr = ast.parse(text.strip(), mode="eval").body
    leaves = []
    tags = []

    def visit(node, depth):
        if depth > 32 or len(tags) >= 128:
            raise ValueError("示例最多 128 个节点，嵌套深度上限为 32")
        if isinstance(node,ast.Name) and node.id in ACTIONS:
            leaves.append((len(tags), node.id))
            tags.append("x")
        elif isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
            if node.func.id == "loop" and len(node.args) == 1:
                tags.append("r")
            elif node.func.id == "seq" and len(node.args) == 2:
                tags.append("s")
            else:
                raise ValueError("可用 loop(操作) 或 seq(操作, 操作)")
            for arg in node.args:
                visit(arg,depth+1)
        else:
            raise ValueError("可用单步操作为 pour、exchange、frame、echoList")

    visit(expr,0)
    domains = {ACTIONS[name] for _,name in leaves}
    if len(domains) != 1:
        raise ValueError("水量和回文的操作不能混在同一程序中")
    _, pred = domains.pop()
    return pred, forge.parse("".join(tags)), dict(leaves)


def rules(keys):
    return {k:forge.parse(k) for k in keys}


def plan(tree, leaves, keys):
    facts = {i:name+"_ok" for i,name in leaves.items()}
    return forge.plan(tree, facts, rules(keys))


def standalone(text, library):
    pred, tree, leaves = parse(text)
    count, body = plan(tree, leaves, LIBRARIES[library])
    original, _ = plan(tree,leaves,())
    needed = [key for key in LIBRARIES[library] if "packed_"+key+" " in body]
    # 只带上实际调用的模板。一起嵌入基础定义，生成文件可脱离工作目录。
    def plain(src):
        return "\n".join(line for line in src.splitlines() if not line.startswith("import ")).strip()
    sources = [plain((lab.ROOT/"Reuse"/(m+".lean")).read_text(encoding="utf-8"))
               for m in ("Core","Chain","Repeat")]
    sources.append(plain((arena.DIR/"Model.lean").read_text(encoding="utf-8")))
    if needed:
        sources.append(plain(arena.library(needed)))
    goal = f"theorem custom_example{forge.binders(tree)} : Preserves {pred} {forge.operation(tree,leaves)}"
    sources.extend(["open Garden",goal+" :=\n  "+body,"#print axioms custom_example"])
    return original, count, goal, body, "\n\n".join(sources)+"\n"


def tree_literal(tree):
    op,_,children = tree
    if op == "x":
        return "x"
    return "("+op+" "+" ".join(tree_literal(t) for t in children)+")"


def certificate(text, library, count, source):
    # 保留整个候选目录。仅记录实际使用的模板会让最优性结论变弱。
    _, tree, _ = parse(text)
    menu = ", ".join(tree_literal(forge.parse(k)) for k in LIBRARIES[library])
    chunks = ["import Lean", source.rstrip()]
    for part in ("Bounds","Minimum","Audit"):
        body = (lab.ROOT/"Boundary"/(part+".lean")).read_text(encoding="utf-8")
        chunks.append("\n".join(line for line in body.splitlines()
                                if not line.startswith(("import ","#print axioms "))).strip())
    chunks.append(f"""open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def custom_program : Tree := {tree_literal(tree)}
def custom_library : List Tree := [{menu}]

set_option maxHeartbeats 2000000 in
theorem custom_minimum : Proof custom_library custom_program {count} ∧
    ∀ n, Proof custom_library custom_program n → {count} ≤ n := by
  have atGoal := least custom_library custom_program
  have eq : cost custom_library custom_program = {count} := by decide
  rw [eq] at atGoal
  exact atGoal

#verify_plan custom_example with custom_program in custom_library calls {count}
#print axioms custom_minimum""")
    return "\n\n".join(chunks)+"\n"


def check(text, library, certify=False):
    original, count, goal, body, src = standalone(text,library)
    if certify:
        src = certificate(text,library,count,src)
    out = lab.execute(["lean","--stdin"], source=src)
    arena.require("custom_example" in out and "sorryAx" not in out and "warning:" not in out,
                  "独立文件未通过 Lean")
    if certify:
        arena.require(f"CHECKED custom_example {count}" in out.splitlines()
                      and "custom_minimum" in out and "ofReduceBool" not in out,
                      "最少调用数或实际证明项未通过核验")
    return original, count, goal, body, src


def comparison(filtered, verify=False):
    # 样本上直接核对可执行的 apply 步骤，不从格数反推调用数。
    data = arena.cases()
    result = {}
    for g, rows in filtered["rows"].items():
        actual = optimal = changed = 0
        declarations = []
        for case, row in zip(data, rows, strict=True):
            name = case["id"]
            arena.require(row["id"] == name and row["long"]["solved"], "筛选后有未解决题目")
            domain = name.split("_")[0]
            _, first, second = arena.DOMAINS[domain]
            tree = forge.parse(case["word"])
            leaf_ids = [pos for kind,pos,_ in forge.subtree(tree) if kind == "x"]
            leaves = {i:(first,second)[k%2] for k,i in enumerate(leaf_ids)}
            predicted, body = plan(tree, leaves, arena.GROUPS[g])
            observed = sum(s.startswith("apply ") for s in row["proof"])
            arena.require(observed >= predicted and row["long"]["cost"] == 3*observed,
                          "样本的证明形式或搜索开销已变化")
            actual += observed
            optimal += predicted
            if observed > predicted:
                changed += 1
                variables = [f"n{i}" for op,i,_ in forge.subtree(tree) if op=="r"]
                intro = "  intro "+" ".join(variables)+"\n" if variables else ""
                declarations.append(f'theorem compact_{name} : {case["goal"]} := by\n{intro}  exact {body}\n')
        if verify and declarations:
            source = arena.prelude(g) + "\n" + "\n".join(declarations)
            out = lab.execute(["lean","-j1","--stdin"],source=source)
            arena.require("warning:" not in out,"缩短的证明存在警告")
        result[g] = {"calls":actual,"planned":optimal,"better":changed}
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("program",nargs="?",default="loop(seq(loop(pour),loop(exchange)))")
    cli.add_argument("--library", choices=LIBRARIES, default="history")
    cli.add_argument("--output", type=Path, help="写入一个新的独立 .lean 文件")
    cli.add_argument("--certificate", action="store_true", help="另证明模板语法下最少调用数并核对实际证明项")
    cli.add_argument("--compare",action="store_true",help="另对第四轮筛选后可以缩短的证明做 Lean 验证")
    args = cli.parse_args()
    try:
        base, best, goal, proof, text = check(args.program,args.library,args.certificate)
        print(f"[完成] Lean 检查通过。原库 {base} 次调用，所选库 {best} 次调用。")
        if args.certificate:
            print("[完成] 已证明所选模板语法下的最少调用数，并核对实际 Lean 证明项。")
        print(goal+" :=\n  "+proof)
        if args.output:
            if args.output.suffix != ".lean":
                raise ValueError("输出文件请使用 .lean 扩展名")
            with args.output.open("x",encoding="utf-8") as target:
                target.write(text)
            print("[完成]", args.output)
        if args.compare:
            results = comparison(arena_filter.snapshot(arena_report.snapshot()), verify=True)
            print("组别  当前调用  最少调用  可缩短题数")
            for group in arena.GROUPS:
                r = results[group]
                print(group,r["calls"],r["planned"],r["better"])
    except (ValueError,RuntimeError,OSError,SyntaxError) as exc:
        cli.error(str(exc))
