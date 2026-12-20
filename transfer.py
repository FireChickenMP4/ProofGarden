"""对同一批新目标依次开启两条改写规则，所有成功脚本回到原目标检查。"""
import argparse
from pathlib import Path

import lab

ROOT = lab.ROOT
STUDY = ROOT / "Transfer"
LIB = ROOT / ".lake" / "build" / "lib"
CATALOG = ("hit_ok", "miss_ok", "padZero_ok", "pop_ok", "chain", "repeat_ok")
DOMAINS = {"stats": ("validStats", "hit", "miss"), "parity": ("allEven", "padZero", "pop")}
MODES = {
    "direct": (), "comp": ("comp_eq_follow",), "fold": ("batch_eq_times",),
    "both": ("comp_eq_follow", "batch_eq_times"),
}
PREAMBLE = "import Transfer.Model\nimport Reuse.Chain\nimport Reuse.Repeat\nopen Garden\n"
BUDGET = 64


def inputs():
    sources = [Path(__file__), STUDY/"Model.lean", ROOT/"lab.py", ROOT/"lean-toolchain",
               ROOT/"lakefile.toml", ROOT/"lake-manifest.json"]
    sources += [ROOT/f"Reuse/{n}.lean" for n in ("Core","Chain","Repeat","Search")]
    return {str(p.relative_to(ROOT)): lab.digest(p.read_text(encoding="utf-8")) for p in sources}


def pipelines(first, second, rules):
    def seq(f, g):
        if "comp_eq_follow" in rules:
            return f"(follow {f} {g})"
        return f"({g} ∘ {f})"

    def repeat(n, f):
        op = "times" if "batch_eq_times" in rules else "batch"
        return f"({op} {n} {f})"

    return [
        ("pair", "", seq(first, second)),
        ("loop", "n", repeat("n", first)),
        ("inside", "n", repeat("n", seq(first, second))),
        ("two", "n m", seq(repeat("n", first), repeat("m", second))),
        ("nested", "n m", repeat("n", seq(repeat("m", first), second))),
        ("twoPairs", "n m", seq(repeat("m", seq(second, first)), repeat("n", seq(first, second)))),
    ]


def targets(mode):
    for domain, (pred, f, g) in DOMAINS.items():
        original = pipelines(f, g, ())
        changed = pipelines(f, g, MODES[mode])
        for (shape, args, raw), (kind, bind, new) in zip(original, changed, strict=True):
            if (kind, bind) != (shape, args):
                raise ValueError("操作骨架不一致")
            quantifier = f"∀ {args} : Nat, " if args else ""
            target = quantifier + "Preserves " + pred + " "
            bridge = ""
            if new != raw:
                bridge = "simp only [" + ", ".join("Garden." + r for r in MODES[mode]) + "]"
            yield {"id":domain + "_" + shape, "args":args, "raw":raw, "adapted":new,
                   "goal":target + raw, "query":target + new, "bridge":bridge}


def build():
    lab.execute(["lake", "build"])
    dest = LIB / "Transfer/Model.olean"
    dest.parent.mkdir(parents=True, exist_ok=True)
    lab.execute(["lean", "-o", str(dest), "Transfer/Model.lean"])


def adapters(cases):
    # 直接比较完整的状态变换函数。两种实现都满足一个很弱的性质并不能推出函数相等。
    src = PREAMBLE
    for case in cases:
        if not case["bridge"]:
            continue
        args = case["args"]
        binder = f" ({args} : Nat)" if args else ""
        src += (f'\ntheorem equal_{case["id"]}{binder} : {case["raw"]} = {case["adapted"]} := by\n'
                f'  {case["bridge"]}\n')
    return src


def search(cases, generic=True):
    rules = CATALOG if generic else CATALOG[:-2]
    pool = ", ".join("Garden." + name for name in rules)
    composed = PREAMBLE if generic else "import Transfer.Model\nopen Garden\n"
    src = "import Reuse.Search\n" + composed
    if not generic:
        src += ("run_cmd do\n"
                "  if (← Lean.getEnv).contains `Garden.chain then throwError \"leak: chain\"\n"
                "  if (← Lean.getEnv).contains `Garden.repeat_ok then throwError \"leak: repeat_ok\"\n")
    for case in cases:
        # 发生改写时为整段 simp only 脚本留出一格。
        budget = BUDGET - int(bool(case["bridge"]))
        src += f'#probe "{case["id"]}" {budget} [{pool}] : {case["query"]}\n'
    rows = lab.lean(src)
    if [r["id"] for r in rows] != [c["id"] for c in cases]:
        raise ValueError("迁移记录不完整")
    return rows


def replay(cases, rows, generic):
    src = PREAMBLE if generic else "import Transfer.Model\nopen Garden\n"
    src += "set_option linter.unusedVariables false\n"
    success = {}
    for c, r in zip(cases, rows, strict=True):
        if len(r["events"]) + int(bool(c["bridge"])) > BUDGET:
            raise ValueError("超过总预算")
        if not r["audit"]:
            continue
        lines = list(r["script"])
        if c["bridge"]:
            pos = 1 if c["args"] else 0
            if pos and lines[0] != "intro " + c["args"]:
                raise ValueError("参数未按预期引入")
            lines.insert(pos, c["bridge"])
        key = "transfer_" + c["id"]
        success[key] = r
        src += f'\ntheorem {key} : {c["goal"]} := by\n'
        src += "".join("  " + line + "\n" for line in lines)
    # 先重放普通文件，然后加入审计命令。只有原始业务目标检查通过才计为成功。
    lab.lean(src)
    audits = lab.lean("import Reuse.Search\n" + src + "".join(f"#audit {name}\n" for name in success))
    if [a["name"] for a in audits] != list(success):
        raise ValueError("目标复验缺失")
    for a in audits:
        if not generic and set(a["audit"]["dependencies"]) & {"Garden.chain", "Garden.repeat_ok"}:
            raise ValueError("额外引理进入移除组")
        success[a["name"]]["final"] = a["audit"]
    return src


def experiment():
    fingerprint = inputs()
    version = lab.execute(["lean", "--version"]).strip()
    build()
    if inputs() != fingerprint:
        raise ValueError("迁移实验构建期间输入变动")
    names = CATALOG + ("comp_eq_follow", "batch_eq_times", "move_step", "order_matters")
    info = lab.lean("import Reuse.Search\n" + PREAMBLE + "".join("#audit Garden."+n+"\n" for n in names))
    if len(info) != len(names):
        raise ValueError("引理审计缺失")
    trials, outputs = {}, {}
    for mode in [*MODES, "bothWithoutExtras"]:
        generic = mode != "bothWithoutExtras"
        cases = list(targets(mode if generic else "both"))
        equations = adapters(cases)
        lab.lean(equations)
        rows = search(cases, generic)
        source = replay(cases, rows, generic)
        results = []
        for c, r in zip(cases, rows, strict=True):
            results.append({**c, "record":r, "cost":len(r["events"])+int(bool(c["bridge"]))})
        print(f'[完成] {mode:18} {sum("final" in r for r in rows):2}/{len(rows)}', flush=True)
        trials[mode] = results
        outputs[mode+".lean"] = source
        if mode == "both":
            outputs["Equivalence.lean"] = equations
    if inputs() != fingerprint or lab.execute(["lean", "--version"]).strip() != version:
        raise ValueError("迁移实验运行期间输入变动")
    output = {"lean": version, "files":fingerprint,
              "budget":BUDGET, "rules":info, "trials":trials}
    outputs["transfer.json"] = lab.dump(output)
    return outputs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="导出到新目录")
    args = parser.parse_args()
    generated = experiment()
    if args.export:
        args.export.mkdir(exist_ok=False, parents=True)
        for name, content in generated.items():
            lab.atomic(args.export / name, content)
    else:
        for name, content in generated.items():
            if (STUDY/"evidence"/name).read_text(encoding="utf-8") != content:
                raise ValueError("迁移实验与已有证据不匹配 " + name)
        print("[完成] 跨表示实验与随附证据一致")
