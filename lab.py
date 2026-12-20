"""按组重放 Lean 搜索，只有检查与重放都通过才写断点。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LOCAL = ROOT.parents[1] / "work" / "lean-4.12.0-linux" / "bin"
FACTS = ("refill_ok", "double_ok", "push_ok", "mirror_ok", "swap_ok", "bump_ok")
EXTRAS = ("chain", "repeat_ok")
HISTORY = ("restockTwice", "restockLoop", "debit_refuted", "debit_guarded",
           "ceiling_passes", "ceiling_rejected")
GROUPS = {
    "A": (), "B": FACTS, "C": FACTS + EXTRAS,
    "noChain": FACTS + ("repeat_ok",), "noRepeat": FACTS + ("chain",),
    "A1": (), "B1": FACTS, "C1": FACTS + EXTRAS,
    "A2": (), "B2": FACTS, "C2": FACTS + EXTRAS,
}
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
VERSION = "4.12.0"


def dump(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n"


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def atomic(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as out:
        out.write(text)
        temporary = Path(out.name)
    temporary.replace(path)


def inputs():
    files = [ROOT / p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                "lab.py", "Reuse.lean", "cases.json")]
    files += sorted((ROOT / "Reuse").glob("*.lean"))
    return {str(p.relative_to(ROOT)): digest(p.read_text(encoding="utf-8")) for p in files}


def cases():
    data = json.loads((ROOT / "cases.json").read_text(encoding="utf-8"))
    seen = set()
    # 可编辑题库只接受这个教学子集的表达式，避免把完整的 Lean 命令拼进去。
    allowed = set("∀ Nat Preserves positive occupied balanced refill double debit push mirror swap bump times follow".split())
    for case in data:
        name, goal = case["id"], case["goal"]
        if name in seen or not re.fullmatch("[a-z][a-z0-9_]*", name):
            raise ValueError(f"重复或非法题号 {name}")
        if not re.fullmatch(r"[∀a-zA-Z0-9 ,:()]+", goal):
            raise ValueError(f"非法目标 {name}")
        words = re.findall(r"[A-Za-z]+", goal)
        if any(w not in allowed and len(w) > 1 for w in words) or words.count("Preserves") != 1:
            raise ValueError(f"不支持的目标 {name}")
        seen.add(name)
    if "debit" not in seen:
        raise ValueError("缺少反例对照")
    return data


def execute(args, *, source=None):
    env = dict(os.environ)
    if (LOCAL / "lean").is_file():
        env["PATH"] = str(LOCAL) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(ROOT / ".lake/build/lib")
    p = subprocess.run(args, cwd=ROOT, env=env, input=source, capture_output=True,
                       encoding="utf-8", timeout=150)
    if p.returncode:
        raise RuntimeError("\n".join(line for line in (p.stdout + p.stderr).splitlines()
                                     if not line.startswith("GARDEN "))[:4000])
    return p.stdout


def lean(source):
    lines = execute(["lean", "--stdin"], source=source).splitlines()
    if any("warning:" in s for s in lines):
        raise ValueError("\n".join(s for s in lines if not s.startswith("GARDEN "))[:1000])
    return [json.loads(s[7:]) for s in lines if s.startswith("GARDEN ")]


def audit_story(data):
    names = FACTS + EXTRAS + HISTORY
    debit = next(c["goal"] for c in data if c["id"] == "debit")
    records = lean("import Reuse\nopen Garden\n"
                   f"example : ¬ ({debit}) := Garden.debit_refuted\n"
                   + "".join(f"#audit Garden.{n}\n" for n in names))
    if [r["name"] for r in records] != ["Garden." + n for n in names]:
        raise ValueError("历史声明核验不完整")
    return {r["name"]: r["audit"] for r in records}


def imports(group):
    names = GROUPS[group]
    modules = ["Core"]
    if names:
        modules.append("Facts")
    if "chain" in names:
        modules.append("Chain")
    if "repeat_ok" in names:
        modules.append("Repeat")
    return "".join(f"import Reuse.{module}\n" for module in modules)


def experiment(group, data, budget):
    names = GROUPS[group]
    pool = ", ".join("Garden." + n for n in names)
    absent = [n for n in FACTS + EXTRAS + HISTORY if n not in names]
    # 在 Lean 环境中验证被消融的引理以及训练答案没有被间接导入。
    guard = "run_cmd do\n" + "".join(
        f'  if (← Lean.getEnv).contains `Garden.{n} then throwError "leak: {n}"\n'
        for n in absent)
    opt = f"set_option garden.induct {group[-1]}\n" if group[-1].isdigit() else ""
    body = "".join(f'#probe "{c["id"]}" {budget} [{pool}] : {c["goal"]}\n' for c in data)
    return imports(group) + "import Reuse.Search\nopen Garden\n" + opt + guard + body


def replay(group, data, rows):
    src = imports(group) + "open Garden\nset_option linter.unusedVariables false\n"
    for case, row in zip(data, rows, strict=True):
        if row["audit"] is None:
            continue
        src += f'\ntheorem proof_{case["id"]} : {case["goal"]} := by\n'
        src += "".join("  " + step + "\n" for step in row["script"])
    return src


def validate(group, data, budget, rows):
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        raise ValueError("断点行结构错误")
    if [r["id"] for r in rows] != [c["id"] for c in data]:
        raise ValueError("题号或数量不一致")
    available = {"Garden." + n for n in GROUPS[group]}
    known = {"Garden." + n for n in FACTS + EXTRAS + HISTORY}
    for r in rows:
        events, audit = r["events"], r["audit"]
        if not isinstance(events, list) or not all(isinstance(e, dict) for e in events):
            raise ValueError("断点事件结构错误")
        if len(events) > budget or (r["limit"] and len(events) != budget):
            raise ValueError("预算记录错误")
        if bool(audit) != bool(r["script"]) or (audit and (r["limit"] or r["id"] == "debit")):
            raise ValueError("证明状态冲突")
        hits = set()
        attempts = set()
        for event in events:
            hits.update(event.get("found", []))
            if event.get("step", "").startswith("apply "):
                attempts.add(event["step"][6:])
        if not attempts <= hits <= available:
            raise ValueError("候选超出目录")
        if audit:
            if not (set(audit["dependencies"]) & known) <= attempts:
                raise ValueError("记录外的证明依赖")
            if not set(audit["axioms"]) <= AXIOMS:
                raise ValueError("发现额外公理")


def verify_proofs(source, rows):
    # 首先纯 Lean 重放，再单独加载审计器，检查重放证明项与搜索结果一致。
    lean(source)
    expected = [{"name": "proof_" + r["id"], "audit": r["audit"]}
                for r in rows if r["audit"]]
    directives = "".join(f'#audit {r["name"]}\n' for r in expected)
    if lean("import Reuse.Search\n" + source + directives) != expected:
        raise ValueError("证明重放的依赖、公理或目标不一致")


def run_group(directory, group, data, budget, fresh=False):
    source = experiment(group, data, budget)
    checkpoint = directory / f"{group}.json"
    proof = directory / f"{group}.lean"
    if not fresh and checkpoint.exists() and proof.exists():
        try:
            record = json.loads(checkpoint.read_text(encoding="utf-8"))
            rows = record["rows"]
            validate(group, data, budget, rows)
            script = replay(group, data, rows)
            if (proof.read_text(encoding="utf-8") == script and
                    record["fingerprint"] == digest(source + script + dump(rows))):
                return rows, "断点"
        except (ValueError, KeyError, TypeError, AttributeError):
            pass
    rows = lean(source)
    validate(group, data, budget, rows)
    script = replay(group, data, rows)
    verify_proofs(script, rows)
    atomic(proof, script)
    atomic(checkpoint, dump({"rows": rows, "fingerprint": digest(source + script + dump(rows))}))
    return rows, "实跑"


def run(args):
    version = execute(["lean", "--version"]).strip()
    if f"version {VERSION}," not in version:
        raise ValueError(f"需要 Lean {VERSION}，检测到 {version}")
    begin = time.monotonic()
    fingerprint = inputs()
    execute(["lake", "build"])
    data = cases()
    if fingerprint != inputs():
        raise ValueError("构建期间输入文件变动，请重新执行")
    meta = {"lean": version, "inputs": fingerprint, "budget": args.budget, "groups": GROUPS}
    key = digest(dump(meta))[:16]
    directory = ROOT / ".runs" / key
    audits = audit_story(data)
    print(f"[完成] 构建与历史题审计 {time.monotonic()-begin:.2f}s，断点 .runs/{key}", flush=True)
    results = {}
    for group in GROUPS:
        start = time.monotonic()
        rows, status = run_group(directory, group, data, args.budget, args.fresh or args.verify)
        results[group] = rows
        main = [r for c, r in zip(data, rows) if c["shape"] != "诊断"]
        solved = sum(bool(r["audit"]) for r in main)
        print(f"[完成] {group:8s} {solved:2}/{len(main)}  {status}  {time.monotonic()-start:.2f}s", flush=True)
    if inputs() != meta["inputs"]:
        raise ValueError("运行中输入文件变动，请重新执行")
    payload = dump({"meta": meta, "audits": audits, "cases": data, "results": results})
    atomic(directory / "results.json", payload)
    artifacts = ["results.json"] + [f"{g}.lean" for g in GROUPS]
    if args.verify:
        for name in artifacts:
            if (directory / name).read_bytes() != (ROOT / "evidence" / name).read_bytes():
                raise ValueError(f"和快照不一致 {name}")
        print("[完成] 实跑结果与随附快照逐字节一致")
    if args.export:
        dest = Path(args.export).resolve()
        dest.mkdir(parents=True, exist_ok=False)
        for name in artifacts:
            shutil.copyfile(directory / name, dest / name)
        print(f"[完成] 导出到 {dest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="忽略已有断点")
    parser.add_argument("--budget", default=64, type=int, help="每组每题的预算，1 至 256")
    parser.add_argument("--export", type=Path, help="导出到尚不存在的目录")
    parser.add_argument("--verify", action="store_true", help="完整重跑并对比 evidence")
    opts = parser.parse_args()
    if not 1 <= opts.budget <= 256:
        parser.error("预算应为 1 至 256")
    run(opts)
