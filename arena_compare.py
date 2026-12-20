"""核验同一道题筛选前后的结果，计算额外检索开销的临界值。"""
import argparse

import arena
import arena_filter
import arena_report
import lab


def changes(before, after):
    result = {}
    for budget in ("short","long"):
        gain, loss = [], []
        for a, b in zip(before,after,strict=True):
            arena.require(a["id"] == b["id"], "筛选前后顺序不匹配")
            diff = b[budget]["solved"] - a[budget]["solved"]
            if diff > 0:
                gain.append(a["id"])
            if diff < 0:
                loss.append(a["id"])
        result[budget] = {"gain":gain, "loss":loss}
    return result


def check_late(before, after):
    # 在全量验收时重新读取两次搜索的全部步骤，避免只比较最终脚本。
    arena_filter.build(lab.ROOT/".runs"/"compare-late")
    data = before["cases"]
    for start in range(0,len(data),arena.CHUNK):
        batch = data[start:start+arena.CHUNK]
        old = arena.paired("late",batch)
        new = arena_filter.paired("late",batch)
        for i, (a,b) in enumerate(zip(old,new,strict=True),start):
            arena.require(arena.compact(a) == before["rows"]["late"][i], "原始后置组不可复现")
            arena.require(arena_filter.compact(b) == after["rows"]["late"][i], "筛选后置组不可复现")
            arena.require(arena_filter.normalize(a) == arena_filter.normalize(b),
                          "候选名单以外的后置组轨迹不同")
    print("[完成] 后置组 256 题逐步一致，检索名单及附加计量除外")


def comparison(before, after):
    output = {}
    baseline = before["stats"]["base"]["long"]
    for group in arena.GROUPS:
        entry = changes(before["rows"][group], after["rows"][group])
        end = after["stats"][group]["long"]
        saving = baseline["cost"] - end["cost"]
        complete = end["solved"] == baseline["solved"] == len(before["cases"])
        # 分子和分母保留整数，避免让浮点舍入影响证据复核。
        entry["threshold"] = [saving,end["visits"]] if complete and saving > 0 and end["visits"] else None
        output[group] = entry
    return output


def reader_data(lean):
    raw = arena_report.snapshot()
    new = arena_filter.snapshot(raw)
    arena.require(lean == raw["lean"] == new["lean"], "搜索实验编译器不一致")
    ids = {r["id"] for r in raw["examples"]["base"]}

    def view(data):
        compact = {g: [[r["long"]["cost"], r["long"]["solved"]] for r in rs]
                   for g, rs in data["rows"].items()}
        return {"compact":compact, "stats":data["stats"], "examples":data["examples"],
                "coverage": arena_report.coverage(data["rows"])}

    return {"raw":view(raw), "filtered":view(new), "effects":comparison(raw,new),
            "cases":[c for c in raw["cases"] if c["id"] in ids], "count":len(raw["cases"])}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--late", action="store_true", help="另在 Lean 中逐步复核后置组")
    args = cli.parse_args()
    old = arena_report.snapshot()
    screened = arena_filter.snapshot(old)
    if args.late:
        check_late(old,screened)
    print("组别 40格新增/退步 96格新增/退步 40格通过 96格通过 96格总消耗 模板检查 节点访问 临界值")
    for g, entry in comparison(old,screened).items():
        short, long = (screened["stats"][g][k] for k in ("short","long"))
        counts = [str(len(entry[k]["gain"]))+"/"+str(len(entry[k]["loss"])) for k in ("short","long")]
        pair = entry["threshold"]
        print(g,*counts,short["solved"],long["solved"],long["cost"],long["checks"],long["visits"],
              round(pair[0]/pair[1], 5) if pair else "无")
