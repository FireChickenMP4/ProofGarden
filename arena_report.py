"""从第四轮的真实运行记录重算等覆盖成本，并为离线阅读器核对证据。"""
import json

import arena
import lab
from arena import LIMITS, require


def cost_at(rows, budget):
    """确定性前缀推算，失败到上限的目标同样计费。"""
    return sum(min(budget, row["long"]["cost"]) for row in rows)


def coverage(rows):
    """各组用满足共同最低通过数的最小上限，另核对各组都能解出的同一批题。"""
    curves = {g: arena.curve(rs) for g, rs in rows.items()}
    target = min(points[-1] for points in curves.values())
    common = set.intersection(*({r["id"] for r in rs if r["long"]["solved"]} for rs in rows.values()))
    result = {}
    for group, points in curves.items():
        batch = rows[group]
        first = next(i for i, n in enumerate(points) if n >= target)
        subset = [r for r in batch if r["id"] in common]
        result[group] = {
            "budget": first, "solved": points[first], "cost": cost_at(batch, first),
            "commonCost": cost_at(subset, LIMITS[1]),
            "commonBudget": max((r["long"]["cost"] for r in subset), default=0),
        }
    return {"target": target, "common": sorted(common), "groups": result}


def validate_metrics(rows):
    for r in rows:
        short, long = r["short"], r["long"]
        for budget, current in zip(LIMITS, (short, long), strict=True):
            solved, cost = current["solved"], current["cost"]
            require(0 < cost <= budget and cost == min(long["cost"], budget), "格数与预算不一致")
            require(current["attempts"] + current["retrievals"] == cost, "检索数和尝试数之和不一致")
            require(0 <= current["failed"] <= current["attempts"], "失败计数错误")
            require(solved == int(bool(r["proof"]) and long["cost"] <= budget), "证明状态不一致")
            require(0 <= current["used"] <= min(solved, current["tried"]) <= 1
                    and 0 <= current["tried"] <= current["found"] <= 1, "引理记录不一致")
        if long["cost"] <= LIMITS[0]:
            require(short == long, "提前终止的记录未对齐")
        if r["limit"]:
            require(long["cost"] == LIMITS[1] and not long["solved"], "超过预算的证明状态有误")


def snapshot():
    base = arena.SNAPSHOT
    result = json.loads((base/"results.json").read_text(encoding="utf-8"))
    require(result["inputs"] == arena.inputs(), "第四轮输入发生变化")
    cases = arena.cases()
    require(result["cases"] == cases and set(result["rows"]) == set(arena.GROUPS), "题目或组别变化")
    all_rows = result["rows"]
    require(result["stats"] == arena.summarize(cases, all_rows), "第四轮统计量需要重算")
    examples = json.loads((base/"examples.json").read_text(encoding="utf-8"))
    require(set(examples) == set(arena.GROUPS), "示例组缺失")
    by_id = {c["id"]: c for c in cases}
    for g, records in all_rows.items():
        validate_metrics(records)
        script = arena.replay(g, cases, [{"id": r["id"], "audit": r["long"]["solved"],
                                          "script": r["proof"]} for r in records])
        require(script == (base/(g+".lean")).read_text(encoding="utf-8"), "重放文件与记录不符")
        lookup = {r["id"]: r for r in records}
        sample = examples[g]
        require([r["id"] for r in sample] == [r["id"] for r in examples["base"]], "示例未配对")
        arena.validate(g, [by_id[r["id"]] for r in sample], LIMITS[1], sample)
        for row in sample:
            require(arena.compact(row) == lookup[row["id"]], "示例轨迹与记录不符")
    result["examples"] = examples
    result["coverage"] = coverage(all_rows)
    return result


def reader_data(lean):
    result = snapshot()
    require(result["lean"] == lean, "第四轮的编译器版本不匹配")
    # 只嵌入每道题的终止格数和终态。完整轨迹另留配对样例，避免重复存放相同证明。
    concise = {g: [[r["long"]["cost"], r["long"]["solved"]] for r in rs]
               for g, rs in result["rows"].items()}
    ids = {r["id"] for r in result["examples"]["base"]}
    return {"stats":result["stats"], "examples":result["examples"], "coverage":result["coverage"],
            "compact":concise, "cases":[c for c in result["cases"] if c["id"] in ids],
            "ids":[c["id"] for c in result["cases"]]}


if __name__ == "__main__":
    data = snapshot()
    compare = data["coverage"]
    print("共同目标数", len(compare["common"]), "最低覆盖要求", compare["target"])
    print("组别  40格通过  96格通过  增  退  达标上限  实际通过  全部格数  共同题格数")
    for name in arena.GROUPS:
        group = data["stats"][name]
        item = compare["groups"][name]
        print(name, group["short"]["solved"], group["long"]["solved"],
              len(group["changes"]["gain"]), len(group["changes"]["loss"]),
              item["budget"], item["solved"], item["cost"], item["commonCost"])
