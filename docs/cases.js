"use strict";

const lessons = [
  ["可选值往返", "可选值转成 Part 再转回来，还是原值吗？",
    "没有值和有一个值，两种情况都能直接按定义化简。"],
  ["首项插入", "从空列表开始，插入首项的代价能单独算吗？",
    "拆的是剩下的列表。无论它是否为空，两边都能按定义化成相同的式子。"],
  ["后缀代价", "源列表为空时，后缀代价表只有一个元素吗？",
    "拆开目标列表后，两支都得到只含整个转换代价的列表。"],
  ["空列表与相邻元素", "处理列表后，相邻元素都满足指定关系吗？",
    "空列表里没有相邻元素要检查。非空列表还需要另一段证明。"],
  ["去掉首项后的下标", "去掉首项后，第 n 项对应原列表的第 n + 1 项吗？",
    "拆下标和拆列表会得到不同的小题。选最后一个变量试试。"]
];
const names = {
  "List.nil":"空列表", "List.cons":"有首项", "Option.none":"没有值",
  "Option.some":"有一个值", "Nat.zero":"下标为零", "Nat.succ":"下标为正"
};

function readCase(record, index, arm, order) {
  const last = order === "last" && Boolean(record.last);
  const split = last ? record.last : record.first;
  const result = split[arm];
  const parts = result.parts.map((p, i) => {
    const success = p.status === "solved";
    const why = p.used.length ? "用到笔记 " + p.used.join(", ") :
      success ? p.trace.join(" -> ") : p.status === "budget" ? "用尽本支额度" : "已试完允许的路径";
    return {label:names[split.ctors[i]], success, why, probes:p.probes, budget:p.budget};
  });
  let reason = lessons[index][2];
  if (index === 3) {
    reason += {
      parent:"先切到“按小题重新查原库”，看看非空分支多试了几次。",
      local:"保持按小题检索，再加入旧笔记，看看空列表这支能省几次。",
      reuse:`和按小题只查原库相比，空列表省了一次，整题从 ${split.local.probes} 次降到 ${result.probes} 次。`
    }[arm];
  }
  if (index === 4 && last) {
    reason = "非空时，下标按定义移动一位。空列表没有合法下标，搜索器还需要从前提推出矛盾。";
  }
  return {parts, reason, family:split.family, solved:result.status === "solved",
          status:result.status, cost:result.probes};
}

if (typeof module !== "undefined") module.exports = {readCase};
if (typeof document !== "undefined") {
  const get = id => document.getElementById(id);
  const position = get("position");
  caseData.forEach((r,i) => get("problem").add(new Option(
    (r.fresh ? "新题 / " : "开发题 / ") + lessons[i][0], String(i))));
  function render() {
    const index = Number(get("problem").value);
    const record = caseData[index];
    position.disabled = !record.last;
    if (position.disabled) position.value = "first";
    const v = readCase(record, index, get("policy").value, position.value);
    get("tip").textContent = record.last ? "这里有下标和列表两个选项。两次结果分开计分。" :
      "这道题只有一个可拆变量。最后一道开发题可以切换变量。";
    get("sample").textContent = record.name;
    get("question").textContent = lessons[index][1];
    get("base").textContent = `只用普通搜索，试了 ${record.base} 次，整题未解。`;
    const kind = {Option:"可选值", Nat:"自然数下标", List:"列表"}[v.family];
    get("pivot").textContent = `先试 ${record.before} 次，再按${kind}分成两种情况。`;
    v.parts.forEach((p,i) => {
      const card = get(i === 0 ? "left" : "right");
      card.classList.toggle("wait", !p.success);
      card.querySelector("h3").textContent = p.label + (p.success ? " / 已证" : " / 未解");
      card.querySelector("code").textContent = `已试 ${p.probes} 次 / 上限 ${p.budget}`;
      card.querySelector("p").textContent = p.why;
    });
    get("status").textContent = v.solved ? "两支合回，整题通过" :
      v.status === "depth" ? "合回超出步数，整题未计分" : "还有分支未解，整题未完成";
    get("count").textContent = `${record.before} + 1 + ${v.parts[0].probes} + ${v.parts[1].probes} = ${v.cost} 次`;
    get("reason").textContent = v.reason;
  }
  for (const id of ["position","policy","problem"]) get(id).addEventListener("change", render);
  render();
  function compare() {
    const v = caseCoverage[get("cohort").value];
    for (const k of ["both","ordinary","missing","neither"]) get(k).textContent = v[k];
    get("sites").textContent = `${v.both + v.ordinary + v.missing + v.neither} 个分支的结果`;
    get("comparison").textContent =
      `原库留下 ${v.missing + v.neither} 个未解分支。逐条试过旧笔记，能直接补上的有 ${v.missing} 个。`;
    const blocked = v.outside ? `其中 ${v.outside} 次引用了许可范围外的常量，已单列并排除。` : "";
    get("diagnostic").textContent =
      `事后额外尝试 ${v.pairs.toLocaleString("zh-CN")} 次，不计入整题成绩。${blocked}这里只试一步。`;
  }
  get("cohort").addEventListener("change", compare);
  compare();
}
