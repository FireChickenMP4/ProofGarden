"use strict";

function compareRepairs(rows, limit) {
  const covered = n => n !== null && n <= limit;
  const pairs = rows.map(([name, source, local, growing]) => {
    const a = covered(local), b = covered(growing);
    return {name, source, local, growing, a, b};
  });
  const both = pairs.filter(r => r.a && r.b).length;
  const gain = pairs.filter(r => !r.a && r.b).length;
  const loss = pairs.filter(r => r.a && !r.b).length;
  return {pairs, both, gain, loss, neither: rows.length - both - gain - loss};
}

if (typeof module !== "undefined") module.exports = {compareRepairs};
if (typeof document !== "undefined") {
  const get = id => document.getElementById(id);
  const buttons = document.querySelectorAll(".quick button");
  function render(n) {
    const limit = Math.min(256, Math.max(1, Math.round(n) || 1));
    get("limit").value = get("slider").value = limit;
    for (const button of buttons) button.setAttribute("aria-pressed", Number(button.textContent) === limit);
    const {pairs, both, gain, loss, neither} = compareRepairs(repairData, limit);
    const difference = gain - loss;
    get("verdict").textContent = difference ?
      `加入笔记，${difference > 0 ? "多" : "少"}补好 ${Math.abs(difference)} 组` :
      `两边补好的都是这 ${both} 组`;
    get("summary").textContent =
      `每个空最多试 ${limit} 次。两边都能补好 ${both} 组，都没补好 ${neither} 组。` +
      (gain ? `只有加入笔记才补好 ${gain} 组。` : "") + (loss ? `只有原库补好 ${loss} 组。` : "");
    get("case").textContent = gain ?
      "差别出在空列表。旧笔记恰好是答案，试一次就能填进去。原库也能补好这一步，只是要试两次。" :
      loss ? "差别出在单元素集合。两边最后走的证明路径相同，但加入笔记后，有些成功步骤要更晚才轮到。" :
      limit >= 249 ? "两边补好的引用完全相同。看下面的次数，空列表快了一次，六处集合题合计多试了 126 次。" :
      "空列表已经追平。看表中带括号的数字，两边还有能补好、但暂时没轮到的步骤。";
    for (const [side, key, other, total] of [["base", "a", "b", both + loss], ["growing", "b", "a", both + gain]]) {
      get(side + "Count").textContent = `${total} / ${pairs.length}`;
      get(side + "Strip").replaceChildren(...pairs.map(row => {
        const mark = document.createElement("i");
        if (row[key]) mark.className = row[other] ? "yes" : "alone";
        return mark;
      }));
    }
    const table = get("records");
    table.replaceChildren();
    for (const row of pairs) {
      if (row.local === null && row.growing === null) continue;
      const tr = table.insertRow();
      const name = tr.insertCell();
      name.textContent = row.name;
      const source = document.createElement("span");
      source.textContent = "遮住 " + row.source;
      name.append(source);
      for (const [cost, hit, other] of [[row.local, row.a, row.b], [row.growing, row.b, row.a]]) {
        const td = tr.insertCell();
        td.className = hit ? (other ? "hit" : "only") : "wait";
        td.textContent = cost === null ? "未补好" : hit ? String(cost) : `(${cost})`;
      }
    }
  }
  get("slider").addEventListener("input", e => render(e.target.valueAsNumber));
  get("limit").addEventListener("change", e => render(e.target.valueAsNumber));
  for (const button of buttons) button.addEventListener("click", () => render(Number(button.textContent)));
  render(get("slider").valueAsNumber);
}
