"use strict";

// 用独立表格展示第二轮，保持第一轮预算与诊断题的口径。
function transferTitle(row) {
  const [domain, shape] = row.id.split("_");
  const labels = {
    pair:"单步串联", loop:"单个循环", inside:"一轮包含两步", two:"两个循环",
    nested:"循环嵌套", twoPairs:"两段双步循环",
  };
  return (domain === "stats" ? "请求计数" : "全偶数列表") + " · " + labels[shape];
}
function transferScreen() {
  const trials = data.transfer.trials;
  state.rewrite ??= "both";
  state.transferId ??= "stats_two";
  const labels = [
    ["direct","直接搜索"],["comp","只换组合"],["fold","只换循环"],
    ["both","两者都换"],["bothWithoutExtras","再移除通用引理"],
  ];
  const modes = labels.map(([key, label]) => [key, label + " " +
    trials[key].filter(t => t.record.final).length + "/12"]);
  return intro("05", "跨表示实验", "换一种写法，还找得到吗？",
    "两种新状态，六种操作结构。给定完全相同的业务目标，只改变搜索器能看到的写法和可用引理。") +
    '<section class="transferBench"><div class="row"><h2>选择一种转换</h2>' +
    '<small>独立实验，每题 64 格</small></div>' +
    tabs("rewrite",modes,state.rewrite,"改写方式") +
    '<div class="caseChoice"><label for="transferId">查看目标</label>' +
    '<select data-key="transferId" id="transferId">' +
    selectOptions(trials.direct.map(t => [t.id,transferTitle(t)]),state.transferId) + '</select></div>' +
    '<div id="transferResult">' + transferResult() + '</div></section>' +
    '<article class="method"><h2>两个等价证明</h2><div>' +
    '<p>函数组合从右往左读，' + mono("g ∘ f") + ' 和 ' + mono("follow f g") +
    ' 展开后相同。折叠先执行一步再递归，' + mono("times") + ' 先递归再作用一步。用归纳证明同一操作能穿过自己的迭代，才可以把两种循环互换。</p>' +
    '<details class="source"><summary>查看状态、适配证明和顺序反例</summary><pre><code>' +
    esc(data.transfer.model) + '</code></pre></details></div>' +
    '<h2>实验边界</h2><div><p>转换规则由人指定，Python 按同一操作结构生成目标。Lean 逐一检查两个状态变换函数相等，再把成功脚本放回原始目标重放。通用引理由上一轮保留，新增的领域事实单独给出。</p>' +
    '<p>没有自动发现适配规则。组合是定义等价，脚本中写了 comp_eq_follow，最终证明项也可能省略它。直接依赖按证明项统计。两轮目标数与计量独立，前一页的时间数据只覆盖第一轮。</p></div></article>';
}
function transferResult() {
  const row = data.transfer.trials[state.rewrite].find(t => t.id === state.transferId);
  const r = row.record;
  const info = row.id.startsWith("stats_") ?
    "命中数不超过请求总数。hit 同时增加两个计数，miss 仅增加总数。" :
    "每个元素都是偶数。padZero 在表头插入零，pop 删除表头，空表仍为空。";
  const actions = [...r.script];
  if (row.bridge && r.final) actions.splice(row.args ? 1 : 0, 0, row.bridge);
  const shown = r.final ? '<pre><code>' + esc("theorem transfer_" + row.id + " : " +
    row.goal + " := by\n  " + actions.join("\n  ")) + '</code></pre>' +
    '<dl class="meta"><dt>直接依赖</dt><dd>' + showFacts(r.final.dependencies) +
    '</dd><dt>递归公理</dt><dd>' + showFacts(r.final.axioms) + '</dd></dl>' :
    '<p class="blank">这组工具没有解出该目标。候选用尽不能证明原命题为假。</p>';
  const found = r.events.find(e => e.found)?.found || [];
  return '<p class="transferExplanation">' + info + '</p>' +
    '<div class="transferGoals"><div><h3>原操作</h3>' + mono(row.raw) +
    '</div><div><h3>交给搜索器的操作</h3>' + mono(row.adapted) + '</div></div>' +
    '<p class="hint">首次召回 ' + showFacts(found) +
    '。转换 ' + Number(!!row.bridge) + ' 格，搜索 ' + r.events.length + ' 格。</p>' +
    '<div class="row resultHead"><h3>原目标重放</h3><strong>' +
    (r.final ? "已证" : "未解决") + " / " + row.cost + ' 格</strong></div>' + shown;
}
