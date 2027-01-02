"use strict";
const data = JSON.parse(document.getElementById("snapshot").textContent);
const exp = createExperiment(data);
const main = document.getElementById("main");
const state = {
  budget: 24, depth: 0, cut: "C", id: "list_nested", group: "C",
  lemma: "Garden.chain", index: 0,
};
const esc = v => String(v).replaceAll("&", "&amp;").replaceAll("<", "&lt;")
  .replaceAll(">", "&gt;").replaceAll('"', "&quot;").replaceAll("'", "&#39;");
const pad = n => String(n).padStart(2, "0");
const short = n => n.replace(/^Garden\./, "");
const mono = s => '<code>' + esc(s) + '</code>';
const textState = {proved: "已证", limited: "预算不足", open: "未解决"};
const factNotes = {
  chain: "第一步产出的证据，恰好是第二步的前提。两步必须各自保持同一性质。",
  repeat_ok: "零轮保留原状态。多做一轮时，先用归纳假设拿到上一轮的证据，再用单步规则。",
  refill_ok: "加上任意自然数都不会让正库存归零。",
  double_ok: "用原库存再补一次货。",
  push_ok: "插入一个元素后，列表必然非空。",
  mirror_ok: "若反转后为空，再反转一次，原列表也只能为空。",
  swap_ok: "把两个相等的计数器交换，等式方向也随之交换。",
  bump_ok: "对相等的两边加上同一个自然数。",
  restockTwice: "旧题。连续补货两次，第二次拿到第一次的正库存证据。",
  restockLoop: "旧题。对补货次数归纳，循环中每一步都保持正库存。",
  debit_refuted: "取库存 1，扣去 1 后得到 0。这里直接证明了原命题的否定。",
  debit_guarded: "补上前提，只有扣减量严格小于库存时才保证剩余量为正。",
  ceiling_passes: "对 UInt8 而言，恒返回 255 就能满足两个上界条件。",
  ceiling_rejected: "要求结果来自两个输入之一，输入 1 和 2 就能排除恒返回 255 的实现。",
};
function tabs(key, options, current, title) {
  return '<div class="switch" role="group" aria-label="' + esc(title) + '">' +
    options.map(([v, label]) => '<button type="button" data-key="' + key + '" data-value="' +
    esc(v) + '" aria-pressed="' + (String(current) === String(v)) + '">' + esc(label) + '</button>').join("") + '</div>';
}
function linkFact(name) {
  return data.audits[name] ? '<a class="fact" href="#library/' + name + '">' +
    mono(short(name)) + '</a>' : mono(short(name));
}
function showFacts(names, empty = "无") {
  return names.length ? names.map(linkFact).join(" ") : '<span class="muted">' + esc(empty) + '</span>';
}
function selectOptions(items, selected) {
  return items.map(([value, text]) => '<option value="' + esc(value) + '"' +
    (value === selected ? " selected" : "") + '>' + esc(text) + '</option>').join("");
}
function compactStep(step) {
  return step.replace(/\[Garden\.[^\]]+\]/g, "[…]").replaceAll("Garden.", "").replace(/^solve \| /, "");
}
function status(row) {
  return '<span class="state ' + row.state + '">' + textState[row.state] + '</span>';
}
function proof(row) {
  const item = exp.byId(row.id);
  if (!row.proved) {
    const reason = row.state === "limited" ? "此时还没有完整证明。增加预算可以继续查看轨迹。" :
      "候选已用尽。搜索结果本身不能说明命题为假。";
    return '<p class="blank">' + reason + '</p>';
  }
  const script = "theorem proof_" + row.id + " : " + item.goal + " := by\n  " + row.script.join("\n  ");
  return '<pre><code>' + esc(script) + '</code></pre><dl class="meta"><dt>直接依赖</dt><dd>' +
    showFacts(row.audit.dependencies) + '</dd><dt>递归公理</dt><dd>' + showFacts(row.audit.axioms) + '</dd></dl>';
}
function budgetControl() {
  return '<div class="budget"><label for="budget">每题预算</label>' +
    '<output for="budget" class="mono" id="amount">' + state.budget + ' 格</output>' +
    '<input type="range" min="1" max="64" id="budget" value="' + state.budget + '">' +
    '<div class="ticks">' + [1, 6, 9, 12, 15, 23, 64].map(n =>
      '<button data-key="budget" data-value="' + n + '" title="切换到 ' + n + ' 格">' + n + '</button>').join("") +
    '</div></div>';
}
function route() {
  const [name, id, group, other, budget] = location.hash.slice(1).split("/");
  if (name === "library" && Object.hasOwn(data.audits, id)) state.lemma = id;
  if (name === "trace") {
    if (exp.byId(id)) state.id = id;
    if (exp.groups.includes(group)) {
      state.group = group;
      state.other = exp.groups.includes(other) && group !== other ? other : counterpart(group);
    }
    if (Number.isInteger(+budget) && +budget >= 1 && +budget <= exp.limit) state.budget = +budget;
    state.index = 0;
  }
  return ["lab", "library", "trace", "method", "transfer", "forge", "arena"].includes(name) ? name : "lab";
}

const components = ["串联", "循环", "循环内串联", "两个循环"];
const names = {A: "基础策略", B: "单步事实", C: "通用引理"};
const experiences = {
  repair: "扣掉全部库存后还能补 1。若强求每一步都保持正数，证明会在哪里走不通？",
  cancel: "两次交换可以直接消去。引理即使出现在证明中，也可能有更简单的替代解。",
  debit: "从 1 扣 1，结果是 0。反例有单独的 Lean 证明，和搜索耗尽是两份证据。",
};
const arrow = '<svg aria-hidden="true" width="16" height="16" viewBox="0 0 16 16"><path d="M2 8h12m-5-5 5 5-5 5" fill="none" stroke="currentColor" stroke-width="1.5"/></svg>';
function groupNames() {
  const d = state.depth || "";
  return ["A" + d, "B" + d, d ? "C" + d : state.cut];
}
function counterpart(g) {
  if (g.startsWith("no")) return "C";
  return (g.startsWith("C") ? "B" : "C") + g.slice(1);
}
function traceHref(id, group, other = counterpart(group), budget = state.budget) {
  return `#trace/${id}/${group}/${other}/${budget}`;
}
function traceLink(id, group, text, other, budget) {
  return `<a class="go" href="${traceHref(id,group,other,budget)}">${esc(text)}${arrow}</a>`;
}
function illustration() {
  return `<svg viewBox="0 0 338 125" class="twigs" aria-label="两份单步证据通过 chain 组成一轮，再用 repeat_ok 推广到任意轮" role="img">
    <defs><pattern id="dots" width="13" height="13" patternUnits="userSpaceOnUse"><circle cx="4" cy="4" r=".85" fill="currentColor" opacity=".24"/></pattern></defs>
    <rect width="338" height="125" fill="url(#dots)"/>
    <g stroke="currentColor" fill="none" stroke-width="1.6">
      <path d="M26 28 C96 28 80 63 135 63 H288"/>
      <path d="M26 98 C96 98 80 63 135 63"/>
      <path d="M204 63c-14-57 62-57 48-1" stroke-dasharray="4 3"/>
      <path d="M248 52l4 10 8-7M277 56l11 7-11 7"/>
    </g>
    <g fill="currentColor"><circle cx="26" cy="28" r="6"/><circle cx="26" cy="98" r="6"/>
      <rect x="120" y="56" width="14" height="14" transform="rotate(45 127 63)"/></g>
    <circle cx="303" cy="63" r="11" fill="var(--accent)"/>
    <g fill="currentColor" class="mono" font-size="13">
      <text x="11" y="57">hf</text><text x="11" y="80">hg</text>
      <text x="106" y="94">chain</text><text x="193" y="94">repeat_ok</text>
    </g>
  </svg>`;
}
function intro(number, category, title, copy, art = "") {
  return `<section class="intro"><div><div class="kicker">${number} / ${category}</div>
    <h1>${esc(title)}</h1><p>${esc(copy)}</p></div>${art}</section>`;
}
function labScreen() {
  return intro("01", "证明复用实验", "一条引理值多少？",
    "给同一个搜索器不同的工具，看它能证明几道题。试着移除一条引理，或让基础策略自己做归纳。", illustration()) +
    `<section class="bench" aria-label="实验设置与对照">
      <aside class="controls">
        <div class="row"><h2>实验设置</h2><button class="reset" data-key="reset">重置</button></div>
        ${budgetControl()}
        <div class="field"><h3>主动归纳</h3>
          ${tabs("depth", [[0,"关闭"],[1,"一层"],[2,"两层"]],state.depth,"最大归纳层数")}</div>
        <div class="field">
          <label for="cut">C 组可用引理</label>
          <select id="cut" data-key="cut" ${state.depth ? "disabled" : ""}>
          ${selectOptions([["C","保留两条"],["noChain","移除 chain"],["noRepeat","移除 repeat_ok"]],state.cut)}</select>
        </div>
        <p class="hint">${state.depth ? "移除引理的实验只在关闭主动归纳时进行。" : "每召回一次或尝试一段脚本用一格，失败也计入。"}</p>
      </aside>
      <div id="matrix"></div>
    </section>
    <section class="examples">
      <div class="row"><h2>再看三道诊断题</h2><small>单独分析，不计入上方成绩</small></div>
      <div class="editorial">${exp.controls.map((c,i) =>
        `<a class="study" href="#trace/${c.id}/C"><span class="eyebrow">${["过强的前提","可替换的证明","命题的反例"][i]}</span>
          <h3>${esc(c.title)}${arrow}</h3><p>${esc(experiences[c.id])}</p></a>`).join("")}</div>
    </section>`;
}
function tile(group, item) {
  const row = exp.read(group, item.id, state.budget);
  const description = `${exp.label(group)} · ${item.domain} · ${item.title} · ${textState[row.state]} · ${row.cost} 格`;
  return `<a class="tile ${row.state}" href="${traceHref(item.id,group)}" aria-label="${esc(description)}"
      title="${esc(description)}" data-hint="${esc(description)}">
      ${row.proved ? row.cost : row.state === "limited" ? "?" : "–"}</a>`;
}
function scoreRow(group, index) {
  const mark = "ABC"[index];
  const name = group.startsWith("no") ? exp.label(group) : names[mark];
  return `<div class="heat line${index}">
    <span class="name"><b>${mark}</b> ${esc(name)}</span>
    ${components.map(shape => `<div class="triplet">${exp.main.filter(item => item.shape === shape)
      .map(item => tile(group,item)).join("")}</div>`).join("")}
    <strong class="total">${exp.total(group, state.budget)}<small>/12</small></strong>
  </div>`;
}
function impact(groups) {
  const [a,b,c] = groups.map(g => exp.total(g, state.budget));
  const d = c - b;
  const title = !c && !b && !a ? "三组都还没有完成证明" :
    d === 0 ? "B、C 两组通过数相同" : `C 组比 B 组${d > 0 ? "多" : "少"}通过 ${Math.abs(d)} 题`;
  let text = "增大预算，观察每组何时找到证明。";
  if (state.budget >= 15 && !state.depth) {
    text = state.cut === "C" ? "把主动归纳改成两层，看看通过率差距还在不在。" :
      state.cut === "noChain" ? "少了 chain，搜索器仍能逐步推理，但无法串起两个任意长度的循环。" :
      "少了 repeat_ok，搜索器只能处理无循环的三道主任务。";
  } else if (state.depth === 2 && a === b && b === 12 && c === 12) {
    text = "三组都通过了 12 题。还有区别吗？去实验方法里比较实际耗时。";
  } else if (state.depth === 1 && state.budget >= 15) {
    text = "一层归纳能处理单个循环。把两个循环串起来，基线还需要另一次归纳。";
  } else if (a > c || b > c) {
    text = "相同预算下，检索和多次拆分也有开销。点开单元格看每一格花在哪里。";
  }
  return `<div class="impact"><div aria-live="polite"><strong>${title}</strong><p>${text}</p></div>
    ${state.depth === 2 ? '<a href="#method" class="go">比较开销' + arrow + '</a>' :
      traceLink("list_two",groups[2],"看两段循环")}</div>`;
}
function renderMatrix() {
  const groups = groupNames();
  document.getElementById("matrix").innerHTML =
    `<div class="row matrixTitle"><h2>12 道题的证明结果</h2><small>每格可点开重放</small></div>
    <div class="heat labels"><span>搜索组</span>${components.map(x => `<span>${x}</span>`).join("")}<span>已证</span></div>
    ${groups.map(scoreRow).join("")}
    <div class="key"><span><i class="sample good">6</i>已证，数字为格数</span><span><i class="sample low">?</i>预算不足</span>
    <span><i class="sample empty">–</i>未解决</span></div>
    <p class="caption" id="hint">每组三格从左到右依次为库存、列表、双计数器。</p>
    ${impact(groups)}`;
}

const groupOrder = ["A", "B", "C", "noChain", "noRepeat", "A1", "B1", "C1", "A2", "B2", "C2"];
function groupSelect(selected) {
  return selectOptions(groupOrder.map(g => [g, g + " · " + exp.label(g)]), selected);
}
function traceScreen() {
  const item = exp.byId(state.id);
  return intro("02", "逐步重放", item.title, experiences[item.id] ||
    "从最初的证明目标出发，检查搜索器找到哪些引理、尝试后留下什么，还可以换一组证明作比较。") +
    `<section class="traceSettings">
      <label>选择题目<select data-key="id">${selectOptions(data.cases.map(c =>
        [c.id, c.domain + " · " + c.title]), item.id)}</select></label>
      <label>搜索组<select data-key="group">${groupSelect(state.group)}</select></label>
      ${budgetControl()}
    </section>
    <div class="statement"><span class="eyebrow">Lean 目标</span>${mono(item.goal)}</div>
    <section id="tracePane"></section>
    ${item.id === "debit" ? `<aside class="warning"><h3>这里有一个独立反例</h3>
      <p>${linkFact("Garden.debit_refuted")} 证明了原命题的否定。初始库存 1 为正，扣 1 后得到 0。这一结论来自独立证明。</p></aside>` : ""}
    <section id="pair"></section>`;
}
function eventTitle(e) {
  if (e.found) return "召回 " + e.found.length + " 条候选";
  return compactStep(e.step);
}
function stepStatus(e) {
  if (e.found) return "检索";
  if (e.error) return "失败";
  return e.after.length ? "推进" : "完成";
}
function why(e) {
  if (e.found) return e.found.length ?
    "按当前目标中出现的操作符查找，外层操作对应的候选排在前面。召回后还要检查适用位置。" :
    "允许使用的目录里没有匹配当前操作符的候选。仍可尝试局部假设和基础策略。";
  if (e.error) {
    if (e.step === "assumption") return "当前上下文里还没有一条假设能直接完成目标。";
    if (e.step === "rfl") return "当前目标没有通过自反性检查。";
    if (e.step.startsWith("apply ")) return "候选的结论没能匹配当前目标，搜索器保留原状态并换一个动作。";
    if (e.step.includes("induction")) return "这段归纳脚本仍有未解决的子目标。";
    return "这段脚本没能完成证明。失败消耗的预算在回溯后仍然计入。";
  }
  if (e.step === "apply Garden.chain") return state.id === "repair" ?
    "这里要求扣减后库存依然为正。若把库存扣空，就不满足这个中间条件。整段操作仍可能成立。" :
    "把串联拆成两份单步保持性证明。上一阶段要保证的性质正好是下一阶段的前提。";
  if (e.step === "apply Garden.repeat_ok") return "任意轮数的保持性可由单轮推出。循环归纳已经封装在这条引理中。";
  if (e.step === "intro s hs") return "任取初始状态 s，并假定它满足性质 hs。接下来直接证明操作后的状态满足同一性质。";
  if (!e.after.length) return "所有待证目标都已完成。展开下方证明，可核对独立重放的脚本和依赖。";
  return "这一步生效了。下方列出当前剩余的全部目标，其他分支的待证项也在其中。";
}
function drawStep() {
  const row = exp.read(state.group, state.id, state.budget);
  const events = exp.timeline(row);
  state.index = Math.max(0, Math.min(events.length - 1, state.index));
  const e = events[state.index];
  const pane = document.getElementById("tracePane");
  pane.innerHTML = `<div class="traceHeading row">
    <h2>搜索轨迹 <span class="muted mono">${pad(e.index)} / ${pad(events.length)}</span></h2>
    <div class="pager"><button data-key="step" data-direction="1" data-value="${state.index - 1}" ${state.index === 0 ? "disabled" : ""}>上一步</button>
      <button data-key="step" data-direction="2" data-value="${state.index + 1}" ${state.index === events.length-1 ? "disabled" : ""}>下一步</button></div></div>
    <div class="traceLayout">
      <div class="timeline" aria-label="预算内所有搜索动作">${events.map((x,i) =>
        `<button class="event ${x.error ? "failed" : ""}" data-key="step" data-value="${i}" aria-pressed="${i === state.index}">
          <span class="mono">${pad(x.index)}</span><span class="command">${x.back ? "<b>回退</b> " : ""}${esc(eventTitle(x))}</span>
          <small>${stepStatus(x)}</small></button>`).join("")}
      </div>
      <div class="inspector" aria-live="polite">
        <div class="row"><span class="eyebrow">第 ${e.index} 格 / ${stepStatus(e)}</span>
        ${e.back ? '<b class="back">回到较早的目标</b>' : ""}</div>
        <h3>当前目标</h3><div class="expression">${mono(e.target)}</div>
        <h3>${e.found ? "找到的候选" : "尝试的脚本"}</h3>
        <div class="expression">${e.found ? showFacts(e.found) : mono(e.step)}</div>
        <p>${why(e)}</p>
        ${e.error ? `<details><summary>Lean 反馈摘要</summary>${mono(e.error)}</details>` : ""}
        ${e.after?.length ? `<h3>剩余目标 · ${e.after.length}</h3><ol>${e.after.map(x => "<li>"+mono(x)+"</li>").join("")}</ol>` : ""}
      </div>
    </div>`;
  const selected = pane.querySelector('.timeline [aria-pressed="true"]');
  const list = selected.parentElement;
  list.scrollTop = selected.offsetTop - list.clientHeight * 0.38;
}
function drawPair() {
  if (state.other === state.group || !state.other)
    state.other = counterpart(state.group);
  const left = exp.read(state.group, state.id, state.budget);
  const right = exp.read(state.other, state.id, state.budget);
  const info = row => `<div class="compareProof"><div class="row">
    <h3>${esc(row.group)} · ${esc(exp.label(row.group))}</h3>${status(row)}</div>
    <p class="hint">消耗 ${row.cost} 格，共 ${row.events.filter(e => e.step).length} 次脚本尝试</p>
    ${proof(row)}</div>`;
  document.getElementById("pair").innerHTML = `<div class="row pairHead">
    <h2>同一目标，换一组工具</h2><label>对照组
      <select data-key="other">${selectOptions(groupOrder.filter(g => g !== state.group)
        .map(g => [g, g + " · " + exp.label(g)]),state.other)}</select></label></div>
    <div class="comparison">${info(left)}${info(right)}</div>`;
}
function factMenu(names) {
  return names.map(n => `<a href="#library/Garden.${n}" ${state.lemma === "Garden." + n ? 'aria-current="page"' : ""}>${mono(n)}</a>`).join("");
}
function citationRow(c, name, budget) {
  const flags = exp.compare(c.id, name, budget);
  const letter = b => b ? '<span class="yes">是</span>' : '<span class="muted">否</span>';
  const delta = flags.lost ? "不再通过" : flags.gained ? "新增通过" :
    flags.delta === null ? "两组未过" : flags.delta === 0 ? "格数相同" :
      (flags.delta > 0 ? "多 " : "少 ") + Math.abs(flags.delta) + " 格";
  return `<tr><th scope="row">${traceLink(c.id,"C",c.title,exp.cuts[name],budget)}</th>
    <td>${letter(flags.found)}</td><td>${letter(flags.tried)}</td><td>${letter(flags.used)}</td>
    <td class="${flags.lost ? "lost" : ""}">${delta}</td></tr>`;
}
function showUsage() {
  const n = state.lemma;
  if (!exp.cuts[n]) return;
  const count = exp.summary(n, state.budget);
  document.getElementById("usage").innerHTML =
    `<p class="bigSummary" aria-live="polite">${count.used} 道题引用了它，移除后 <em>${count.lost} 道</em>不再通过。</p>
    <p class="hint">在相同预算下比较 C 与 ${esc(exp.cuts[n])}。两组都关闭主动归纳。每道题最多计一次。</p>
    <div class="scroll"><table class="usageTable"><thead><tr><th>12 道主任务</th>
      <th>找到</th><th>试用</th><th>引用</th><th>移除后</th></tr></thead>
      <tbody>${exp.main.map(c => citationRow(c,n,state.budget)).join("")}</tbody>
    </table></div>`;
}
function libraryScreen() {
  const name = state.lemma;
  const note = factNotes[short(name)];
  const decl = exp.declaration(name);
  const audit = data.audits[name];
  const refs = Object.entries(data.audits).filter(([k,v]) => k !== name && v.dependencies.includes(name)).map(([n]) => n);
  const users = data.cases.filter(c => exp.read("C", c.id).audit?.dependencies.includes(name));
  return intro("03", "引理库", "一份证明留下了什么？", "从接口回到源代码，再去看下游的证明有没有真正用到它。") +
    `<section class="library">
      <aside class="factMenu">
        <h3>通用引理</h3>${factMenu(["chain","repeat_ok"])}
        <h3>领域事实</h3>${factMenu(data.meta.groups.B)}
        <h3>历史题与反例</h3>${factMenu(["restockTwice","restockLoop","debit_refuted","debit_guarded","ceiling_passes","ceiling_rejected"])}
      </aside>
      <article class="decl">
        <span class="eyebrow">Reuse/${decl.file}.lean</span>
        <h2 class="mono">${esc(name)}</h2>
        <p>${esc(note)}</p>
        <pre><code>${esc(audit.type)}</code></pre>
        <details class="source"><summary>展开 Lean 原始证明</summary><pre><code>${esc(decl.block)}</code></pre></details>
        <dl class="meta"><dt>直接依赖</dt><dd>${showFacts(audit.dependencies,"无项目内直接依赖")}</dd>
          <dt>递归公理</dt><dd>${showFacts(audit.axioms)}</dd>
          <dt>库中调用者</dt><dd>${showFacts(refs,"其余收录定理未直接引用")}</dd></dl>
        ${exp.cuts[name] ?
          `<div class="usageHead"><h2>移除后会怎样？</h2>${budgetControl()}</div><section id="usage"></section>` :
          `<h2 class="linkedTitle">C 组直接引用 · 完整预算</h2>
            <div class="links">${users.length ? users.map(c => traceLink(c.id,"C",c.title,"B",64)).join("") :
              "没有直接引用。历史题和反例在搜索时单独隔离。"}</div>`}
      </article>
    </section>`;
}

function metricPlot() {
  const options = {
    searchNS: ["搜索耗时", x => (x / 1e6).toFixed(2) + " ms"],
    auditNS: ["检查与审计", x => (x / 1e6).toFixed(2) + " ms"],
    searchHB: ["搜索 Heartbeats", x => x.toLocaleString("en-US")],
    steps: ["总格数", x => x + " 格"],
    tries: ["脚本尝试", x => x + " 次"],
  };
  const key = state.metric || "searchNS";
  const rows = ["A2","B2","C2"].map(g => {
    const all = exp.main.flatMap(c => exp.read(g,c.id).events);
    const stat = data.timings.summary[g][key];
    return {g, value: stat ? stat.median : key === "steps" ? all.length : all.filter(e => e.step).length};
  });
  const max = Math.max(...rows.map(r => r.value));
  return `<div class="row plotHead"><h2>同为 12 题通过，开销一样吗？</h2>
     <select aria-label="对比指标" data-key="metric">${selectOptions(Object.entries(options)
       .map(([k,[label]]) => [k,label]),key)}</select></div>
    <div class="bars" aria-live="polite">${rows.map(({g, value}) =>
      `<div class="barRow"><span>${g} · ${names[g[0]]}</span>
      <div class="track"><div style="width:${value / max * 100}%"></div></div>
      <strong class="mono">${options[key][1](value)}</strong></div>`).join("")}</div>
    <p class="hint">${["steps","tries"].includes(key) ? "总格数包括检索和脚本尝试。一次尝试可以包含多层归纳。" :
      "每轮先对 12 题求和，再取 9 轮中位数。此处固定为两层归纳、每题 64 格。"}</p>`;
}
function methodScreen() {
  return intro("04", "实验方法", "怎样才算真的复用了？", "找到、试过、引用、移除后影响结果，分别保留证据。") +
    `<section class="plot" id="metrics">${metricPlot()}</section>
    <article class="method">
    <h2>先给基线同样的机会</h2><div>
      <p>三种状态，各有串联、循环、循环内串联、两个循环四种结构。每题 64 格。A 只能用基础策略，B 多六条领域事实，C 再加 ${linkFact("Garden.chain")} 和 ${linkFact("Garden.repeat_ok")}。每组单独启动 Lean。</p>
      <table><thead><tr><th>主动归纳</th><th>A</th><th>B</th><th>C</th></tr></thead>
      <tbody>${["","1","2"].map(d => `<tr><th>${d ? d + " 层" : "关闭"}</th>${["A","B","C"].map(g =>
        `<td>${exp.total(g+d,64)} / 12</td>`).join("")}</tr>`).join("")}</tbody></table>
      <p>把归纳开放到两层，三组的通过数就相同了。此时比较实际耗时才有意义。A2 花的总格数最少，C2 尝试的脚本最少。长脚本里可以有多次归纳、简化和自动算术。</p></div>
    <h2>读懂一格预算</h2><div>
      <p>统一引入最外层参数后，每召回一次或尝试一段候选脚本，分别收一格。空召回和失败分支也计数。搜索顺序固定，预算只决定何时停止。阅读器从本地实测轨迹截取对应前缀，浏览器无需运行编译器。</p>
      <p>额外逐格复跑了 ${Object.values(data.timings.sweep).reduce((a,b)=>a+b,0)*data.cases.length} 次。各组从 1 格检查到最长轨迹再多一格。之后所有题都已经终止，完整预算也独立重跑过。</p>
      ${traceLink("repair","C","查看一次实际回退","B",64)}</div>
    <h2>计时从哪里开始</h2><div>
      <p>每次新进程运行 Lean，轮换三组顺序。搜索包含候选索引、目标 elaboration、脚本生成、尝试和记录轨迹。检查与审计包含实例化最终证明、内核检查和提取依赖。原始 Heartbeats 取自 ${mono("IO.getNumHeartbeats")} 的差值。</p>
      <p>这些数字不包括进程启动、模块导入、建库、独立重放和报告生成。题目和引理是为这个小实验手工设计的。没有训练或评测大模型，不能由此判断知识库在陌生数学题上的收益。</p></div>
    <h2>怎样核验</h2><div>
      <p>每份证明先在临时环境里交给 Lean 内核，然后恢复环境。成功的脚本再脱离搜索器重新编译，并复查类型、直接依赖和公理。直接依赖仅展示 Garden 命名空间。递归公理只允许 propext、Quot.sound 和 Classical.choice。</p>
      <p>在随附项目目录里运行以下命令，可重跑全部 11 组并与原始证据比较。</p>
      <pre><code>python3 check.py</code></pre>
      <p class="hint">${esc(data.meta.lean)}</p><p class="hint mono digest">SHA-256 ${esc(data.digest)}</p>
    </div></article>`;
}
let page;
function syncBudget() {
  const slider = document.getElementById("budget");
  if (slider) {
    slider.value = state.budget;
    slider.style.setProperty("--fill", ((state.budget - 1) / 63 * 100) + "%");
    document.getElementById("amount").textContent = state.budget + " 格";
    document.querySelectorAll(".ticks button").forEach(b =>
      b.setAttribute("aria-pressed",String(+b.dataset.value === state.budget)));
  }
  if (page === "lab") renderMatrix();
  if (page === "trace") {drawStep(); drawPair();}
  if (page === "library") showUsage();
}
function render() {
  main.innerHTML = {lab: labScreen, library: libraryScreen, trace: traceScreen, method: methodScreen,
    transfer: transferScreen, forge: forgeScreen, arena: arenaScreen}[page]();
  document.querySelectorAll("nav a").forEach(a => {
    if (a.hash === "#" + page) a.setAttribute("aria-current", "page");
    else a.removeAttribute("aria-current");
  });
  syncBudget();
  if (page === "forge") {drawCatalog(); drawTree();}
  if (page === "arena") drawArena();
}
function navigate() {
  page = route();
  render();
  window.scrollTo(0,0);
}
function saveTrace() {
  if (page !== "trace") return;
  const hash = traceHref(state.id,state.group,state.other);
  try { history.replaceState(null,"",hash); }
  catch { location.hash = hash; }
}
function update(key, value, from) {
  if (page === "forge") return updateForge(key,value,from);
  if (page === "arena") return updateArena(key,value);
  if (key === "rewrite" || key === "transferId") {
    state[key] = value;
    document.getElementById("transferResult").innerHTML = transferResult();
    main.querySelectorAll('[data-key="rewrite"]').forEach(b =>
      b.setAttribute("aria-pressed",String(b.dataset.value === state.rewrite)));
    return;
  }
  if (key === "budget") {
    state.budget = Math.max(1,Math.min(64,+value));
    syncBudget();
    if (from?.tagName === "BUTTON") saveTrace();
    return;
  }
  if (key === "step") {
    const pager = from.closest(".pager");
    state.index = +value;
    drawStep();
    const target = pager ?
      document.querySelector(".pager button:nth-child(" + (from.dataset.direction || "2") + ")") :
      document.querySelector('.event[aria-pressed="true"]');
    const next = target?.disabled ? document.querySelector(".pager button:not(:disabled)") : target;
    next?.focus({preventScroll:true});
    return;
  }
  if (key === "metric") {
    state.metric = value;
    document.getElementById("metrics").innerHTML = metricPlot();
  } else if (key === "other") {
    state.other = value;
    drawPair();
    saveTrace();
  } else if (key === "group" || key === "id") {
    state[key] = value;
    state.index = 0;
    render();
    saveTrace();
  } else {
    if (key === "reset") {
      Object.assign(state, {budget:24, depth:0, cut:"C"});
    } else if (key === "depth") {
      state.depth = +value;
      if (state.depth) state.cut = "C";
    } else if (key === "cut") {
      state.cut = value;
    }
    render();
  }
  const focus = Array.from(main.querySelectorAll("[data-key]")).find(e =>
    e.dataset.key === key && (e.tagName === "SELECT" || e.dataset.value === from.dataset.value));
  focus?.focus({preventScroll:true});
}
main.addEventListener("click", e => {
  const b = e.target.closest("button[data-key]");
  if (b) update(b.dataset.key,b.dataset.value,b);
});
main.addEventListener("input", e => {
  if (e.target.id === "budget") update("budget",e.target.value,e.target);
  if (e.target.id === "arenaBudget") update("allowance",e.target.value,e.target);
});
main.addEventListener("change", e => {
  if (e.target.id === "budget") saveTrace();
  if (e.target.matches('select[data-key],input[data-key="ordinal"]')) {
    update(e.target.dataset.key,e.target.value,e.target);
  }
});
for (const kind of ["mouseover", "focusin","mouseout","focusout"]) main.addEventListener(kind,e => {
  const tile = e.target.closest(".tile");
  if (!tile) return;
  document.getElementById("hint").textContent = (kind === "mouseover" || kind === "focusin") ?
    tile.dataset.hint : "每组三格从左到右依次为库存、列表、双计数器。";
});
window.addEventListener("hashchange", navigate);
document.getElementById("stamp").textContent = "SHA-256 / " + data.digest.slice(0,12);
navigate();
