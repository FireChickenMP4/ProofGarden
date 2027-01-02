"use strict";

const planner = makePlanner();
const forgeState = {codes:[], domain:"stats", size:6, index:800, matched:false, score:"calls"};
const quantities = {calls:"次调用",bytes:"个源码字节",nodes:"个证明项节点"};
const number = n => n.toLocaleString("en-US");
const ruleTitle = {rsxx:"一轮做两步", srxrx:"两段循环串联"};
function sameCode(x, y) {
  return x.length === y.length && x.every((k,i) => k === y[i]);
}
function availablePairs() {
  const {plan,measurements} = data.forge;
  // 固定每条模板里的循环参数个数和操作参数个数。
  const pool = forgeState.matched ? plan.pairs.filter(row => row.patterns.every((s,i) =>
    [...s].filter(k => k === "r").length === i+1)) : plan.pairs;
  const unit = forgeState.score;
  return pool.map(row => ({...row,saved:measurements.base.total[unit]-row.total[unit]}))
    .sort((a,b) => b.saved-a.saved);
}
function forgeScreen() {
  const {plan} = data.forge;
  if (!forgeState.codes.length) forgeState.codes = plan.learned.patterns.slice();
  return intro("06", "自动提取", "旧证明里的常用结构，值得留下吗？",
    "从 12 份历史证明中提取两种重复结构，交给 Lean 检查，再放进 21,696 个更大的合成目标里。") +
    `<section class="patterns">
      ${plan.learned.patterns.map(key => {
        const examples = Object.keys(data.forge.history).filter(n => data.forge.history[n] === key);
        return `<article><span class="eyebrow">${key}</span><h2>${ruleTitle[key]}</h2>
          <p>${mono(planner.label(key))}。见 ${examples.length} 份历史证明。</p>
          <details><summary>查看生成的定理与来源</summary><pre><code>${esc(data.forge.theorems[key])}</code></pre>
          <div class="links">${examples.map(n => {
            const id = n.slice(6);
            return traceLink(id,"C",exp.byId(id).title,"B",64);
          }).join("")}</div></details></article>`;
      }).join("")}
    </section>
    <section class="catalog">
      <div class="row"><h2>换两条引理试试</h2>${tabs("scope",[["all","同规模"],["matched","同参数数量"]],
        forgeState.matched ? "matched" : "all","比较范围")}</div>
      <p class="hint">每组建库都用到五次原定理调用。选择“同参数数量”还会固定每条模板需要的循环次数参数和操作参数个数。</p>
      <div id="catalogPanel"></div>
    </section>
    <section class="programs">
      <div class="row"><h2>展开一个具体证明</h2>
        <label class="domainPicker">业务状态
        <select data-key="domain">${selectOptions([["stats","请求计数"],["parity","全偶数列表"]],forgeState.domain)}</select></label></div>
      <p class="hint">每个循环次数都可以是任意自然数。这里按操作树的形状编号，两个状态共用同一套形状。</p>
      <div id="treePanel"></div>
    </section>
    ${forgeCostTable()}`;
}
function drawCatalog() {
  const {plan, measurements} = data.forge;
  const pool = availablePairs();
  const chosen = pool.find(a => sameCode(a.patterns,forgeState.codes)) ||
    pool.find(a => sameCode(a.patterns,plan.learned.patterns));
  forgeState.codes = chosen.patterns.slice();
  const rank = 1 + pool.filter(a => a.saved > chosen.saved).length;
  const tie = pool.filter(a => a.saved === chosen.saved).length;
  const n = pool.length;
  const median = (pool[Math.floor(n/2)].saved+pool[Math.ceil(n/2)-1].saved)/2;
  const controls = [0,1].map(i => {
    const available = [...new Set(pool.map(a => a.patterns[i]))].sort();
    return `<label>第 ${i+1} 条 · ${i+2} 个内部节点
      <select data-key="rule${i}">${selectOptions(available.map(code =>
        [code,planner.label(code)+" · "+code]),forgeState.codes[i])}</select></label>`;
  });
  const pct = (chosen.saved / measurements.base.total[forgeState.score] * 100).toFixed(2);
  const unit = quantities[forgeState.score];
  const coverage = sameCode(chosen.patterns,plan.learned.patterns) ? "历史提取" :
    "所选组合";
  const bars = pool.map((m,i) => {
    const active = sameCode(m.patterns,chosen.patterns);
    const learned = sameCode(m.patterns,plan.learned.patterns);
    return `<span class="pillar${active ? " selected" : learned ? " old" : ""}"
      style="height:${(100*m.saved/pool[0].saved).toFixed(2)}%"
      title="${m.patterns.join(" + ")} · 节省 ${number(m.saved)} ${unit}"></span>`;
  }).join("");
  document.getElementById("catalogPanel").innerHTML = `<div class="pickers">${controls.join("")}</div>
    <div class="scoreRow"><span>按哪一项排名</span>
      ${tabs("score",[["calls","调用数"],["bytes","源码字节"],["nodes","证明项节点"]],forgeState.score,"排名指标")}</div>
    <div class="presets">
      <button data-key="preset" data-value="history">历史提取</button>
      <button data-key="preset" data-value="first">当前范围最优</button>
      <button data-key="preset" data-value="last">当前范围最低</button></div>
    <div class="rankline" aria-live="polite">
      <span>${coverage} · ${tie>1 ? "并列" : ""}第 <strong>${rank}</strong> / ${n}</span>
      <span>节省 <strong>${number(chosen.saved)}</strong> ${unit} · ${pct}%</span>
    </div>
    <div class="distribution" role="img" aria-label="${n} 种组合按节省量从多到少排序，所选组合排名 ${rank}">${bars}</div>
    <div class="row chartNote"><small>最高 ${number(pool[0].saved)}</small>
      <small>中位数 ${number(median)}</small><small>最低 ${number(pool[n-1].saved)}</small></div>
    <p class="hint">橙色为当前组合，深绿为历史提取库。每根线代表一组。切换指标只改变库的排名，各库始终生成调用数最少的证明。模板里的 A、B、C、D 可以填单步操作或整棵操作树。</p>`;
}
function treeDiagram(row) {
  const edges = [], nodes = [];
  let count = 0, maxDepth = 0;
  const marks = row.best.marks;
  function place(t, level) {
    maxDepth = Math.max(level,maxDepth);
    const kids = t.kids.map(k => place(k,level+1));
    const x = kids.length ? (kids[0].x+kids[kids.length-1].x)/2 : 47 + 89*count++;
    const y = 24 + level * 52;
    const mark = marks[t.at];
    for (const k of kids) {
      const same = mark && k.mark && mark.root === k.mark.root;
      edges.push(`<path d="M${x} ${y} C${x} ${y+30} ${k.x} ${k.y-30} ${k.x} ${k.y}"
        stroke="${same ? "var(--accent)" : "#9aafa4"}" stroke-width="${same?3:1.6}" fill="none"/>`);
    }
    const label = t.op || (t.kind === "s" ? "串联" : "循环");
    nodes.push(`<g transform="translate(${x} ${y})">
      <rect x="-36" y="-15" width="72" height="30" rx="6" fill="${mark?"var(--accent)":t.op?"var(--white)":"var(--green)"}" stroke="${t.op?"var(--line)":"none"}" />
      <text font-size="13" y="5" text-anchor="middle" fill="${t.op?"var(--ink)":"white"}">${esc(label)}</text>
      </g>`);
    return {x,y,mark};
  }
  place(row.root,0);
  const w = 5+89*count, h = 48+52*maxDepth;
  return `<svg width="${w}" height="${h}" viewBox="0 0 ${w} ${h}" role="img"
      aria-label="${esc(row.expr)}">${edges.join("")}${nodes.join("")}</svg>`;
}
function drawTree() {
  const {size,index,domain,codes} = forgeState;
  const items = planner.words(size);
  const row = planner.example(domain,size,index,codes);
  const saved = row.base.calls-row.best.calls;
  const chosen = [...new Set(Object.values(row.best.marks).map(m => m.pattern))];
  const script = planner.standalone(data,row,codes);
  document.getElementById("treePanel").innerHTML =
    `<div class="treeTools">${tabs("size", [4,5,6,7].map(n => [n,n+" 个节点"]),size,"内部节点数")}
      <div class="pager">
        <button data-key="offset" data-value="-1" ${index===0?"disabled":""}>上一题</button>
        <label><input aria-label="形状编号" type="number" data-key="ordinal" min="1" max="${items.length}" value="${index+1}"> / ${items.length}</label>
        <button data-key="offset" data-value="1" ${index===items.length-1?"disabled":""}>下一题</button>
      </div>
    </div>
    <div class="presets">
      <button data-key="chooseTree" data-value="max">看节省最多的一题</button>
      <button data-key="chooseTree" data-value="none">看没缩短的一题</button>
    </div>
    <div class="exampleGrid">
      <div class="tree"><div class="canvas">${treeDiagram(row)}</div>
        <p class="hint">橙色相连的操作由一次新引理调用完成。内部节点只计循环与串联。</p>
      </div>
      <div class="proofView">
        <p class="eyebrow">Lean 重放已通过 · ${row.name}</p>
        <h3>原证明 · ${row.base.calls} 次调用</h3><pre><code>${esc(row.base.body)}</code></pre>
        <h3>所选库 · ${row.best.calls} 次调用</h3><pre><code>${esc(row.best.body)}</code></pre>
        <p class="hint">${saved ? "本题节省 "+saved+" 次，使用 "+chosen.map(x=>mono("packed_"+x)).join(" 和 ")+"。" :
          "这组模板没有带来更短的覆盖，保留原证明。"}</p>
      </div>
    </div>
    <details class="carry"><summary>展开独立 Lean 文件</summary>
      <p class="hint">包含定义、单步事实、两条可用模板和当前证明。把文本保存为 Example.lean，用 Lean 4.12.0 运行 lean Example.lean 即可，无需 Mathlib。</p>
      <button data-key="selectCode">选中全部代码</button>
      <textarea aria-label="可独立运行的 Lean 源码" id="exampleSource" readonly spellcheck="false">${esc(script)}</textarea>
    </details>`;
}
function forgeCostTable() {
  const {measurements,plan} = data.forge;
  const metrics = [["base","原库"],["learned","历史提取"],["oracle","调用数最少之一"]];
  const rows = metrics.map(([k,title]) => {
    const t = measurements[k].total;
    return `<tr><th>${title}</th><td>${number(t.calls)}</td><td>${number(t.bytes)}</td><td>${number(t.nodes)}</td></tr>`;
  });
  return `<article class="method"><h2>按调用数比较</h2><div>
    <p>提取的两条引理总共需要 5 次原定理调用。保持这个建库成本，枚举一条含 2 个内部节点的结构和一条含 3 个的结构，一共有 132 种组合。${plan.better} 种比历史库节省更多，${plan.worse} 种节省更少。</p>
    <p>如果再限制每条模板的循环参数和操作参数数量都与历史提取库相同，只剩 18 种组合，其中 8 种调用次数更少。历史中常见的结构，换一批题未必常见。</p></div>
    <h2>证明有多长？</h2><div>
    <div class="scroll"><table><thead><tr><th>21,696 题</th><th>调用数</th><th>源码字节</th><th>证明项节点</th></tr></thead>
      <tbody>${rows.join("")}</tbody></table></div>
    <p>源码只计证明表达式。节点数按 Lean 证明项中去掉元数据后的出现位置计算，包含隐式参数。它不衡量内存或时间。上表三组分别重放。历史库比第一行少用 8.09% 的调用，源码也比最后一行短。</p>
    <p>另把所有候选组合放入同一个 Lean 环境。对同一目标产生同一段证明的组合共用一次检查。共 ${number(plan.pairs.length*21696)} 个实例，${number(data.forge.unique)} 个不同声明。核验时逐份检查实际使用的新引理是否都在所选库中。</p>
    <p>所有新题都来自同一种语法，按树形系统枚举。最优库是在看过这批目标后选出的对照，不能据此保证它在未来最优。</p></div></article>`;
}
function updateForge(key,value,from) {
  const f = forgeState;
  let redraw = true;
  if (key==="scope") {
    f.matched = value==="matched";
    main.querySelectorAll('[data-key="scope"]').forEach(button =>
      button.setAttribute("aria-pressed",String(button.dataset.value===value)));
  } else if (key.startsWith("rule")) {
    f.codes[Number(key.slice(-1))]=value;
  } else if (key==="score") {
    f.score=value;
  } else if (key==="preset") {
    const pool = availablePairs();
    const pair = value==="first" ? pool[0] : value==="last" ? pool[pool.length-1] : data.forge.plan.learned;
    f.codes = pair.patterns.slice();
  } else if (key==="selectCode") {
    document.getElementById("exampleSource").select();
    return;
  } else {
    redraw = false;
    if (key==="size") {f.size=+value; f.index=0;}
    if (key==="domain") f.domain=value;
    const words = planner.words(f.size);
    if (key==="offset") f.index+=+value;
    if (key==="ordinal") f.index=Number.isFinite(+value) ? Math.round(+value)-1 : 0;
    if (key==="chooseTree") {
      let best=-1;
      for (let i=0;i<words.length;i++) {
        const row = planner.example(f.domain,f.size,i,f.codes);
        const diff = row.base.calls-row.best.calls;
        if (value==="none" && diff===0) {f.index=i;break;}
        if (value==="max" && diff>best) {best=diff;f.index=i;}
      }
    }
    f.index = Math.max(0,Math.min(words.length-1,f.index));
  }
  if (redraw) drawCatalog();
  drawTree();
  const next = [...main.querySelectorAll("[data-key]")].find(el =>
    el.dataset.key === key && el.dataset.value === from.dataset.value && !el.disabled);
  next?.focus({preventScroll:true});
}
