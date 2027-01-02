"use strict";

const catalogs = [
  ["base","原库"],["late","历史库放后面"],["early","历史库放前面"],
  ["prior","上批优胜的两条"],["smallFirst","全部 28 条，短的在前"],["largeFirst","全部 28 条，长的在前"]
];
const benchState = {budget:40, group:"prior", id:"pal_162", edge:40, sample:"both"};
function arenaCount(row, budget) {
  return Boolean(row[1] && row[0] <= budget);
}
function pairedScore(a,b,budget) {
  let gain=0, loss=0, left=0, right=0;
  for (let i=0;i<a.length;i++) {
    const x=arenaCount(a[i],budget), y=arenaCount(b[i],budget);
    left+=Number(x); right+=Number(y);
    gain+=Number(!x && y); loss+=Number(x && !y);
  }
  return {left,right,gain,loss};
}
function arenaScreen() {
  const study = data.arena;
  const options = study.cases.map(c => {
    const [d,n] = c.id.split("_");
    return [c.id,(d==="pal" ? "回文列表" : "水量守恒")+" · "+n];
  });
  if (!options.some(x => x[0]===benchState.id)) benchState.id=options[0][0];
  return intro("07", "限额搜索", "搜得到，就用得上吗？",
    "同样的引理，改变尝试顺序，或在尝试前先核对操作结构。Lean 在 128 种新形状、两个新场景上实际搜索。") +
    `<section class="arenaControls"><div>
      <h2>每题最多几格</h2>
      <p class="hint">检索一次或尝试一步各用 1 格。失败与回退都消耗预算。</p></div>
      <div class="arenaRange">
        <label for="arenaBudget">预算 <output id="arenaNumber" class="mono"></output></label>
        <div class="presets"><button data-key="allowance" data-value="40">40 格</button>
        <button data-key="allowance" data-value="96">96 格</button></div>
        <input id="arenaBudget" type="range" min="0" max="96" value="${benchState.budget}">
      </div></section>
      <div id="arenaScores" aria-live="polite"></div>
      <section class="arenaExample"><h2>同一题，两份搜索记录</h2>
      <div class="pickers">
        <label>引理目录<select data-key="arenaGroup">${selectOptions(catalogs,benchState.group)}</select></label>
        <label>配对样例<select data-key="arenaId">${selectOptions(options,benchState.id)}</select></label>
      </div>
      <div id="arenaCompare"></div>
      </section>${boundaryScreen()}${planScreen()}${arenaEvidence()}`;
}
function arenaBars() {
  const study=data.arena, budget=benchState.budget;
  const scores=catalogs.map(([g,label])=>{
    const r=pairedScore(study.raw.compact[g],study.filtered.compact[g],budget);
    function bar(n,kind) {
      return `<div class="arenaBar ${kind}"><span style="width:${100*n/study.count}%"></span></div>`;
    }
    return `<tr><th scope="row">${label}</th><td>${r.left}${bar(r.left,"raw")}</td>
      <td>${r.right}${bar(r.right,"filtered")}</td><td>+${r.gain}</td><td>−${r.loss}</td></tr>`;
  }).join("");
  const measured = [40,96].includes(budget);
  return `<div class="scroll"><table class="arenaTable"><thead><tr><th>每组 ${study.count} 题</th>
      <th>原搜索通过</th><th>先筛结构通过</th><th>新增</th><th>退步</th></tr></thead>
      <tbody>${scores}</tbody></table></div>
    <p class="hint">${measured?"该预算在 Lean 里独立运行过。":"按 96 格的真实轨迹截取到当前预算，40 和 96 格两档独立验证过。"}
    新增和退步比较同一目录筛选前后的同一道题。结构检查属于检索内部的额外工作，表内没有按节点另收费。</p>`;
}
function arenaTrace(raw, title, item, screened, budget=benchState.budget) {
  const events=raw.events.slice(0,budget);
  const done=raw.audit && raw.events.length<=budget;
  const proof=done ? "theorem proof_"+item.id+" : "+item.goal+" := by\n  "+raw.script.join("\n  ") : "";
  const failures=events.filter(e => e.error!=null).length;
  const visits=events.reduce((sum,e)=>sum+(e.screen?.[1]||0),0);
  const planning=events.reduce((sum,e)=>sum+(e.planning||0),0);
  const selected=events.map((e,i)=>{
    const body=e.found ? "检索 "+e.found.map(short).join(" · ") :
      compactStep(e.step)+(e.error!=null ? " （失败）" : "");
    const detail=e.found ? e.goal : e.error || (e.after.length ? e.after.join("\n") : "目标已关闭");
    return `<li><details><summary>${i+1}. ${esc(body)}</summary>${mono(detail)}</details></li>`;
  }).join("");
  return `<article><h3>${title} · ${done?"已证":"还没有证明"}</h3><p class="hint">
    ${events.length} 格，${failures} 次尝试报错${screened?"，检查 "+visits+" 个模式节点":""}${planning?"，规划访问 "+planning+" 次":""}</p>
    ${done ? `<details><summary>查看已验证的证明</summary><pre><code>${esc(proof)}</code></pre></details>` : ""}
    <ol class="arenaEvents" tabindex="0" aria-label="${title}步骤">${selected}</ol></article>`;
}
function arenaExample() {
  const {group,id}=benchState, study=data.arena;
  const item=study.cases.find(x=>x.id===id);
  const trace=key=>study[key].examples[group].find(x=>x.id===id);
  return `<div class="statement">${mono(item.goal)}</div>
    <p class="hint">点开检索行看当时的目标，点开尝试看报错或剩余目标。上面的预算也控制两列可见的步骤。</p>
    <div class="exampleGrid">
      ${arenaTrace(trace("raw"),"原搜索",item,false)}
      ${arenaTrace(trace("filtered"),"先筛结构",item,true)}
    </div>`;
}
const edgeLimits = [36,39,40,41,42];
function boundaryScreen() {
  const {level,hard,groups}=data.arena.boundary;
  return `<section class="arenaExample edgeCase">
    <p class="edgeLabel">追加复测 / 16 题</p>
    <h2>抽样全过，换一棵树呢？</h2>
    <p>把 8 个内部节点的 ${number(level.count)} 种形状逐一算一遍，长模板排在前面的策略有 ${hard.length} 种需要 14 次调用。
    原来的抽样恰好全都错过了。每种各出一道水量题和回文题，仍给搜索器同一套 28 条模板。</p>
    <div class="edgeControls"><h3>只调整追加题的预算</h3>
      ${tabs("edge",edgeLimits.map(n=>[n,n+" 格"]),benchState.edge,"追加题的预算")}</div>
    <div id="edgeScore" aria-live="polite"></div>
    <p>水量题 19853 有 9 个单步操作，按顺序分成四段 A、B、C、D。前三段各有两步，最后一段有三步。
    固定顺序先把 A、B、C、D 之间的三次串联合在一起，四段内部还要各处理一次。
    自底向上先看每一段能否和外面的串联合并，只需四次组合。两边还各付 9 次单步调用。</p>
    <details class="edgeReplay"><summary>展开水量题 19853 的两份搜索记录</summary>
      <div class="statement">${mono(data.arena.boundary.item.goal)}</div>
      <div id="edgeTrace" class="exampleGrid"></div></details>
    <details class="edgeReplay"><summary>查看 8 种形状与调用数</summary>
      <p class="hint">s 是串联，x 是单步操作。前缀串按“根、左、右”阅读。最少调用只在指定的模板语法中计算。</p>
      <div class="scroll"><table class="arenaCounts"><thead><tr><th>题号和前缀串</th><th>固定</th><th>自底向上</th><th>最少</th></tr></thead>
      <tbody>${hard.map(row=>`<tr><th scope="row">${row.index} ${mono(row.word)}</th>
        <td>${row.fixed}</td><td>${row.upward}</td><td>${row.minimum}</td></tr>`).join("")}</tbody></table></div>
    </details>
    <p><strong>多解题也有代价。</strong>同样给 40 格，原先 256 题的总花费从 ${number(groups.fixed.original.spent)} 格升到 ${number(groups.upward.original.spent)} 格。
    合并追加题后，从 ${number(groups.fixed.both.spent)} 格升到 ${number(groups.upward.both.spent)} 格，还要额外遍历 ${number(groups.upward.planning)} 个规划节点。
    单看所有八节点形状的模型调用数，自底向上在 ${number(level.totals.better)} 种上更省，在 ${number(level.totals.worse)} 种上更多。</p>
    <p class="hint">Lean 证明了在这套树语法里，无论怎样固定排列模板，总有一种八节点形状会花至少 14 次调用。允许因树而变，完整库可以保证至多 13 次。
    每次调用恰好花 3 格这一点只在复测的 272 题逐步核对。</p>
    </section>`;
}
function drawBoundary() {
  const {example,groups,item}=data.arena.boundary, budget=benchState.edge;
  const sides=[["fixed","固定顺序"],["upward","自底向上"]];
  const totals=sides.map(([key,label])=>{
    const values=groups[key].extra, n=values.filter(c=>c<=budget).length;
    const spent=values.reduce((s,c)=>s+Math.min(c,budget),0);
    return `<article><h3>${label}</h3><strong>${n} / ${values.length} 题</strong> · 共 ${spent} 格
      <div class="arenaBar ${key==="upward"?"filtered":"raw"}"><span style="width:${100*n/values.length}%"></span></div></article>`;
  });
  document.getElementById("edgeScore").innerHTML=`<div class="exampleGrid">${totals.join("")}</div>
    <p class="hint">每题上限 ${budget} 格。固定顺序实跑了 40、41、42 格，自底向上实跑了 40 格，全部在第 39 格或之前完成。其他档位按完整轨迹截取，失败也计费。</p>`;
  document.getElementById("edgeTrace").innerHTML=sides.map(([key,label])=>
    arenaTrace(example[key],label,item,true,budget)).join("");
  main.querySelectorAll('[data-key="edge"]').forEach(b=>
    b.setAttribute("aria-pressed",String(Number(b.dataset.value)===budget)));
}
const planSets=[["both","合计 272 题"],["original","原 256 题"],["extra","追加 16 题"]];
function planScreen() {
  return `<section class="arenaExample edgeCase">
    <p class="edgeLabel">最少调用 / 两套目录</p><h2>要保证最多 13 次，最少需要几条模板？</h2>
    <p><strong>三条就够，两条办不到。</strong>保留原来的循环和串联规则，只加三种串联方式。
    一种把左边的两步包进来，一种包进右边的两步，第三种两边一起包。循环照旧单独处理。</p>
    <p>这个结论限定在每条新增模板含两个或三个内部节点、目标至多有八个内部节点的语法中。
    Lean 同时证明了最少模板数和最坏调用数。每条模板只用基本规则单独建立时，三条总共花 7 次调用，全部 28 条花 78 次。
    如果第三条能用第一条来建，三条合计只需 6 次。</p>
    <div class="edgeControls"><h3>每题固定 40 格</h3>${tabs("sample",planSets,benchState.sample,"对照题目")}</div>
    <div id="planCounts" aria-live="polite"></div>
    <p class="hint">两边都在每次检索时重新规划，优先选择能使整棵子树调用最少的规则。
    模式访问是结构筛选触及的节点数。候选计价按每次输入规划器的内部节点数乘以该组规则总数计算。
    这些额外工作没有折算成格数或耗时。</p>
    <p>在项目目录试试 <code>python3 compose.py --library trio --certificate</code>。
    换成 <code>all</code> 再跑一次。增加模板不会让最短推导变长，但寻找它也有成本。</p></section>`;
}
function drawPlan() {
  const set=benchState.sample;
  const rows=[["trio","三条串联"],["all","全部 28 条"]].map(([key,label])=>{
    const r=data.arena.planned[key][set];
    return `<tr><th scope="row">${label}</th><td>${r.count}</td><td>${r.max}</td><td>${number(r.calls)}</td>
      <td>${number(r.cost)}</td><td>${number(r.visits)}</td><td>${number(r.prices)}</td></tr>`;
  });
  document.getElementById("planCounts").innerHTML=`<div class="scroll"><table class="arenaCounts planTable">
    <thead><tr><th>目录</th><th>通过</th><th>单题最多调用</th><th>总调用</th><th>总格数</th><th>模式访问</th>
    <th>候选计价</th></tr></thead><tbody>${rows.join("")}</tbody></table></div>`;
  main.querySelectorAll('[data-key="sample"]').forEach(b=>
    b.setAttribute("aria-pressed",String(b.dataset.value===set)));
}
function arenaEvidence() {
  const study=data.arena;
  const trials=[
    ["A","原库","raw","base"], ["B","历史优先","raw","early"],
    ["C","历史优先，先筛","filtered","early"],["D","全部长模板优先，先筛","filtered","largeFirst"]
  ];
  const timings=trials.map(([arm,name,engine,g])=>{
    const t=study.timing[arm], scores=study[engine].stats[g].long;
    const ms=v=>(v/1e6).toFixed(2);
    return `<tr><th>${name}</th><td>${number(scores.cost)}</td><td>${ms(t.searchNS.median)}</td>
      <td>${ms(t.auditNS.median)}</td><td>${ms(t.totalNS.median)}</td></tr>`;
  });
  const breakdown=catalogs.map(([g,label])=>{
    const a=study.raw.stats[g].short, b=study.filtered.stats[g].long;
    return `<tr><th>${label}</th><td>${a.found}</td><td>${a.tried}</td><td>${a.used}</td>
      <td>${number(b.visits)}</td></tr>`;
  });
  return `<article class="method"><h2>为什么要先看结构</h2><div>
    <p>看“上批优胜的两条”里的回文列表 162，原搜索第 12 格把一次操作拆成两次。给回文的两端各加一个 0，结果还是回文。可是先给 [1] 的右侧加 0 得到 [1, 0]，单独这一步无法保持回文。</p>
    <p>筛选器只比较定理与当前目标里的循环、串联以及可填入操作的位置。它让搜索器先跳过这种需要拆开具体操作的引理。这个想法来自前面的失败轨迹，使用相同题目复测。对其他问题，提前排除也可能错过有用的证明。</p></div>
    <h2>核对两个实测预算</h2><div>
    <p>前三列按原搜索 40 格时涉及任意新模板的题数统计。最后一列单列筛选组在 96 格时访问的模式节点总量。</p>
    <div class="scroll"><table class="arenaCounts"><thead><tr><th>目录</th><th>召回</th><th>尝试</th><th>引用</th>
      <th>节点访问</th></tr></thead><tbody>${breakdown.join("")}</tbody></table></div>
    <p>同样给 96 格，原库和历史库优先组在原搜索里都解完了。前者累计花 ${number(study.raw.stats.base.long.cost)} 格，后者花 ${number(study.raw.stats.early.long.cost)} 格。把目录做大，也会增加查找和试错的成本。</p>
    </div><h2>机器也省事了吗？</h2><div>
    <p>每题上限 96 格。以下四组都通过了 256 题，轮换顺序跑了 8 轮。表中时间是整批毫秒数的中位数。合计时间先在每轮相加，再取中位数。</p>
    <div class="scroll"><table class="arenaCounts"><thead><tr><th>目录</th><th>格数</th>
      <th>搜索</th><th>检查</th><th>合计</th></tr></thead><tbody>${timings.join("")}</tbody></table></div>
    <p>搜索时间包含检索、筛选和尝试。检查时间包含内核检查与依赖审计。没有计入进程启动、导入和建库。各组的定理调用、格数和时间是不同指标。</p>
    <p>全部模板按长的在前排列，先筛结构，实际证明共调用定理 2,540 次。再按整棵树挑选组合，114 题还可以各少调用一次。最少调用数并不等于找到证明所需的时间。</p>
    <a href="#forge" class="go">返回引理提取实验 ${arrow}</a></div></article>`;
}
function drawArena() {
  const slider=document.getElementById("arenaBudget");
  slider.value=benchState.budget;
  slider.style.setProperty("--fill",(100*benchState.budget/96)+"%");
  document.getElementById("arenaNumber").textContent=benchState.budget+" 格";
  document.getElementById("arenaScores").innerHTML=arenaBars();
  document.getElementById("arenaCompare").innerHTML=arenaExample();
  drawBoundary();
  drawPlan();
}
function updateArena(key,value) {
  if (key==="sample") {
    if (planSets.some(([k])=>k===value)) benchState.sample=value;
    return drawPlan();
  }
  if (key==="edge") {
    if (edgeLimits.includes(Number(value))) benchState.edge=Number(value);
    return drawBoundary();
  }
  if (key==="allowance") benchState.budget=Math.max(0,Math.min(96,Number(value)));
  if (key==="arenaGroup") benchState.group=value;
  if (key==="arenaId") benchState.id=value;
  drawArena();
}
