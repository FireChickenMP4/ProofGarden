"use strict";

// 两个基线各自可能漏题。先按定理名取并集，再用相同的预算截断两条轨迹。
function selectSet(data, mode, corpus, policy) {
  const key = mode+"-"+corpus;
  const screened = data.sets[key] ?? data.sets["screened-"+key];
  const open = data.sets["open-"+key];
  if (policy !== "compare") return {...(policy === "open" ? open : screened), labels:data.arms};
  const pairs = new Map();
  for (const [i,set] of [screened,open].entries()) {
    for (const {name,times} of set.hits) {
      if (times[0] === null) continue;
      if (!pairs.has(name)) pairs.set(name,{name,times:[null,null],used:[]});
      pairs.get(name).times[i] = times[0];
    }
  }
  return {total:screened.total, hits:[...pairs.values()], labels:["screened","open"]};
}

function compareAt(set, arm, limit) {
  let base = 0, added = 0, both = 0, used = 0;
  const rows = set.hits.map(r => {
    const a = r.times[0], b = r.times[arm];
    const oldHit = a !== null && a <= limit;
    const newHit = b !== null && b <= limit;
    if (oldHit) base++;
    if (newHit) added++;
    if (newHit && oldHit) both++;
    if (newHit && r.used.includes(set.labels[arm])) used++;
    return { name:r.name, a, b, oldHit, newHit, delta:Number(newHit)-Number(oldHit) };
  });
  return { base, added, both, gained:added-both, lost:base-both, used, rows };
}

// 首次成功后会立即停止。相同预算下只有落在两个首次成功点之间的题会改变归属。
function intervals(hits, arm) {
  const gain = Array(1026).fill(0), loss = Array(1026).fill(0);
  for (const item of hits) {
    const a = item.times[0] ?? 1025, b = item.times[arm] ?? 1025;
    if (a === b) continue;
    const series = b < a ? gain : loss;
    series[Math.min(a,b)]++;
    series[Math.max(a,b)]--;
  }
  for (let i = 1; i <= 1025; ++i) {
    gain[i] += gain[i-1];
    loss[i] += loss[i-1];
  }
  return {gain, loss};
}

const xCoord = n => 64 + 54 * Math.log2(n);
const atX = x => Math.min(1024, Math.max(1, Math.round(2 ** ((x-64)/54))));

function picture(hits, arm, limit) {
  const {gain, loss} = intervals(hits, arm);
  const upper = Math.max(...gain), lower = Math.max(...loss);
  const scale = 164 / Math.max(1, upper + lower);
  const y = upper + lower === 0 ? 122 : 40 + upper * scale;
  const line = (x1,y1,x2,y2,stroke) =>
    '<line x1="'+x1+'" x2="'+x2+'" y1="'+y1+'" y2="'+y2+'" stroke="'+stroke+'"/>';
  const label = (x,pos,v,anchor="middle") =>
    '<text x="'+x+'" y="'+pos+'" text-anchor="'+anchor+'">'+v+'</text>';
  const band = (series, sign, color) => {
    let d = "M64 "+y;
    const pos = i => y - sign*series[i]*scale;
    for (let i = 1; i <= 1024; i++) {
      if (series[i] !== series[i-1]) d += " H"+xCoord(i)+" V"+pos(i);
    }
    d += " H604";
    const cx = xCoord(limit), cy = pos(limit);
    return '<path d="'+d+" V"+y+' Z" fill="'+color+'" fill-opacity=".16"/>'+
      '<path d="'+d+'" fill="none" stroke="'+color+'" stroke-width="2.4"/>'+
      '<circle cx="'+cx+'" cy="'+cy+'" r="5.5" fill="'+color+'"/>';
  };
  let out = "";
  for (const i of [1,4,16,64,256,1024]) {
    const x = xCoord(i);
    out += line(x,30,x,225,"#ccd4ca") + label(x,252,i);
  }
  if (upper) out += line(64,40,604,40,"#c6cfc6") + label(52,46,"+"+upper,"end");
  if (lower) out += line(64,204,604,204,"#c6cfc6") + label(52,210,"-"+lower,"end");
  out += line(64,y,604,y,"#75817a");
  if (y-40 > 24 || !upper) {
    if (204-y > 24 || !lower) out += label(52,y+6,0,"end");
  }
  if (!upper && !lower) out += label(334,91,"所有预算下，两组命中的题目都相同");
  const marker = xCoord(limit);
  out += line(marker,27,marker,225,"#163332") + label(marker,20,limit);
  if (upper) out += band(gain, 1, "#006755");
  if (lower) out += band(loss, -1, "#a74820");
  return out;
}

function start(data) {
  const $ = id => document.getElementById(id);
  const fmt = x => x.toLocaleString("en-US");
  const presets = Array.from(document.querySelectorAll("[data-cost]"));
  let shown = 10;
  function table(rows) {
    const filter = $("filter").value;
    const wanted = rows.filter(r => {
      if (filter === "different") return r.delta !== 0;
      if (filter === "times") return r.a !== r.b;
      return r.a !== null || r.b !== null;
    });
    wanted.sort((a,b) => Math.abs(b.delta)-Math.abs(a.delta) ||
      Math.abs((b.a ?? 1025)-(b.b ?? 1025))-Math.abs((a.a ?? 1025)-(a.b ?? 1025)));
    $("records").replaceChildren();
    for (const r of wanted.slice(0,shown)) {
      const tr = document.createElement("tr");
      const state = r.delta > 0 ? "新增" : r.delta < 0 ? "失去" : r.oldHit ? "都解出" : "都未解";
      for (const value of [r.name, r.a === null ? "未解" : fmt(r.a),
                           r.b === null ? "未解" : fmt(r.b), state]) {
        const td = document.createElement("td");
        td.textContent = value;
        tr.append(td);
      }
      tr.lastElementChild.className = r.delta > 0 ? "gain" : r.delta < 0 ? "loss" : "";
      $("records").append(tr);
    }
    $("empty").textContent = !wanted.length ? "这一筛选下没有题目。可以换个预算或查看尝试次数的差异。" :
      "显示 "+Math.min(wanted.length,shown)+" / "+wanted.length+" 道";
    $("more").hidden = wanted.length <= shown;
  }
  function render() {
    const limit = Number($("slider").value), label = $("arm").value;
    const corpus = $("corpus").value, local = $("locals").value;
    const comparing = local === "compare";
    $("arm").disabled = comparing;
    const arm = comparing ? 1 : data.arms.indexOf(label);
    const set = selectSet(data,$("mode").value,corpus,local);
    const info = compareAt(set, arm, limit);
    const net = info.added-info.base;
    $("verdict").textContent = net === 0 ? "解出总数相同" :
      (net > 0 ? "多解 " : "少解 ")+Math.abs(net)+" 道";
    $("verdict").className = net === 0 ? "" : net > 0 ? "gain" : "loss";
    const names = comparing ? ["筛选","全试"] : ["基线","新方案"];
    $("before").textContent = names[0];
    $("after").textContent = names[1];
    $("totals").textContent = names[0]+" "+fmt(info.base)+" 道，"+names[1]+" "+fmt(info.added)+" 道";
    $("gained").textContent = "新增 "+info.gained;
    $("lost").textContent = "失去 "+info.lost;
    $("both").textContent = "两边都解出 "+info.both;
    $("policy").textContent = comparing ?
      "两组都用基线。只改变原样使用题目假设时的筛选，其他规则不变。" : label === "prefix" ?
      "事后模拟。基线最多先试 64 次。若没解出，把剩余次数交给前置覆盖组，重复尝试也计费。" :
      (label.startsWith("support") ? "选训练中出现在更多定理里的组合。" : "选训练中重复出现总次数更多的组合。")+
      (label.endsWith("Last") ? "先试原来的非直接规则，再试组合。" : "组合排在原来的非直接规则之前。");
    const source = {
      pilot:"这是开发试验集。请切换到确认集检查结论。",
      confirm:"这批题与开发试验集分开统计。",
      mathlib:"这里只统计六个固定的 Mathlib 模块。",
      layer:"按导入关系选定 47 个新模块，保留题面重合的 68 道题。",
      unique:"去掉与旧题或同批其他题类型重合的 68 道题，每种新类型只保留一个代表。"
    };
    $("reading").textContent = "在 "+fmt(set.total)+" 道题中，"+(comparing ?
      "新增表示只有全试组解出，失去表示只有筛选组解出。" :
      "新方案解出的 "+info.added+" 道里，有 "+info.used+" 道的最终证明使用了组合引理。"+
      (limit === 1024 ? "基线有 "+set.direct+" 道靠假设或自反性等直接解出。" : ""))+source[corpus];
    $("curve").innerHTML = picture(set.hits, arm, limit);
    $("curve").setAttribute("aria-label","预算 "+limit+" 次时，新增 "+info.gained+" 道，失去 "+info.lost+" 道。");
    $("explain").textContent = "数字是完整回放中首次成功的尝试序号。“未解”表示 1,024 次内没找到证明。最后一列只看当前 "+fmt(limit)+" 次的结果。";
    presets.forEach(el => el.setAttribute("aria-pressed",String(Number(el.dataset.cost)===limit)));
    table(info.rows);
  }
  function budget(n) {
    $("slider").value = String(Math.min(1024,Math.max(1,Math.round(n))));
    $("limit").value = $("slider").value;
    shown=10;
    render();
  }
  function example(mode, corpus, n, local = "screened") {
    $("corpus").value = corpus;
    $("mode").value = mode;
    $("locals").value = local;
    $("arm").value = "support";
    $("filter").value = "different";
    budget(n);
  }
  for (const id of ["corpus","mode","locals","arm","filter"]) $(id).onchange = () => {shown=10;render();};
  presets.forEach(el => el.onclick = () => budget(Number(el.dataset.cost)));
  $("limit").onchange = () => budget(Number($("limit").value) || Number($("slider").value));
  $("slider").oninput = () => budget(Number($("slider").value));
  $("curve").onclick = e => {
    const svg = $("curve"), point = svg.createSVGPoint();
    point.x = e.clientX; point.y = e.clientY;
    budget(atX(point.matrixTransform(svg.getScreenCTM().inverse()).x));
  };
  $("lossCase").onclick = () => example("reducible","mathlib",256);
  $("winCase").onclick = () => example("default","pilot",648);
  $("confirmCase").onclick = () => example("default","confirm",1024);
  $("setCase").onclick = () => example("default","mathlib",1024);
  $("localCase").onclick = () => example("default","mathlib",256,"compare");
  $("tieCase").onclick = () => example("default","mathlib",1024,"open");
  $("layerCase").onclick = () => example("default","layer",256,"open");
  $("more").onclick = () => { shown += 50; render(); };
  budget(Number($("slider").value));
}

if (typeof module !== "undefined") module.exports = {selectSet,intervals,compareAt,xCoord,atX,picture};
if (typeof document !== "undefined") start({...searchData,sets:{...searchData.sets,...premiseSets}});
