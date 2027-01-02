// 只测试字符串生成器和页面状态机，布局和真实浏览器渲染另行检查。
const assert = require("node:assert/strict");
const fs = require("node:fs");
const vm = require("node:vm");
const html = fs.readFileSync(__dirname + "/../archive/exhibits/index.html","utf8");
const scripts = Array.from(html.matchAll(/<script([^>]*)>([\s\S]*?)<\/script>/g));
assert.equal(scripts.length,2);
assert.ok(!html.includes("http://") && !html.includes("https://"));
const fields = {};
let lastTarget;
function field(key) {
  if (!fields[key]) fields[key] = {
    style:{setProperty(){}}, addEventListener(){}, querySelectorAll(){return [];},
    querySelector(){return {parentElement:{clientHeight:0}, offsetTop:0};},
    focus(){lastTarget=key;},
  };
  return fields[key];
}
field("snapshot").textContent = scripts[0][2];
const env = vm.createContext({
  document:{getElementById:field, querySelectorAll:()=>[], querySelector:field},
  location:{hash:"#lab"}, window:{addEventListener(){}, scrollTo(){}}, history:{replaceState(){}}
});
const run = code => vm.runInContext(code,env);
run(scripts[1][2]);
function route(hash) {
  env.location.hash=hash;
  run("navigate()");
  assert.doesNotMatch(fields.main.innerHTML, /undefined|NaN|\\u003c/);
  return fields.main.innerHTML;
}
for (const cut of ["C","noChain","noRepeat"]) {
  run('state.depth=0;state.cut="'+cut+'"');
  route("#lab");
  assert.equal(fields.matrix.innerHTML.match(/class="tile /g).length,36);
}
for (const depth of [1,2]) {
  run("state.cut='C';state.depth="+depth);
  route("#lab");
  assert.match(fields.main.innerHTML,/data-key="cut" disabled/);
}
const data = JSON.parse(scripts[0][2]);
for (const [g, rows] of Object.entries(data.results)) {
  for (const row of rows) {
    route("#trace/"+row.id+"/"+g);
    run("update('budget',1)");
    assert.doesNotMatch(fields.pair.innerHTML,/theorem proof_/);
    run("update('budget',64)");
    assert.equal(fields.tracePane.innerHTML.match(/class="event /g).length,row.events.length);
    for (let i=0; i<row.events.length; i++) {
      run("state.index="+i+"; drawStep()");
      assert.ok(fields.tracePane.innerHTML.includes("第 "+(i+1)+" 格"));
      assert.doesNotMatch(fields.tracePane.innerHTML,/undefined|NaN/);
    }
  }
}
for (const name of Object.keys(data.audits)) {
  assert.ok(route("#library/"+name).includes(name));
}
run("state.budget=12;state.other='noChain'");
route("#library/Garden.repeat_ok");
assert.ok(fields.usage.innerHTML.includes("#trace/list_loop/C/noRepeat/12"));
route("#trace/list_loop/C/noRepeat/12");
assert.equal(run("state.other"),"noRepeat");
assert.ok(fields.pair.innerHTML.includes("未解决"));
run("update('budget',1)");
assert.ok(route("#library/Garden.mirror_ok").includes("#trace/list_loop/C/B/64"));
assert.ok(route("#method").includes("#trace/repair/C/B/64"));
route("#trace/repair/C/B/64");
assert.equal(run("state.budget"),64);
assert.ok(fields.tracePane.innerHTML.includes("回退"));
assert.match(route("#method"),/2925/);
for (const key of ["searchNS","auditNS","searchHB","steps","tries"]) {
  const plot=run("state.metric='"+key+"'; metricPlot()");
  assert.doesNotMatch(plot,/undefined|NaN/);
  assert.equal(plot.match(/class="barRow"/g).length,3);
}
route("#trace/repair/C");
run("state.index=3; update('step',2,{closest:()=>true, dataset:{direction:'1'}})");
assert.equal(lastTarget,".pager button:nth-child(1)");
assert.match(fields.tracePane.innerHTML,/data-direction="1"/);
assert.match(fields.tracePane.innerHTML,/data-direction="2"/);
field(".pager button:nth-child(1)").disabled=true;
run("state.index=1; update('step',0,{closest:()=>true, dataset:{direction:'1'}})");
assert.equal(lastTarget,".pager button:not(:disabled)");
field(".pager button:nth-child(2)").disabled=true;
run("state.index=21; update('step',22,{closest:()=>true, dataset:{direction:'2'}})");
assert.equal(lastTarget,".pager button:not(:disabled)");
route("#transfer");
for (const [mode, rows] of Object.entries(data.transfer.trials)) {
  run("update('rewrite','"+mode+"')");
  for (const row of rows) {
    run("update('transferId','"+row.id+"')");
    const view=fields.transferResult.innerHTML;
    assert.doesNotMatch(view,/undefined|NaN/);
    assert.equal(view.includes("theorem transfer_"), !!row.record.final);
    if (row.record.final) assert.ok(view.includes(row.goal));
  }
}
console.log("[完成] 迁移实验 60 种结果、成功证明与原目标");
console.log("[完成] 单文件数据、11 组轨迹、14 条声明、5 个指标与翻页状态");
assert.match(route("#forge"),/旧证明/);
assert.ok(fields.main.innerHTML.includes("按调用数比较"));
assert.ok(fields.main.innerHTML.includes("调用数最少之一"));
function setForge(key,value) {
  run("update('"+key+"','"+value+"',{dataset:{value:'"+value+"'}})");
  for (const p of ["treePanel","catalogPanel"]) assert.doesNotMatch(fields[p].innerHTML,/undefined|NaN/);
}
assert.match(fields.catalogPanel.innerHTML,/21,472/);
assert.match(fields.catalogPanel.innerHTML,/101<\/strong> \/ 132/);
setForge("preset","first");
assert.match(fields.catalogPanel.innerHTML,/33,194/);
setForge("scope","matched");
assert.equal(run("availablePairs().length"),18);
setForge("preset","history");
assert.match(fields.catalogPanel.innerHTML,/9<\/strong> \/ 18/);
setForge("scope","all");
setForge("preset","last");
assert.match(fields.catalogPanel.innerHTML,/8,716/);
for (const size of [4,5,6,7]) {
  setForge("size",size);
  setForge("ordinal",0);
  assert.equal(run("forgeState.index"),0);
  setForge("ordinal",1e6);
  assert.equal(run("forgeState.index"),run("planner.words(forgeState.size).length-1"));
  setForge("offset",-1);
  setForge("domain","parity");
  assert.match(fields.treePanel.innerHTML,/fresh_parity_/);
  setForge("chooseTree","none");
  assert.match(fields.treePanel.innerHTML,/保留原证明/);
  setForge("chooseTree","max");
  assert.match(fields.treePanel.innerHTML,/本题节省/);
}
setForge("rule0","rsxx");
setForge("rule1","srxrx");
setForge("domain","stats");
assert.match(fields.treePanel.innerHTML,/fresh_stats_/);
assert.match(fields.catalogPanel.innerHTML,/21,472/);
console.log("[完成] 提取库、对照组、选择器和形状范围");
for (const [metric, rank, saved, matchedRank, best, narrowBest] of [
  ["calls",101,"21,472",9,"33,194","23,200"],
  ["bytes",42,"143,562",9,"161,904","154,880"],
  ["nodes",87,"628,620",4,"981,930","673,024"]
]) {
  for (const scope of ["all","matched"]) {
    setForge("preset","history");
    setForge("scope",scope);
    setForge("score",metric);
    const current = scope==="all" ? rank : matchedRank;
    assert.ok(fields.catalogPanel.innerHTML.includes("<strong>"+current+"</strong> /"));
    assert.ok(fields.catalogPanel.innerHTML.includes("<strong>"+saved+"</strong>"));
    const rows=run("availablePairs()");
    assert.ok(rows.every((v,i)=>v.saved>0 && (i===0 || rows[i-1].saved>=v.saved)));
    setForge("preset","first");
    assert.ok(fields.catalogPanel.innerHTML.includes("<strong>"+(scope==="all" ? best : narrowBest)+"</strong>"));
  }
}
// 从大范围的最优组合切换时，必须显示受限集合中真实存在的条目及其当前计量。
setForge("scope","all");
setForge("preset","first");
setForge("scope","matched");
assert.ok(fields.catalogPanel.innerHTML.includes("<strong>628,620</strong>"));
assert.match(fields.treePanel.innerHTML,/Lean 重放已通过/);
console.log("[完成] 3 种计量、2 个比较范围及越界组合回退");
assert.match(route("#arena"),/搜得到/);
assert.match(fields.main.innerHTML,/41,586/);
assert.match(fields.main.innerHTML,/8,260/);
assert.match(fields.main.innerHTML,/11,336/);
for (const [limit,fixed,upward,spent] of [[36,0,4,576],[39,0,16,612],[40,0,16,612],[41,0,16,612],[42,16,16,612]]) {
  run("update('edge',"+limit+")");
  const info=fields.edgeScore.innerHTML, trace=fields.edgeTrace.innerHTML;
  assert.doesNotMatch(info+trace,/undefined|NaN/);
  assert.ok(info.includes("<strong>"+fixed+" / 16 题</strong> · 共 "+limit*16+" 格"));
  assert.ok(info.includes("<strong>"+upward+" / 16 题</strong> · 共 "+spent+" 格"));
  assert.equal((trace.match(/theorem proof_tank_19853/g)||[]).length,Number(limit>=39)+Number(limit>=42));
  assert.equal((trace.match(/<li>/g)||[]).length,limit+Math.min(39,limit));
  assert.equal(run("benchState.budget"),40);
  assert.ok(trace.includes("规划访问"));
}
run("update('edge',40)");
for (const [set,a,b] of [["original","9,336","7,278"],["extra","612","600"],["both","9,948","7,878"]]) {
  run("update('sample','"+set+"')");
  const result=fields.planCounts.innerHTML;
  assert.doesNotMatch(result,/undefined|NaN/);
  assert.ok(result.includes("<td>"+a+"</td>") && result.includes("<td>"+b+"</td>"));
  assert.equal(run("benchState.edge"),40);
}
assert.match(fields.planCounts.innerHTML,/29,900/);
assert.match(fields.planCounts.innerHTML,/120,660/);
console.log("[完成] 追加 16 题的五档成本、独立预算与边界证明可见性");
for (const item of Object.values(data.arena.timing)) {
  assert.ok(fields.main.innerHTML.includes((item.totalNS.median/1e6).toFixed(2)));
}
const selected=data.arena.raw.examples.prior.find(row=>row.id==="pal_162");
assert.equal(selected.events[11].step,"apply Garden.packed_ssxxx");
assert.match(selected.events[11].after[0],/append/);
assert.match(selected.events[11].after[1],/List.cons 0/);
assert.equal(selected.events.length,56);
assert.equal(data.arena.filtered.examples.prior.find(row=>row.id==="pal_162").events.length,36);
assert.match(fields.arenaCompare.innerHTML,/pal_162|Preserves palindrome/);
for (const [group] of run("catalogs")) {
  const a = data.arena.raw;
  const b = data.arena.filtered;
  for (let n = 0; n <= 96; n++) {
    const point = run("pairedScore(data.arena.raw.compact."+group+",data.arena.filtered.compact."+group+","+n+")");
    assert.equal(point.left,a.stats[group].curve[n]);
    assert.equal(point.right,b.stats[group].curve[n]);
    assert.equal(point.gain-point.loss,point.right-point.left);
    const k = n===40 ? "short" : n===96 ? "long" : null;
    if (k) {
      assert.equal(point.gain,data.arena.effects[group][k].gain.length);
      assert.equal(point.loss,data.arena.effects[group][k].loss.length);
    }
  }
  run("update('arenaGroup','"+group+"')");
  for (const task of data.arena.cases) {
    run("update('arenaId','"+task.id+"')");
    for (const n of [0,39,40,96]) {
      run("update('allowance',"+n+")");
      const text=fields.arenaCompare.innerHTML;
      assert.doesNotMatch(text,/undefined|NaN/);
      assert.doesNotMatch(fields.arenaScores.innerHTML,/undefined|NaN/);
      const expected=[a,b].map(v=>v.examples[group].find(x=>x.id===task.id));
      assert.equal((text.match(/theorem proof_/g)||[]).length,expected.filter(r=>r.audit && r.events.length<=n).length);
      assert.equal((text.match(/<li>/g)||[]).length,expected.reduce((v,r)=>v+Math.min(n,r.events.length),0));
    }
  }
}
route("#lab");
assert.equal(fields.matrix.innerHTML.match(/class="tile /g).length,36);
console.log("[完成] 第四轮 6 组双列、97 档预算及所有配对样例的证明可见性");
