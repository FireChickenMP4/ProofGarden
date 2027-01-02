"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const {selectSet, compareAt, intervals, xCoord, atX, picture} = require("../archive/exhibits/docs/search.js");

const page = fs.readFileSync(path.join(__dirname, "../archive/exhibits/docs/search-data.js"), "utf8");
const data = JSON.parse(page.split("const searchData = ")[1].trim().slice(0,-1));
assert.deepEqual(data.arms, ["base","support","frequency","supportLast","frequencyLast","prefix"]);
assert.equal(Object.keys(data.sets).length,6);
const extra = fs.readFileSync(path.join(__dirname, "../archive/exhibits/docs/premises-data.js"), "utf8");
Object.assign(data.sets, JSON.parse(extra.split("const premiseSets = ")[1].trim().slice(0,-1)));
assert.equal(Object.keys(data.sets).length,20);
const layer = JSON.parse(fs.readFileSync(path.join(__dirname, "../Search/layer.json"), "utf8"));
const omit = new Set(layer.overlap.map(([name])=>name));
for (let i = 1; i <= 1024; i++) assert.equal(atX(xCoord(i)), i);

for (const [key, set] of Object.entries(data.sets)) {
  const file = path.join(__dirname, "../evidence/search", key.replace(/-unique$/, "-layer")+".json.gz");
  const rows = JSON.parse(zlib.gunzipSync(fs.readFileSync(file)).toString("utf8"))
    .filter(r=>!key.endsWith("-unique") || !omit.has(r.name));
  assert.equal(set.total,rows.length);
  assert.equal(set.direct,rows.filter(r=>r.base.status==="solved" && r.base.wave===0).length);
  const hits = new Map(set.hits.map(r=>[r.name, r]));
  assert.equal(hits.size,set.hits.length);
  set.labels = data.arms;
  for (const r of rows) {
    const time = arm => r[arm].status === "solved" ? r[arm].stats.probes : null;
    const ordered = data.arms.slice(0,5).map(time);
    const used = data.arms.slice(0,5).filter(a=>r[a].helpers?.length);
    if (!ordered.some(Boolean)) {
      assert(!hits.has(r.name));
      continue;
    }
    const head = Math.min(r.base.stats.probes,64);
    const first = time("base") === head;
    const second = !first && time("support") !== null && time("support") <= 1024-head;
    ordered.push(first ? head : second ? head+time("support") : null);
    if (second && r.support.helpers.length) used.push("prefix");
    assert.deepEqual(hits.get(r.name),{name:r.name,times:ordered,used});
  }
  for (let arm = 1; arm < data.arms.length; arm++) {
    const {gain,loss} = intervals(set.hits,arm);
    if (key.endsWith("-layer") && arm < 5) {
      assert.equal(Math.max(...gain),0);
      assert(set.hits.every(r=>!r.used.length));
    }
    for (let n = 1; n <= 1024; n++) {
      const r = compareAt(set,arm,n);
      assert.equal(r.gained, gain[n]);
      assert.equal(r.lost, loss[n]);
      assert.equal(r.base-r.added, r.lost-r.gained);
      if (arm === 5 && n <= 64) assert.equal(r.lost+r.gained,0);
    }
    for (const n of [1,64,256,648,1024]) {
      assert.doesNotMatch(picture(set.hits,arm,n),/NaN|Infinity|undefined/);
    }
  }
}
const v = (k,b) => compareAt(data.sets[k],1,b);
assert.equal(v("reducible-mathlib",256).lost,10);
assert.equal(v("default-pilot",647).gained,0);
assert.equal(v("default-pilot",648).gained,1);
assert.equal(v("default-pilot",648).lost,1);
assert.equal(v("default-pilot",665).lost,0);
assert.equal(v("default-confirm",1024).both,414);
const mixed = v("default-mathlib",256);
assert.deepEqual([mixed.gained, mixed.lost, mixed.both],[3,11,265]);
assert.deepEqual(v("default-mathlib",1024).rows.filter(x=>x.delta).map(x=>x.name), ["Set.mem_singleton_of_eq"]);
const protectedHits = compareAt(data.sets["default-mathlib"],5,256);
assert.deepEqual([protectedHits.added,protectedHits.gained,protectedHits.lost],[276,0,0]);
for (const mode of ["reducible","default"]) {
  for (const corpus of ["pilot","confirm","mathlib","layer","unique"]) {
    const pair = selectSet(data,mode,corpus,"compare");
    const before = selectSet(data,mode,corpus,"screened"), after = selectSet(data,mode,corpus,"open");
    assert.equal(pair.total,before.total);
    assert.equal(pair.total,after.total);
    const {gain,loss} = intervals(pair.hits,1);
    for (const n of [1,2,16,64,256,1024]) {
      const names = s => new Set(s.hits.filter(r=>r.times[0] && r.times[0]<=n).map(r=>r.name));
      const a = names(before), b = names(after);
      const info = compareAt(pair,1,n);
      assert.deepEqual([info.base, info.added],[a.size,b.size]);
      assert.deepEqual([gain[n],loss[n]],[[...b].filter(x=>!a.has(x)).length,[...a].filter(x=>!b.has(x)).length]);
    }
  }
}
const effect = compareAt(selectSet(data,"default","mathlib","compare"),1,256);
assert.deepEqual([effect.gained,effect.lost],[19,0]);
const tie = compareAt(selectSet(data,"default","mathlib","open"),1,1024);
assert.deepEqual([tie.base,tie.added,tie.both],[297,297,296]);
for (const [corpus,count,total] of [["layer",149,810],["unique",118,742]]) {
  const set = selectSet(data,"default",corpus,"open");
  const primary = compareAt(set,1,256);
  assert.deepEqual([primary.both,primary.gained,primary.lost,primary.used,set.total],[count,0,0,0,total]);
}
console.log("[完成] 二十组题单视图、五个对照及局部假设筛选的逐题归属与图形计算一致");
