"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const {readCase} = require("../archive/exhibits/docs/cases.js");
const names = ["Part.to_ofOption", "levenshtein_nil_cons", "suffixLevenshtein_nil'",
               "List.destutter_is_chain'", "List.nthLe_tail"];
const arms = ["parent", "local", "reuse"];
const read = p => fs.readFileSync(path.join(__dirname, "..", p));
const load = key => JSON.parse(zlib.gunzipSync(read("evidence/search/" + key + ".json.gz")));
const cohorts = ["evaluation","development"];
const groups = Object.fromEntries(cohorts.map(k => [k,load("cases-" + k)]));
const rows = Object.values(groups).flat();
const variants = [...load("pivot-evaluation"), ...load("pivot-development")];

function coverage(key) {
  const scores = {both:0, ordinary:0, missing:0, neither:0, pairs:0, outside:0};
  const active = groups[key].filter(r => r.children);
  const audit = load("case-fit-" + key);
  assert.equal(audit.length, active.length);
  audit.forEach((r,i) => {
    const source = active[i];
    assert.equal(r.name, source.name);
    assert.equal(r.children.length, source.children.length);
    r.children.forEach((child,j) => {
      assert.equal(child.ctor, source.children[j].ctor);
      const local = source.local.parts[j].status === "solved";
      const direct = child.pairs.some(p => p.status === "solved");
      scores[local ? (direct ? "both" : "ordinary") : (direct ? "missing" : "neither")]++;
      scores.pairs += child.pairs.length;
      scores.outside += child.pairs.filter(p => p.status === "outside").length;
    });
  });
  return scores;
}
const overlap = Object.fromEntries(cohorts.map(k => [k,coverage(k)]));

function project(row, last) {
  const view = {family:row.pivots.at(last ? -1 : 0).family, ctors:row.children.map(c => c.ctor)};
  for (const a of arms) {
    const {probes,status,parts} = row[a];
    view[a] = {probes,status, parts:parts.map(p => ({
      status:p.status,probes:p.probes,budget:p.budget,used:p.used || [],trace:p.trace || []
    }))};
  }
  return view;
}
const data = names.map(name => {
  const row = rows.find(r => r.name === name);
  const alt = variants.find(r => r.name === name);
  assert.notEqual(row.base.status, "solved");
  assert.equal(Boolean(alt), row.pivots.length > 1);
  return {name, fresh:row.round === 5, base:row.base.probes, before:row.prefix.probes,
          first:project(row,false), last:alt ? project(alt,true) : null};
});
const source = "const caseData = [\n" + data.map(r => "  " + JSON.stringify(r)).join(",\n") + "\n];\n" +
  "const caseCoverage = " + JSON.stringify(overlap) + ";\n";
if (process.argv[2] === "--data") {
  process.stdout.write(source);
} else {
  assert.equal(read("archive/exhibits/docs/cases-data.js").toString(), source);
  assert.deepEqual(overlap.evaluation, {both:7,ordinary:3,missing:0,neither:144,pairs:39424,outside:0});
  assert.deepEqual(overlap.development, {both:58,ordinary:20,missing:0,neither:555,pairs:82678,outside:1});
  for (const [i,row] of data.entries()) {
    for (const a of arms) for (const pos of ["first","last"]) {
      const v = readCase(row,i,a,pos);
      assert.equal(v.solved, i < 3);
      assert.equal(row.fresh, i < 3);
      assert.equal(v.parts.length, 2);
      assert.ok(v.parts.every(p => p.label && p.probes <= p.budget));
      assert.equal(v.cost, row.before + 1 + v.parts[0].probes + v.parts[1].probes);
      assert.equal(v.parts[0].budget + v.parts[1].budget, 255 - row.before);
      if (i < 3) {
        assert.equal(v.cost, 67);
        assert.ok(v.parts.every(p => p.why === "Eq.refl"));
      }
    }
  }
  const empty = readCase(data[3],3,"reuse","first");
  const original = readCase(data[3],3,"parent","first");
  const queried = readCase(data[3],3,"local","first");
  assert.deepEqual([original.cost,queried.cost,empty.cost], [98,100,99]);
  assert.deepEqual([original.parts[1].probes,queried.parts[1].probes,empty.parts[1].probes], [31,33,33]);
  assert.match(original.reason, /按小题重新查原库/);
  assert.match(queried.reason, /旧笔记/);
  assert.match(empty.reason, /100 次降到 99 次/);
  assert.equal(empty.parts[0].probes, 1);
  assert.match(empty.parts[0].why, /List\.chain'_nil/);
  assert.equal(empty.parts[1].success, false);
  assert.deepEqual(readCase(data[4],4,"local","first").parts.map(p => p.success), [false,false]);
  assert.deepEqual(readCase(data[4],4,"local","last").parts.map(p => p.success), [false,true]);
  console.log("[完成] 分类讨论的五道例题、三组检索和变量切换");
}
