"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {explainBranch} = require("../archive/exhibits/docs/branch.js");

const source = fs.readFileSync(path.join(__dirname, "../archive/exhibits/docs/branch-demo.js"), "utf8");
const records = JSON.parse(source.split("const branchExample = ")[1].trim().slice(0,-1));
const page = fs.readFileSync(path.join(__dirname, "../archive/exhibits/docs/search.html"), "utf8");
const inputs = Array.from(page.matchAll(/name="edge" value="(\d+)"/g), m => Number(m[1]));
assert.deepEqual(inputs, [0,1,2,3]);
assert.deepEqual(records.map(r => r.index), inputs);
const cases = records.map(r => explainBranch(r, false));
assert.deepEqual(cases.map(c => c.source), ["Edge.stay","Edge.first","dataHole","anotherStep"]);
assert.deepEqual(cases.map(c => c.middle), ["a","b","b","b"]);
assert.deepEqual(cases.map(c => c.solved), [false,true,false,false]);
assert.deepEqual(cases.map(c => c.leftReady), [true,true,false,false]);
assert.deepEqual(cases.map(c => c.rightReady), [false,true,true,false]);
assert.deepEqual(records[1].trace.slice(-2), ["Search.Carried.1","@0"]);
assert.equal(records[3].pending, 1);
for (const r of records) {
  const short = explainBranch(r,true);
  assert.equal(short.solved,false);
  assert.equal(short.rightReady,false);
  assert.equal(short.probes,1);
  assert.equal(cases[r.index].probes,2);
}
console.log("[完成] 分叉练习四条候选、两种限额及中间点");
