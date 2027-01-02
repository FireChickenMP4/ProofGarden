"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const {compareRepairs} = require("../archive/exhibits/docs/repair.js");
const read = file => fs.readFileSync(path.join(__dirname, "..", file));
const rows = JSON.parse(zlib.gunzipSync(read("evidence/search/repair.json.gz")));

// 同一来源的每个位置都有自己的预算。最晚成功的位置决定能否补完整组。
function threshold(arm) {
  if (!arm.sites.every(s => s.status === "solved")) return null;
  return Math.max(...arm.sites.map(s => s.probes));
}
const pairs = rows.map(r => [r.name, r.source, threshold(r.local), threshold(r.growing)])
  .sort((a, b) => (a[2] ?? Infinity) - (b[2] ?? Infinity) || (a[3] ?? Infinity) - (b[3] ?? Infinity));
const source = "const repairData = [\n" + pairs.map(r => "  " + JSON.stringify(r)).join(",\n") + "\n];\n";
if (process.argv[2] === "--data") {
  process.stdout.write(source);
  process.exit(0);
}
assert.equal(read("archive/exhibits/docs/repair-data.js").toString(), source);
assert.equal(rows.length, 44);
assert.equal(new Set(rows.map(r => r.name)).size, 33);
assert.equal(rows.reduce((n, r) => n + r.local.sites.length, 0), 48);
assert.equal(pairs.filter(r => r[2] !== null || r[3] !== null).length, 10);
const complete = (arm, cap) => arm.sites.every(s => s.status === "solved" && s.probes <= cap);
for (let cap = 1; cap <= 256; ++cap) {
  const direct = rows.map(r => [complete(r.local, cap), complete(r.growing, cap)]);
  const got = compareRepairs(pairs, cap);
  const count = (a, b) => direct.filter(([x, y]) => x === a && y === b).length;
  assert.deepEqual([got.both, got.gain, got.loss, got.neither],
    [count(true, true), count(false, true), count(true, false), count(false, false)]);
  if (got.gain) assert.equal(got.loss, 0);
}
for (const [cap, base, growing] of [[1,3,4],[2,4,4],[9,8,4],[14,8,8],[195,10,8],[247,10,9],[249,10,10],[256,10,10]]) {
  const view = compareRepairs(pairs, cap);
  assert.deepEqual([view.both + view.loss, view.both + view.gain], [base, growing]);
}
console.log("[完成] 44 组引用的逐位置记录与全部 256 个补全预算");
