"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const vm = require("node:vm");
const path = require("node:path");
const {rank, rational, decimal, boundary, longRun} = require("../archive/exhibits/docs/atlas.js");

const code = fs.readFileSync(path.join(__dirname, "../archive/exhibits/docs/atlas-data.js"), "utf8");
const data = JSON.parse(JSON.stringify(vm.runInNewContext(code + "\natlasData")));
assert.equal(data.limit, 64);
assert.equal(Object.keys(data.machines).length, 28);
assert.deepEqual(rational("0.1"), [1n, 10n]);
assert.deepEqual(rational(".000000001"), [1n, 1000000000n]);
for (const bad of ["", "-1", "1e2", "100.01", "xyz", ".1234567891"]) {
  assert.equal(rational(bad), null);
}

function weight(endpoint) {
  const [p, q = 1n] = endpoint.split("/").map(BigInt);
  return [p, q];
}
for (const mode of ["four", "ninth"]) {
  for (let n = 2; n <= data.limit; n++) {
    const phase = data.phases[mode][n];
    const after = [phase.first, ...phase.crossings.map(cut => cut.after)];
    if (mode === "four" && n >= 20) assert.deepEqual(after, [["B"], ["F"]]);
    if (mode === "ninth" && n >= 16) assert.deepEqual(after, [["srxx", "sxrx"], ["rrx"], ["rrrx"]]);
    if (n > 10 && n !== 64) continue;
    const winners = value => rank(data, mode, n, value).winners;
    assert.deepEqual(winners([0n, 1n]), phase.zero);
    let last = 0, current = phase.first;
    for (const cut of phase.crossings) {
      const x = boundary(cut);
      assert(x > last && x > .001 && x < 100);
      const [lower, upper] = cut.interval;
      if (lower === upper) {
        assert.deepEqual(winners(weight(lower)), cut.tie);
      } else {
        assert.deepEqual(winners(weight(lower)), current);
        assert.deepEqual(winners(weight(upper)), cut.after);
      }
      last = x;
      current = cut.after;
    }
    assert.deepEqual(winners([100n, 1n]), current);
  }
}
const uniform = rank(data, "four", 8, [1n, 1n]);
assert.equal(uniform.mass, 41586n);
assert.deepEqual(uniform.winners, ["F"]);
assert.equal(uniform.best, 429831n);
assert.equal(decimal(1n, 3n), "0.333333");
assert.equal(decimal(1n, 10000000000n), "<0.000001");
assert.equal(rank(data, "four", 64, rational("0.123456789")).winners[0], "B");
for (const [mode, a, before, after] of [
  ["four", "0.6", ["B"], ["F"]],
  ["ninth", "0.677", ["rrx"], ["srxx", "sxrx"]],
  ["ninth", "10.8", ["rrrx"], ["rrx"]]
]) {
  assert.deepEqual(rank(data, mode, 64, rational(a)).winners, before);
  assert.deepEqual(longRun(data.limits[mode], rational(a)), after);
}
for (const phase of Object.values(data.limits)) {
  assert.equal(longRun(phase, rational("0")), "all");
  for (const cut of phase.crossings) {
    for (const end of cut.interval) assert.equal(longRun(phase, weight(end)), null);
  }
}
console.log("[完成] 选库图的有理分界、并列者与整数排名");
