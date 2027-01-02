const assert = require("node:assert/strict");
const make = require("../archive/exhibits/reader/model.js");
const fs = require("node:fs");
const data = require("../evidence/results.json");
data.sources = Object.fromEntries(["Core", "Facts", "Repeat", "Chain", "Story"].map(name =>
  [name, fs.readFileSync(__dirname + "/../Reuse/" + name + ".lean", "utf8")]));
const model = make(data);

assert.deepEqual(model.summary("Garden.chain"), {found: 9, tried: 9, used: 9, lost: 3, gained: 0});
assert.deepEqual(model.summary("Garden.repeat_ok"), {found: 9, tried: 9, used: 9, lost: 9, gained: 0});
assert.equal(model.total("B", 64), 3);
assert.equal(model.total("B1", 64), 9);
assert.equal(model.total("B2", 64), 12);
assert.equal(model.total("C", 14), 9);
assert.equal(model.total("C", 15), 12);
assert.equal(model.read("C", "repair", 22).state, "limited");
assert.equal(model.read("C", "repair", 23).state, "proved");
assert.equal(model.read("C", "debit").state, "open");
const repair = model.compare("repair", "Garden.chain");
assert.equal(repair.tried, true);
assert.equal(repair.used, false);
assert.equal(repair.delta, -9);
assert.ok(model.timeline(model.read("C", "repair")).some(e => e.back));
for (const name of Object.keys(data.audits)) assert.ok(model.declaration(name), name);

for (const group of model.groups) {
  for (const c of data.cases) {
    const row = model.read(group, c.id);
    const events = model.timeline(row);
    assert.ok(events.every(e => e.target));
    for (let b = 1; b <= model.limit; b++) {
      const value = model.read(group, c.id, b);
      assert.equal(value.proved, row.proved && b >= row.cost);
      assert.equal(value.events.length, Math.min(row.cost, b));
      if (!value.proved) {
        assert.equal(value.script.length, 0);
        assert.equal(value.audit, null);
      }
    }
  }
}
console.log("[完成] 轨迹、声明、证明隐藏与 10560 个预算状态");
