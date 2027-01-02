// 对照 Lean 重放过的批次，检查离线阅读器生成的证明文本。
const assert = require("node:assert/strict");
const fs = require("node:fs");
const crypto = require("node:crypto");
const planner = require("../archive/exhibits/reader/patterns.js")();
const read = name => fs.readFileSync(__dirname+"/../"+name,"utf8");
const html = read("archive/exhibits/index.html");
const data = JSON.parse(html.match(/<script id="snapshot"[^>]*>([\s\S]*?)<\/script>/)[1]);
const plan = data.forge.plan;
const reference = JSON.parse(read("Forge/controls/measured.json"));
const history = JSON.parse(read("Forge/evidence/batches.json"));
const digest = s => crypto.createHash("sha256").update(s).digest("hex");
const sizes = [4,5,6,7];
const variants = [
  ["base", [], ""],
  ["learned", plan.learned.patterns, "import Forge.Packed\n"],
  ["oracle", plan.pairs[0].patterns, "import Forge.Best\n"]
];
function check(keys, mode, extra, expected) {
  const prefix = "import Transfer.Model\n" + extra + "import Reuse.Chain\nimport Reuse.Repeat\nopen Garden\n";
  let n = 0, batch = 0, body = "", calls = 0, bytes = 0;
  const hashes = [];
  for (const size of sizes) {
    for (const i of planner.words(size).keys()) {
      for (const domain of ["stats","parity"]) {
        const row = planner.example(domain,size,i,keys);
        const proof = mode==="base" ? row.base : row.best;
        calls += proof.calls;
        bytes += Buffer.byteLength(proof.body,"utf8");
        const text = row.statement+" :=\n  "+proof.body+"\n";
        body += (mode ? "\n" : "") + text;
        if (++n % history.batch === 0) {
          if (mode) {
            assert.equal(digest(prefix+body),reference.batches[batch][mode].proofs,mode+" "+batch);
          } else {
            hashes.push(digest(body));
          }
          body = "";
          batch++;
        }
      }
    }
  }
  assert.equal(n,21696);
  assert.equal(batch,reference.batches.length);
  if (!mode) assert.equal(digest(hashes.join("")),expected.proofs,keys.join(","));
  assert.equal(calls,expected.total.calls);
  assert.equal(bytes,expected.total.bytes);
}
for (const [mode, keys, extra] of variants) check(keys,mode,extra,reference.measurements[mode]);
console.log("[完成] 阅读器生成的 65,088 份证明与三组 Lean 批次一致");

if (process.argv.includes("--samples")) {
  const sources = [
    [plan.learned,"parity",4,7,"rsxx"],
    [plan.learned,"stats",6,800,"srxrx"],
    [plan.pairs[0],"stats",5,123,"ssxxx"],
    [plan.pairs.at(-1),"parity",6,0,"rrrx"],
    [plan.pairs[65],"stats",7,423,"sxrsxx"]
  ];
  for (const [{patterns},domain,size,index,expected] of sources) {
    const row = planner.example(domain,size,index,patterns);
    const input = planner.standalone(data,row,patterns);
    assert.match(row.best.body,/packed_/);
    assert.ok(row.best.body.includes("packed_"+expected));
    assert.doesNotMatch(input,/^import |sorry|undefined/m);
    console.log("SAMPLE " + JSON.stringify({name:row.name,input}));
  }
}
if (process.argv.includes("--all")) {
  const census = JSON.parse(read("Forge/census.json"));
  assert.equal(census.pairs.length,132);
  for (const record of census.pairs) check(record.patterns,null,"",record);
  console.log("[完成] 132 种组合的阅读器输出逐批匹配全部目标");
}
