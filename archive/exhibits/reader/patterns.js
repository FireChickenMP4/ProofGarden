"use strict";

// 阅读器复现可检查的表达式构造。浏览器不负责执行 Lean 内核。
function makePlanner() {
  const all = [["x"]];
  function words(n) {
    for (let i = all.length; i <= n; i++) {
      const terms = all[i - 1].map(a => "r" + a);
      for (let left = 0; left < i; left++) {
        for (const a of all[left]) {
          for (const b of all[i - left - 1]) terms.push("s" + a + b);
        }
      }
      all.push(terms);
    }
    return all[n];
  }

  function parse(s) {
    let pos = 0;
    function step() {
      const at = pos++;
      const kind = s[at];
      if (!["x","r","s"].includes(kind)) throw Error("无效模板");
      const kids = kind === "x" ? [] : kind === "s" ? [step(),step()] : [step()];
      return {at,kind,kids};
    }
    const root = step();
    if (pos !== s.length) throw Error("模板有多余字符");
    return root;
  }

  function label(code) {
    let i = 0;
    function name(p) {
      if (p.kind === "x") return "ABCD"[i++];
      if (p.kind === "r") return "循环(" + name(p.kids[0]) + ")";
      return "(" + name(p.kids[0]) + " 再 " + name(p.kids[1]) + ")";
    }
    return name(parse(code));
  }

  function match(pattern, t, m) {
    if (pattern.kind === "x") {m.holes.push(t); return true;}
    if (pattern.kind !== t.kind) return false;
    if (t.kind === "r") m.args.push("n"+t.at);
    m.cover.push(t.at);
    return pattern.kids.every((p,i) => match(p,t.kids[i],m));
  }

  function compose(tree, rules) {
    function visit(t) {
      if (t.kind === "x") {
        t.base = t.best = {calls:1, body:t.op + "_ok", marks:{}};
        return;
      }
      t.kids.forEach(visit);
      function combine(head, chunks, marks = {}) {
        const calls = 1 + chunks.reduce((v, e) => v + e.calls,0);
        const body = "(" + [head,...chunks.map(c => c.body)].join(" ") + ")";
        for (const result of chunks) Object.assign(marks, result.marks);
        return {calls,body,marks};
      }
      const normal = t.kind === "s" ? "chain" : "repeat_ok n" + t.at;
      t.base = combine(normal, t.kids.map(k => k.base));
      t.best = combine(normal, t.kids.map(k => k.best));
      for (const [code,pattern] of rules) {
        const m = {args:[], holes:[], cover:[]};
        if (!match(pattern,t,m)) continue;
        const fn = ["packed_" + code,...m.args].join(" ");
        const covered = Object.fromEntries(m.cover.map(i => [i,{root:t.at,pattern:code}]));
        const candidate = combine(fn, m.holes.map(h => h.best),covered);
        if (candidate.calls < t.best.calls) t.best = candidate;
      }
    }
    visit(tree);
  }

  function example(domain, size, index, codes) {
    const word = words(size)[index];
    const root = parse(word);
    const stats = domain === "stats";
    const pred = stats ? "validStats" : "allEven";
    const leafOps = stats ? ["hit", "miss"] : ["padZero","pop"];
    const binders = [];
    let leafIndex = 0;
    function operation(t) {
      if (t.kind === "x") {
        t.op = leafOps[leafIndex++ % 2];
        return t.op;
      }
      if (t.kind === "r") binders.push(" (n" + t.at + " : Nat)");
      const fn = t.kind === "r" ? "times n" + t.at : "follow";
      return "(" + [fn,...t.kids.map(operation)].join(" ") + ")";
    }
    const expr = operation(root);
    compose(root,codes.map(code => [code,parse(code)]));
    const name = ["fresh",domain,size,index].join("_");
    const statement = "theorem " + name + binders.join("") + " : Preserves " + pred + " " + expr;
    return {word, name, expr, root, statement, base:root.base, best:root.best};
  }

  function standalone(data, row, codes) {
    const plain = s => s.replace(/^import .*$/gm, "").trim();
    const rules = codes.map(key => data.forge.theorems[key]).join("\n\n");
    return [plain(data.sources.Core),plain(data.sources.Chain),plain(data.sources.Repeat),
      plain(data.transfer.model),"namespace Garden",rules,"end Garden","open Garden",
      row.statement + " :=\n  " + row.best.body,
      "#print axioms "+row.name].join("\n\n")+"\n";
  }
  return {words, parse, label, example, standalone};
}
if (typeof module !== "undefined" && module.exports) module.exports = makePlanner;
