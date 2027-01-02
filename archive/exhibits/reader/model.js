"use strict";

// 预算只截取已发生的动作。没有越过成功那一格时，隐藏最终证明及其依赖。
function createExperiment(data) {
  const groups = Object.keys(data.results);
  const main = data.cases.filter(c => c.shape !== "诊断");
  const controls = data.cases.filter(c => c.shape === "诊断");
  const lookup = new Map(data.cases.map((c, i) => [c.id, i]));
  const limit = data.meta.budget;
  const titles = {
    A: "基础策略", B: "单步事实", C: "通用引理",
    noChain: "移除 chain", noRepeat: "移除 repeat_ok",
  };
  const cuts = {"Garden.chain": "noChain", "Garden.repeat_ok": "noRepeat"};
  const label = g => titles[g] || titles[g[0]] + " / " + g[1] + " 层归纳";
  function read(group, id, budget = limit) {
    const raw = data.results[group][lookup.get(id)];
    const events = raw.events.slice(0, budget);
    const complete = events.length === raw.events.length && !raw.limit;
    const audit = complete ? raw.audit : null;
    const state = !complete ? "limited" : audit ? "proved" : "open";
    return {id, group, events, state, audit, script: audit ? raw.script : [],
            cost: events.length, proved: state === "proved"};
  }
  const total = (g, budget) => main.filter(c => read(g, c.id, budget).proved).length;
  function compare(id, lemma, budget = limit) {
    const base = read("C", id, budget);
    const other = read(cuts[lemma], id, budget);
    return {
      found: base.events.some(e => e.found?.includes(lemma)),
      tried: base.events.some(e => e.step === "apply " + lemma),
      used: !!base.audit?.dependencies.includes(lemma),
      lost: base.proved && !other.proved,
      gained: !base.proved && other.proved,
      delta: base.proved && other.proved ? other.cost - base.cost : null,
    };
  }
  function summary(lemma, budget = limit) {
    const counts = {found: 0, tried: 0, used: 0, lost: 0, gained: 0};
    for (const c of main) {
      const flags = compare(c.id, lemma, budget);
      for (const k of Object.keys(counts)) counts[k] += Number(flags[k]);
    }
    return counts;
  }
  // 仅显示已完成的动作。外层统一的参数引入没有单独计费。
  function timeline(row) {
    const targets = new Map();
    return row.events.map((e, i) => {
      if (e.found) targets.set(e.depth, e.goal);
      const back = i > 0 && row.events[i - 1].depth > e.depth;
      return {...e, index: i + 1, back, target: targets.get(e.depth)};
    });
  }
  function declaration(name) {
    const short = name.replace(/^Garden\./, "");
    for (const [file, source] of Object.entries(data.sources)) {
      const block = source.split("\n\n").find(b => b.split("\n").some(line =>
        line.startsWith("theorem " + short + " ") || line.startsWith("def " + short + " ")));
      if (block) return {file, block};
    }
    return null;
  }
  return {groups, main, controls, limit, cuts, label, read, total, compare, summary, timeline,
          declaration, byId: id => data.cases[lookup.get(id)]};
}

if (typeof module !== "undefined" && module.exports) module.exports = createExperiment;
