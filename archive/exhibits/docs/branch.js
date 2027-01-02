"use strict";

function explainBranch(record, oneProbe) {
  const source = record.source.replace("Search.BranchChecks.", "");
  const stay = source === "Edge.stay";
  const missing = source === "dataHole";
  const extra = record.pending > 0;
  const solved = !oneProbe && record.status === "solved";
  const middle = stay ? "a" : "b";
  const first = extra ? "缺前提" : missing ? "缺参数" : "旧证明";
  const last = oneProbe || extra ? "还没试" : stay ? "接不上" : "已知条件";
  let title, reason;
  if (oneProbe) {
    title = "次数用完了";
    reason = `中间点选了 ${middle}。第一次尝试用来匹配旧证明，还没尝试余下的目标。取消勾选，看看第二次会发生什么。`;
  } else if (solved) {
    title = "两段接上，证明完成";
    reason = "旧证明把中间点定为 b。题目给的 b 到 c 正好能收尾。合起来的证明通过了 Lean 内核检查。";
  } else if (stay) {
    title = "第二段还是原题";
    reason = "第一段走完又回到了 a。剩下要证的仍是从 a 到 c，手里的边却从 b 出发。试试把中间点换成 b。";
  } else if (missing) {
    title = "还差一个数";
    reason = "两段的端点都对上了。但这条旧证明还要一个自然数，题面没有决定填几。搜索器不猜数，交不出完整证明。";
  } else {
    title = "还差一个前提";
    reason = "使用这条旧证明要先满足 Extra。现有条件只能证明 b 到 c，用在 Extra 上失败了。还需要一次非直接推理。";
  }
  return {source, solved, middle, first, last, title, reason, probes:oneProbe ? 1 : record.probes,
          leftReady:!extra && !missing, rightReady:!oneProbe && !extra && !stay};
}

if (typeof module !== "undefined") module.exports = {explainBranch};

if (typeof document !== "undefined") {
  const get = id => document.getElementById("edge-" + id);
  function showBranch() {
    const index = Number(document.querySelector('input[name="edge"]:checked').value);
    const state = explainBranch(branchExample[index], get("cap").checked);
    get("mid").textContent = state.middle;
    get("first").textContent = state.first;
    get("last").textContent = state.last;
    get("left").classList.toggle("waiting",!state.leftReady);
    get("right").classList.toggle("waiting",!state.rightReady);
    get("board").classList.toggle("solved",state.solved);
    get("status").textContent = state.title;
    get("reason").textContent = state.reason;
    get("count").textContent = "尝试 " + state.probes + " 次";
    get("source").textContent = state.source;
  }
  document.getElementById("branch").addEventListener("change",showBranch);
  showBranch();
}
