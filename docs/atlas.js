"use strict";

// 保留输入的十进制值。每个 n 节点的权重同乘 q^n，整个递推只用整数。
function rational(text) {
  if (!/^(?:\d+(?:\.\d{0,9})?|\.\d{1,9})$/.test(text)) return null;
  const [whole, frac = ""] = text.split(".");
  const p = BigInt(whole + frac), q = 10n ** BigInt(frac.length);
  return p > 100n * q ? null : [p, q];
}

function aggregate(machine, n, p, q) {
  const counts = [[[0, 1n]]], masses = [1n], costs = [1n];
  for (let size = 1; size <= n; size++) {
    const row = Array(machine.loop.length).fill(0n);
    let total = costs[size - 1];
    for (const [i, count] of counts[size - 1]) {
      const [target, delta] = machine.loop[i];
      row[target] += count * p;
      total += BigInt(delta) * count;
    }
    total *= p;
    for (let left = 0; left < size; left++) {
      const right = size - 1 - left;
      total += (costs[left] * masses[right] + costs[right] * masses[left]) * q;
      for (const [i, a] of counts[left]) {
        for (const [j, b] of counts[right]) {
          const [target, delta] = machine.seq[i][j];
          const pairs = a * b * q;
          row[target] += pairs;
          total += BigInt(delta) * pairs;
        }
      }
    }
    counts.push(row.map((c, i) => [i, c]).filter(([, c]) => c));
    masses.push(row.reduce((a, b) => a + b));
    costs.push(total);
  }
  return [costs[n], masses[n]];
}

function rank(data, mode, n, weight) {
  const rules = Object.keys(data.machines).filter(k =>
    k !== "base" && (mode === "four" ? k.length === 1 : k.length > 1));
  const [base, mass] = aggregate(data.machines.base, n, ...weight);
  const scores = rules.map(k => {
    const [cost, count] = aggregate(data.machines[k], n, ...weight);
    if (count !== mass) throw new Error("权重总和不一致");
    return {name: k, cost};
  }).sort((a, b) => a.cost < b.cost ? -1 : a.cost > b.cost ? 1 : a.name.localeCompare(b.name));
  const best = scores[0].cost;
  const winners = scores.filter(item => item.cost === best).map(item => item.name);
  return {base, mass, scores, best, winners};
}

function decimal(x, y) {
  const v = (x * 1000000n + y / 2n) / y;
  if (x && !v) return "<0.000001";
  return String(v / 1000000n) + "." + String(v % 1000000n).padStart(6, "0");
}

function boundary(cut) {
  const ends = cut.interval.map(value => {
    const [p, q = 1] = value.split("/").map(Number);
    return p / q;
  });
  return (ends[0] + ends[1]) / 2;
}

// 图上的刻度按近似值绘制。判断极限赢家时用整分数交叉相乘，保留分界的不确定区间。
function longRun(phase, [p, q]) {
  if (p === 0n) return "all";
  function compare(end) {
    const [a, b = 1n] = end.split("/").map(BigInt);
    return p*b - a*q;
  }
  let result = phase.first;
  for (const cut of phase.crossings) {
    if (compare(cut.interval[0]) < 0) break;
    if (compare(cut.interval[1]) <= 0) return null;
    result = cut.after;
  }
  return result;
}

if (typeof module !== "undefined") module.exports = {rational, aggregate, rank, decimal, boundary, longRun};
if (typeof document !== "undefined") initAtlas(atlasData);

function initAtlas(data) {
  const $ = id => document.getElementById(id);
  const colors = {a:"#b75a2e", b:"#486f8e", f:"#006755", alt:"#865074"};
  const mixed = {A:"外包串联", B:"内嵌循环", C:"左混合", D:"右混合", E:"对称混合",
                 F:"双循环", G:"双循环串联"};
  const groups = {
    four: [["A", "a"], ["B", "b"], ["F", "f"]],
    ninth: [["srxx / sxrx", "b"], ["rrx", "a"], ["rrrx", "f"], ["其他并列", "alt"]]
  };
  let mode = "four", n = 7, alpha = "0.1", expanded = false, pending;
  let latest;

  function color(names) {
    const id = groups[mode].find(([title]) => title === names.join(" / "));
    return colors[id ? id[1] : "alt"];
  }
  function format(x) { return x.toFixed(9).replace(/\.?0+$/, ""); }
  function xPosition(a) { return Math.max(0, Math.min(1, (Math.log10(a) + 3) / 5)); }
  function phaseAt(size) { return data.phases[mode][size]; }
  function segments(phase) {
    const bounds = [0, ...phase.crossings.map(boundary), Infinity];
    return [phase.first, ...phase.crossings.map(c => c.after)].map((names, i) =>
      ({names, low:bounds[i], high:bounds[i+1]}));
  }

  function drawMap() {
    let svg = "";
    for (let size = 2; size <= data.limit; size++) {
      for (const {names, low, high} of segments(phaseAt(size))) {
        const x = 1000 * xPosition(low), w = 1000 * xPosition(high) - x;
        svg += '<rect x="' + x + '" y="' + (size - 2)*10 + '" width="' + w +
               '" height="10" fill="' + color(names) + '"/>';
      }
    }
    for (let x = 200; x < 1000; x += 200)
      svg += '<path d="M' + x + ' 0v630" stroke="#fff" stroke-opacity=".38"/>';
    for (let y = 10; y < 630; y += 10)
      svg += '<path d="M0 ' + y + 'h1000" stroke="#fff" stroke-opacity=".16"/>';
    $("map").innerHTML = svg;
    $("legend").innerHTML = groups[mode].map(([name, k]) =>
      '<span><i style="background:' + colors[k] + '"></i>' + name + '</span>').join("");
    $("labels").innerHTML = [2, 7, 12, 20, 28, 36, 44, 52, 60, 64].map(size =>
      '<span style="top:' + (100*(size-1.5)/63) + '%">' + size + '</span>').join("");
    document.querySelectorAll(".ticks span").forEach((el, i) => el.style.left = (20*i) + "%");
  }

  function choices() {
    const phase = phaseAt(n);
    $("switchTitle").textContent = "规模 " + n + " 的分界";
    $("switches").replaceChildren();
    for (const [i, part] of segments(phase).entries()) {
      if (i) {
        const cut = phase.crossings[i-1], pos = document.createElement("span");
        pos.textContent = "≈ " + Number(part.low.toFixed(6)) + " [" + cut.tie.join(", ") + "]";
        pos.title = "精确分界所在区间 " + cut.interval.join(" 至 ");
        $("switches").append(pos);
      }
      const button = document.createElement("button");
      button.textContent = part.names.length > 3 ? part.names.length + " 条并列" : part.names.join(" / ");
      button.style.borderColor = color(part.names);
      const x = Math.sqrt(Math.max(0.001, part.low) * Math.min(100, part.high));
      button.title = "试试 α = " + format(x);
      button.onclick = () => update(n, format(x));
      $("switches").append(button);
    }
    $("switchNote").textContent = "点选一段试算。方括号是精确分界上的并列者，旁边的数字已取近似。α 为零时所有选法并列。";
  }

  function table() {
    const {mass, scores, best} = latest;
    const visible = expanded ? scores : scores.slice(0, 7);
    $("ranks").replaceChildren();
    for (const {name, cost} of visible) {
      const tr = document.createElement("tr");
      if (cost === best) tr.className = "winner";
      const td = tr.insertCell();
      td.textContent = name;
      if (mode === "four") {
        const explain = document.createElement("small");
        explain.textContent = mixed[name];
        td.append(explain);
      }
      tr.insertCell().textContent = decimal(cost, mass);
      tr.insertCell().textContent = cost === best ? "最优" : decimal(cost - best, mass);
      $("ranks").append(tr);
    }
    $("expand").hidden = mode === "four";
    $("expand").textContent = expanded ? "只看前七条" : "显示全部 20 条";
  }

  function calculate() {
    latest = rank(data, mode, n, rational(alpha));
    const {base, mass, scores, best, winners} = latest;
    const all = winners.length === scores.length;
    $("where").textContent = "规模 " + n + "  /  α = " + alpha;
    $("best").classList.toggle("long", winners.length > 2);
    $("best").textContent = all ? "全部并列" : winners.length > 3 ? winners.length + " 条并列" : winners.join(" / ");
    const next = scores.find(x => x.cost !== best);
    const gap = mode === "ninth" ? "比原八条库每题省 " + decimal(base-best, mass) + " 次。" :
      next ? "比下一名 " + next.name + " 每题省 " + decimal(next.cost-best, mass) + " 次。" : "";
    $("summary").textContent = "平均调用 " + decimal(best, mass) + " 次。" + gap;
    const final = longRun(data.limits[mode], rational(alpha));
    if (final === "all") {
      $("future").textContent = "只有纯串联题形有权重，各套选法在每个规模上都并列。";
    } else if (!final) {
      $("future").textContent = "输入值落在交点的有理包围区间内。当前精度不足以区分极限赢家。";
    } else {
      $("future").textContent = "保持这个权重，当规模足够大时，" + final.join(" / ") +
        (final.length > 1 ? " 并列最省。" : " 最省。") +
        (winners.join() === final.join() ? "这仍允许中途换赢家。" : "和当前结果不同。具体从哪个规模开始还未知。");
    }
    $("rankTitle").textContent = mode === "four" ? "七套库的平均成本" : "加入一条后的平均成本";
    $("kind").textContent = mode === "four" ? "库" : "新规则";
    $("precision").textContent = "按整数总成本排名，显示到六位小数。“多用”指每题比第一名多调用几次。";
    table();
  }

  function update(size, value) {
    n = size;
    alpha = value;
    const a = Number(value);
    $("size").value = n;
    $("n").textContent = n;
    $("alpha").value = value;
    $("alpha").removeAttribute("aria-invalid");
    $("weight").value = a ? Math.log10(a)*100 : -300;
    $("weight").setAttribute("aria-valuetext", value);
    $("none").setAttribute("aria-pressed", String(a === 0));
    $("unit").setAttribute("aria-pressed", String(a === 1));
    $("weightNote").textContent = a < .001 ? "当前权重在图的左侧。滑块从 0.001 开始。" :
      "每多一个循环，题形的权重乘以 α。设为 1 时各题等权。";
    $("marker").hidden = a < .001;
    $("marker").style.left = 100*xPosition(a) + "%";
    $("marker").style.setProperty("--y", 100*(n-1.5)/63 + "%");
    $("row").style.top = 100*(n-2)/63 + "%";
    for (const b of $("samples").children) b.setAttribute("aria-pressed", String(+b.textContent === n));
    if ($("switchTitle").dataset.size !== String(n)) {
      $("switchTitle").dataset.size = n;
      choices();
    }
    cancelAnimationFrame(pending);
    pending = requestAnimationFrame(calculate);
  }

  function setMode(key) {
    mode = key;
    expanded = false;
    const four = mode === "four";
    $("four").setAttribute("aria-pressed", String(four));
    $("ninth").setAttribute("aria-pressed", String(!four));
    $("question").textContent = four ?
      "七套库都能守住相同的最坏成本。换一批题目，看哪套库平均用的定理调用最少。" :
      "容量三的八条库已守住最坏成本。再给一个位置，从 20 条候选中选一条来省调用。";
    $("lesson").textContent = four ?
      "固定规模 7，从左到右点选图下的分界段。F 在两头胜出，中间先让给 A，再让给 B。只试几个权重，容易漏掉 A。" :
      "固定权重 0.1，比较规模 8 和 9。只多一个内部节点，最值得加的规则就变了。";
    $("try").textContent = four ? "回到规模 7，试试 A" : "试试规模 9";
    $("try").onclick = () => update(four ? 7 : 9, "0.1");
    $("reversal").textContent = "试试规模 64，α = " + (four ? "0.6" : "0.677");
    $("reversal").onclick = () => update(64, four ? "0.6" : "0.677");
    delete $("switchTitle").dataset.size;
    drawMap();
    update(n, alpha);
  }
  $("four").onclick = () => setMode("four");
  $("ninth").onclick = () => setMode("ninth");
  $("none").onclick = () => update(n, "0");
  $("unit").onclick = () => update(n, "1");
  $("expand").onclick = () => { expanded = !expanded; table(); };
  $("size").oninput = e => update(+e.target.value, alpha);
  for (const b of $("samples").children) b.onclick = () => update(+b.textContent, alpha);
  $("weight").oninput = e => update(n, format(10 ** (e.target.value/100)));
  $("alpha").onchange = e => {
    const value = e.target.value.trim();
    if (!rational(value)) {
      e.target.setAttribute("aria-invalid", "true");
      $("weightNote").textContent = "请输入 0 到 100 的十进制数，最多九位小数。结果仍按 " + alpha + " 计算。";
      return;
    }
    update(n, value);
  };
  $("alpha").onkeydown = e => {
    if (e.key === "Enter") e.target.blur();
    if (e.key === "Escape") update(n, alpha);
  };
  $("plot").onclick = e => {
    const box = $("plot").getBoundingClientRect();
    const x = Math.min(1, Math.max(0, (e.clientX-box.left)/box.width));
    const size = 2 + Math.floor((e.clientY-box.top)*63/box.height);
    update(Math.max(2, Math.min(64, size)), format(10 ** (5*x - 3)));
  };
  setMode("four");
}
