import Search.Reach

namespace Search.Branch
open Lean Meta Carry

structure Match where
  index : Nat
  pending : Nat
  result : Result
  deriving Inhabited

structure Scan where
  decisions : String := ""
  probes : Nat := 0
  matchesFound : Array Match := #[]
  deriving Inhabited

structure Node where
  path : Array String
  wave : Nat
  slots : Nat
  before : Nat
  queue : Nat
  holes : Bool
  base : Scan
  stored : Scan
  visits : Array (Nat × Nat × Nat) := #[]
  deriving Inhabited

structure Survey where
  direct : Array String := #[]
  steps : Array String := #[]
  nodes : Array Node := #[]
  deriving Inhabited

def alias (i : Nat) := Name.num `Search.Carried i

/-- 每个字符对应菜单上的一个实际探测。大写表示通常的头部检查放行。 -/
private def scan (size : Nat) (probe : Nat → MetaM FirstStep) : MetaM Scan := do
  let mut out : Scan := {}
  for i in [:size] do
    let r ← probe i
    let code := if r.pending.isSome then 'M' else 'X'
    let mark := if r.passesHead then code else code.toLower
    out := {out with decisions := out.decisions.push mark, probes := out.probes + r.result.stats.probes}
    if let some n := r.pending then
      out := {out with matchesFound := out.matchesFound.push ⟨i, n, r.result⟩}
    else if r.result.stats.probes != 1 || r.result.hit.isSome then
      throwError "invalid failed application"
  return out

/-- 一个前缀跨多轮出现时，只有第一次有余量的访问进入分叉。 -/
def sample (size : Nat) (ref : IO.Ref Survey) (p : Checkpoint) : MetaM Unit := do
  let old ← ref.get
  if let some i := old.nodes.findIdx? (·.path == p.path) then
    let nodes := old.nodes.modify i fun n =>
      { n with visits := n.visits.push (p.wave, p.slots, p.before) }
    ref.set {old with nodes}
    return
  let goal :: _ := p.queue | throwError "empty checkpoint"
  let target ← instantiateMVars (← goal.getType)
  let direct := p.choices.direct.map (·.label)
  let steps := p.choices.steps.map (·.label)
  unless old.nodes.isEmpty || (direct == old.direct && steps == old.steps) do
    throwError "menu changed during replay"
  let ordinary := p.choices.direct ++ p.choices.steps
  let a ← scan ordinary.size fun i => p.probe ordinary[i]!
  let b ← scan size fun i => p.probeStored (alias i)
  let node : Node := ⟨p.path, p.wave, p.slots, p.before, p.queue.length, target.hasExprMVar, a, b, #[]⟩
  ref.set ⟨direct, steps, old.nodes.push node⟩

/-- 回到原环境以后检查完整证明，并核对在指定位置实际用到的声明。 -/
private def checked (sc : Scope) (lib : Library) (t : ConstantVal) (path menu : Array String)
    (stored : Bool) (s : Scan) : CoreM Json := do
  let mut details := #[]
  for entry in s.matchesFound do
    let r := entry.result
    let fields := [("index", toJson entry.index), ("pending", toJson entry.pending),
      ("probes", toJson r.stats.probes)]
    let some hit := r.hit | do
      let status := if r.stats.probes == 256 then "budget" else "exhausted"
      details := details.push <| Json.mkObj (("status", toJson status) :: fields)
      continue
    let name := alias entry.index
    let label := if stored then name.toString else menu[entry.index]!
    unless hit.trace.extract 0 (path.size+1) == path.push label do
      throwError "unexpected fork path"
    let (fact, used) ← Carry.check lib sc.seen t hit.proof (if stored then #[name] else #[])
    let expected ← if stored then do
        let some parent := lib.facts.find? name | throwError "unknown stored choice"
        pure #[parent.source.name]
      else pure #[]
    unless used == expected do throwError "designated choice missing"
    details := details.push <| Json.mkObj <| [("status", toJson "solved"), ("trace", toJson hit.trace),
      ("proofHash", toJson (hash hit.proof).toNat), ("expandedHash", toJson (hash fact.expanded).toNat)]
      ++ fields
  return Json.mkObj [("decisions", toJson s.decisions), ("probes", toJson s.probes),
    ("matches", .arr details)]

def survey (sc : Scope) (base growing : Library) (t : ConstantVal) : CoreM Json := do
  let ref ← IO.mkRef ({} : Survey)
  -- 原搜索沿用基线索引。只有分叉尝试旧证明时才按新别名访问扩展环境。
  let out ← Carry.attempt sc {base with env := growing.env} t false none (some (sample growing.nextId ref))
  let data ← ref.get
  let menu := data.direct ++ data.steps
  let mut nodes := #[]
  for n in data.nodes do
    let a ← checked sc base t n.path menu false n.base
    let b ← checked sc growing t n.path menu true n.stored
    nodes := nodes.push <| Json.mkObj [
      ("path", toJson n.path), ("wave", toJson n.wave), ("slots", toJson n.slots),
      ("before", toJson n.before), ("queue", toJson n.queue), ("holes", toJson n.holes),
      ("visits", toJson (n.visits.map fun (w, s, b) => #[w, s, b])),
      ("base", a), ("stored", b)]
  return Json.mkObj [("name", toJson t.name), ("outcome", out.row),
    ("direct", toJson data.direct), ("steps", toJson data.steps), ("nodes", .arr nodes)]

def replay (layers : Array (Array Name)) (round : Nat) : CoreM Unit :=
  Reach.withHistory layers round fun sc base growing t => do
    Pilot.emit "branches" (← survey sc base growing t)

end Search.Branch
