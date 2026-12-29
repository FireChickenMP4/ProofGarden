import Search.Layer

namespace Search.Carry
open Lean Meta

/-- 存入的证明已展开全部先前声明。保留来源名用于排序和回溯。 -/
structure Fact where
  source : ConstantVal
  expanded : Expr
  ancestors : Array Name

structure Library where
  env : Environment
  allowed : NameSet
  index : Index
  aliases : NameMap Name := {}
  facts : NameMap Fact := {}
  nextId : Nat := 0

def initial (sc : Scope) : CoreM Library := do
  return {env := ← getEnv, allowed := sc.seen, index := sc.index}

/-- 只导出题面中的常量名，供独立排序程序逐题重建检索名单。 -/
def emitKeys (roots : Array Name) : CoreM Unit := do
  let env ← getEnv
  let sc ← scope (← Pilot.loadSelection) roots true
  let bank := Pilot.train.foldl (fun acc n => acc ++ statements env n) #[]
  let fixed := sc.fixed ++ leaves
  let describe := fun (t : ConstantVal) => (t.name, keys t.type)
  Pilot.emit "roles" <| Json.mkObj [
    ("bank", toJson ((bank.filter fun t => !fixed.contains t.name).map describe)),
    ("targets", toJson (sc.answers.map fun (_, t) => describe t))]

/-- 每批结束后才调用。原题名参与检索，新名字才会进入求解器。 -/
def promote (lib : Library) (items : Array Fact) : CoreM Library := do
  let original ← getEnv
  -- 同批题面之间可能互相提及。每个禁用名都对照同一份批前闭包检查，
  -- 全批通过后再合并新签名，避免入库顺序改变审计结论。
  let mut roots := #[]
  for f in items do
    let names := f.source.type.getUsedConstants
    let _ ← closure original names f.source.name lib.allowed
    roots := roots ++ names
  let allowed ← closure original roots Name.anonymous lib.allowed
  let mut lib := lib
  for f in items do
    let t := f.source
    if lib.aliases.contains t.name then throwError "duplicate promotion {t.name}"
    -- 按入库顺序给内部声明编号，独立验证器可从各批成功记录重建对应关系。
    let name := Name.num `Search.Carried lib.nextId
    let env ← Pilot.checked lib.env {
      name, levelParams := t.levelParams, type := t.type, value := f.expanded }
    let mut index := lib.index
    for key in keys t.type do
      index := index.insert key (((index.find? key).getD #[]).push t.name)
    lib := {env, allowed, index, nextId := lib.nextId + 1, aliases := lib.aliases.insert t.name name,
            facts := lib.facts.insert name f}
  return { lib with allowed }

def expand (lib : Library) (e : Expr) : Expr :=
  e.replace fun x => do
    let .const n levels := x | none
    let f ← lib.facts.find? n
    return f.expanded.instantiateLevelParams f.source.levelParams levels

structure Outcome where
  row : Json
  fact : Option Fact

private def declare (t : ConstantVal) (proof : Expr) : TheoremVal :=
  {name := `Search.CarryCheck, levelParams := t.levelParams, type := t.type, value := proof}

/-- 校验含新声明和完全展开的两份证明。禁止以原题答案代替传入的证明。 -/
def check (lib : Library) (bank : NameSet) (t : ConstantVal) (proof : Expr)
    (menu : Array Name) : CoreM (Fact × Array Name) := do
  let env ← getEnv
  let allowed ← closure env t.type.getUsedConstants t.name lib.allowed
  let mut direct := #[]
  let mut ancestors := #[]
  for n in proof.getUsedConstants do
    if let some f := lib.facts.find? n then
      unless menu.contains n do throwError "unretrieved fact {n}"
      direct := direct.push f.source.name
      ancestors := ancestors ++ #[f.source.name] ++ f.ancestors
    else if !allowed.contains n then
      throwError "unexpected constant {n}"
  let expanded := expand lib proof
  for value in #[proof, expanded] do
    if value.hasMVar || value.hasFVar || value.hasLooseBVars then throwError "open proof"
  for n in expanded.getUsedConstants do
    unless allowed.contains n do throwError "unapproved expanded constant {n}"
  let deps ← closure env expanded.getUsedConstants t.name bank
  for ancestor in ancestors do
    if deps.contains ancestor then throwError "original ancestor in proof: {ancestor}"
  let _ ← Pilot.checked lib.env (declare t proof)
  let _ ← Pilot.checked env (declare t expanded)
  return (⟨t, expanded, ancestors⟩, direct.qsort fun a b => a.toString < b.toString)

def attempt (sc : Scope) (lib : Library) (t : ConstantVal) (explain := false)
    (observer : Option Observer := none)
    (fork : Option (Checkpoint → MetaM Unit) := none) : CoreM Outcome := do
  let retrieved := retrieve lib.index t.type
  let choices := retrieved.map fun n => (lib.aliases.find? n).getD n
  let res ← withEnv lib.env <| MetaM.run'
    (solve t.type sc.fixed choices #[] false 256 .default true observer fork)
  let fields := [("retrieved", toJson retrieved), ("probes", toJson res.stats.probes),
                 ("wave", toJson res.wave)]
  let some hit := res.hit | do
    let status := if res.stats.probes == 256 then "budget" else "exhausted"
    return ⟨Json.mkObj (("status", toJson status) :: fields), none⟩
  let (fact, used) ← check lib sc.seen t hit.proof choices
  let mut fields := [("status", toJson "solved"), ("used", toJson used),
    ("trace", toJson hit.trace), ("proofHash", toJson (hash hit.proof).toNat),
    ("expandedHash", toJson (hash fact.expanded).toNat)] ++ fields
  if explain then
    let direct ← withEnv lib.env <| MetaM.run' do return (← ppExpr hit.proof).pretty
    let expanded ← MetaM.run' do return (← ppExpr fact.expanded).pretty
    fields := ("proof", toJson direct) :: ("expanded", toJson expanded) :: fields
  return ⟨Json.mkObj fields, some fact⟩

/-- 各组共用相同的题面。相同的库只求解一次，前两轮的相等性由构造保证。 -/
def rounds (old : Array Name) (layers : Array (Array Name)) (run := false)
    (hitsOnly := false) : CoreM Unit := do
  -- 复验时仍先在整批上计算类型重合。跳过各组都未解的题可保留所有入库声明及其编号。
  let keep : Array String ← if hitsOnly then do
    let some names ← IO.getEnv "PROOFGARDEN_NAMES" | throwError "missing replay list"
    IO.ofExcept (Json.parse names >>= fromJson?)
  else pure #[]
  let s ← Pilot.loadSelection
  let mut prior ← Layer.oldTypes old
  let empty ← scope s #[]
  let base ← initial empty
  let mut seed := base
  let mut growing := base
  let target := (← IO.getEnv "PROOFGARDEN_DEMO").getD ""
  for roots in layers, i in [:layers.size] do
    let sc ← scope s roots true
    let newTypes := sc.answers.map Prod.snd
    let overlaps := Layer.overlap prior newTypes
    prior := prior ++ newTypes
    if !run then
      emitSplit sc
      Pilot.emit "overlap" (toJson overlaps)
      continue
    let mut ready := #[]
    for (group, t) in sc.answers do
      let duplicate := overlaps.any fun (n, _) => n == t.name
      if i > 0 && duplicate then continue
      if hitsOnly && !keep.contains t.name.toString then continue
      let explain := target == t.name.toString
      let a ← attempt sc base t explain
      let b ← if i == 0 then pure a else attempt sc seed t explain
      let c ← if i < 2 then pure b else attempt sc growing t explain
      if !duplicate then
        if let some f := c.fact then ready := ready.push f
      let mut fields := [("round", toJson (i+1)), ("name", toJson t.name), ("root", toJson group),
        ("base", a.row), ("seed", b.row), ("growing", c.row)]
      if explain then
        let ty ← MetaM.run' do return (← ppExpr t.type).pretty
        fields := ("statement", toJson ty) :: fields
      Pilot.emit "carry" (Json.mkObj fields)
    growing ← promote growing ready
    if i == 0 then seed := growing

end Search.Carry
