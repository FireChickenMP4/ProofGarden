import Search.Trial

namespace Search.Layer
open Lean

/-- 仅解析导入头。传入的旧模块在进程启动时已经导入，候选模块此时尚未导入。 -/
def inventory (_old : Array Name) : CoreM Unit := do
  let some input ← IO.getEnv "PROOFGARDEN_HEADERS" | throwError "missing file list"
  let files : Array String ← IO.ofExcept (Json.parse input >>= fromJson?)
  let some dir ← IO.getEnv "PROOFGARDEN_MATHLIB" | throwError "missing mathlib path"
  let mut edges := #[]
  for path in files do
    let text ← IO.FS.readFile (System.FilePath.mk dir / path)
    let (deps, _, log) ← Elab.parseImports text path
    if log.hasErrors then throwError "invalid imports in {path}"
    edges := edges.push (path, deps.map (·.module.toString))
  let prior := (← getEnv).header.moduleNames.filter (· != `Search.Layer)
  Pilot.emit "inventory" <| Json.mkObj [("prior", toJson prior), ("edges", toJson edges)]

def signature (t : ConstantVal) : Expr :=
  let levels := (List.range t.levelParams.length).map (fun i => Level.param (.num `u i))
  t.type.instantiateLevelParams t.levelParams levels

/-- 仅以类型做重合诊断。相同类型按打印名称的字典序选一个代表。 -/
def overlap (old fresh : Array ConstantVal) : Array (Name × Name) := Id.run do
  let mut index : ExprMap Name := {}
  let ordered := fun (items : Array ConstantVal) =>
    items.qsort (fun a b => a.name.toString < b.name.toString)
  for t in ordered old do
    let k := signature t
    if !index.contains k then index := index.insert k t.name
  let mut repeated := #[]
  for t in ordered fresh do
    let k := signature t
    if let some other := index[k]? then
      repeated := repeated.push (t.name, other)
    else
      index := index.insert k t.name
  return repeated

def oldTypes (old : Array Name) : CoreM (Array ConstantVal) := do
  let env ← getEnv
  let prior := (Pilot.train ++ Pilot.heldOut).foldl (fun acc n => acc ++ statements env n) #[]
  let external := old.foldl (fun acc n => acc ++ statements env n true) #[]
  unless prior.size == 2644 + 3005 && external.size == 1745 do
    throwError "old statement inventory changed"
  return prior ++ external

def manifest (old roots : Array Name) : CoreM Unit := do
  let sc ← scope (← Pilot.loadSelection) roots true
  emitSplit sc
  Pilot.emit "overlap" <| toJson <| overlap (← oldTypes old) (sc.answers.map Prod.snd)

end Search.Layer
