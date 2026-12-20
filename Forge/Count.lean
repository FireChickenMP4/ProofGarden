import Reuse.Search

/- 逐次访问出现位置。一个常量被调用两次时，这里计两次，即使底层共享同一指针。 -/
open Lean
namespace Forge

structure Footprint where
  nodes : Nat := 0
  calls : Nat := 0
  packed : Nat := 0
  deriving Inhabited, ToJson

def join (x y : Footprint) : Footprint :=
  ⟨x.nodes + y.nodes, x.calls + y.calls, x.packed + y.packed⟩

partial def count (e : Expr) : Footprint :=
  let unit : Footprint := {nodes := 1}
  match e with
  | .mdata _ t => count t
  | .const n _ =>
    if n.toString.startsWith "Garden.packed_" then ⟨1,1,1⟩
    else if #[`Garden.hit_ok,`Garden.miss_ok,`Garden.padZero_ok,`Garden.pop_ok,
               `Garden.repeat_ok,`Garden.chain].contains n then ⟨1,1,0⟩
    else unit
  | .app f a | .lam _ f a _ | .forallE _ f a _ => join unit (join (count f) (count a))
  | .letE _ t v b _ => join unit (join (count t) (join (count v) (count b)))
  | .proj _ _ b => join unit (count b)
  | _ => unit

elab "#count_proof " name:ident : command => Elab.Command.liftTermElabM do
  let .thmInfo info ← getConstInfo name.getId | throwError "expected theorem"
  let checked ← Garden.Search.audit name.getId
  let stats := count info.value
  Garden.Search.emit <| Json.mkObj [
    ("name",toJson name.getId.toString), ("footprint",toJson stats), ("audit",checked)]

end Forge
