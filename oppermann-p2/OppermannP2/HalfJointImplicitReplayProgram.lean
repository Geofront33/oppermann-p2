import OppermannP2.HalfJointImplicitLayout
import OppermannP2.HalfJointImplicitInitial

/-! Decode proposed absolute stage boundaries and independently reduce
each packed update in the kernel. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Lean Meta Elab Command
open LegendreP2 FiniteSieve Joint.Packed

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

private def packedPair (x : Packed.Pair) : Lean.Expr :=
  mkApp2 (mkConst ``Packed.Pair.mk) (mkNatLit x.a) (mkNatLit x.b)

private def packedState (s : Joint.Packed.State) : Lean.Expr :=
  mkAppN (mkConst ``Joint.Packed.State.mk) #[packedPair s.hard,mkNatLit s.up₀,mkNatLit s.down₀,
    mkNatLit s.up₁,mkNatLit s.down₁]

private def someState (s : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Joint.Packed.State) s

private def stateDecl (name : Name) (s : Joint.Packed.State) : TermElabM Lean.Expr := do
  addDecl (.defnDecl { name, levelParams := [], type := mkConst ``Joint.Packed.State, value := packedState s, hints := .regular 1, safety := .safe })
  return mkConst name

private def checked (name : Name) (lhs rhs : Lean.Expr) : TermElabM Unit := do
  addDecl (.thmDecl {name,levelParams:=[],type:=←mkEq lhs rhs,value:=←mkEqRefl rhs})

private def boundary (bytes : ByteArray) (stage : ℕ) : Joint.Packed.State := Id.run do
  let mut words := #[]
  for col in [:6] do
    let off := (stage/16*6+col)*7660*8
    let mut w := 0
    for j in [:7660] do
      let base := off+(7659-j)*8
      let mut raw := 0
      for b in [:8] do
        raw := raw ||| (bytes[base+b]!.toNat <<< (8*b))
      let lane := if col<2 then raw else if raw≥2^63 then bias+raw-2^64 else bias+raw
      w := (w <<< 160) ||| lane
    words := words.push w
  return ⟨⟨words[0]!,words[1]!⟩,words[2]!,words[3]!,words[4]!,words[5]!⟩

private def nameFor (ns : Name) (tag : String) (i : ℕ) : Name :=
  ns ++ Name.mkSimple s!"{tag}{i}"

/-- A proposed boundary is checked at stage zero and at each supplied
sixteen-stage boundary. Intermediate state values are computed in Lean and
every defining transition is checked by the kernel. -/
elab "implicitStages% " file:str "," first:num "," count:num : command => liftTermElabM do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "data" / file.getString)
  let width := 6*7660*8
  let a := first.getNat
  let final := a+count.getNat
  unless a%16==0 && count.getNat≤16 && bytes.size%width==0 && a/16<bytes.size/width do
    throwError "invalid sixteen-stage anchor range"
  let ns ← getCurrNamespace
  let b := (boundary bytes 0).hard
  let mut prior := boundary bytes a
  let mut src ← stateDecl (nameFor ns "state" a) prior
  if a==0 then
    checked (ns++`started) (mkApp2 (mkConst ``Family.start) (mkConst ``shape) (mkConst ``roughWord)) (someState src)
  for i in [a:final] do
    let some next := @Family.update shape b prior (group i)
      | throwError m!"packed implicit stage {i} exceeds an integer lane"
    let dest ← stateDecl (nameFor ns "state" (i+1)) next
    checked (nameFor ns "step" i)
      (mkApp4 (mkConst ``Family.update) (mkConst ``shape) (mkConst ``roughWord) src
        (mkApp (mkConst ``group) (mkNatLit i))) (someState dest)
    src := dest
    prior := next
  if final%16==0 && final/16<bytes.size/width then
    let candidate := boundary bytes final
    let columns (s : Joint.Packed.State) := #[s.hard.a,s.hard.b,s.up₀,s.down₀,s.up₁,s.down₁]
    for column in [:6] do
      let found := (columns prior)[column]!
      let proposed := (columns candidate)[column]!
      if found != proposed then
        let lane := (found ^^^ proposed).log2/160
        throwError m!"stage {final}, column {column}, lane {lane}: Lean {SimdWords.digit found lane}, proposal {SimdWords.digit proposed lane}"
    let anchored ← stateDecl (nameFor ns "boundary" final) candidate
    checked (nameFor ns "agrees" final) src anchored

end OppermannP2.HalfJoint.ImplicitJoint
