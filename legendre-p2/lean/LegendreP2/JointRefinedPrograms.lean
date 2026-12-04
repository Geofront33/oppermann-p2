module

public import LegendreP2.JointRefinedGroups
public import LegendreP2.JointWheelHard6
public meta import LegendreP2.JointRefinedGroups

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open FiniteSieve.Packed (Pair)
open Lean Meta Elab Command

private def packedPair (x : Pair) := mkApp2 (mkConst ``Pair.mk) (mkNatLit x.a) (mkNatLit x.b)
private def packedState (s : State) := mkAppN (mkConst ``State.mk) #[packedPair s.hard,mkNatLit s.up₀,
    mkNatLit s.down₀,mkNatLit s.up₁,mkNatLit s.down₁]
private def someState (s : Lean.Expr) := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``State) s

private def natural (e : Lean.Expr) : TermElabM ℕ := do
  let some n ← withTransparency .all (getNatValue? (←whnf e)) | throwError "missing natural word"
  return n

private def readPair (e : Lean.Expr) : TermElabM Pair := do
  let x←withTransparency .all (whnf e)
  let #[a,b]:=x.getAppArgs | throwError "missing packed pair"
  return ⟨←natural a,←natural b⟩

private def readState (e : Lean.Expr) : TermElabM State := do
  let x←withTransparency .all (whnf e)
  let #[h,a,b,c,d]:=x.getAppArgs | throwError "missing joint state"
  return ⟨←readPair h,←natural a,←natural b,←natural c,←natural d⟩

private def stateDecl (name : Name) (s : State) : TermElabM Lean.Expr := do
  addDecl (forceExpose := true) (.defnDecl { name,levelParams:=[],type:=mkConst ``State,value:=packedState s,hints:=.regular 1,safety:=.safe })
  return mkConst name

private def checked (name : Name) (x y : Lean.Expr) : TermElabM Unit := do
  addDecl (.thmDecl {name,levelParams:=[],type:=←mkEq x y,value:=←mkEqRefl y})

/-- Read signed 64-bit proposals on 16-stage boundaries. Each transition
including the transition into a proposed boundary is checked by the kernel. -/
elab "jointRefinedAnchor% " index:num : command => liftTermElabM do
  let some dir:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let data←IO.FS.readBinFile (dir/".."/"simd-data"/"joint-refined-anchors.bin")
  let n:=index.getNat
  unless n%16==0 && n≤384 && data.size==25*6*6560*8 do throwError "invalid boundary"
  let mut words:=#[]
  for col in [:6] do
    let off:=(n/16*6+col)*6560*8
    let mut w:=0
    for j in [:6560] do
      let base:=off+(6559-j)*8
      let mut raw:=0
      for b in [:8] do raw:=raw ||| (data[base+b]!.toNat <<< (8*b))
      let v:=if col<2 then raw else if raw≥2^63 then bias+raw-2^64 else bias+raw
      w:=(w <<< 160) ||| v
    words:=words.push w
  let s:State:=⟨⟨words[0]!,words[1]!⟩,words[2]!,words[3]!,words[4]!,words[5]!⟩
  let ns←getCurrNamespace
  let st←stateDecl (ns++Name.mkSimple s!"anchor{n}") s
  if n==0 then
    checked (ns++`start_ok) (mkApp (mkConst ``start) (mkConst ``Greaves.JointWheel.Hard6.output)) (someState st)

elab "jointRefinedBlock% " ix:num " from " input:term : command => liftTermElabM do
  let ns←getCurrNamespace
  let i:=ix.getNat
  let base:=mkConst ``Greaves.JointWheel.Hard6.output
  let data←readPair base
  let src←Term.elabTerm input (some (mkConst ``State))
  let prev←readState src
  let some s:=update data prev (group i) | throwError "joint medium-block overflow at {i}"
  let st←stateDecl (ns++`output) s
  checked (ns++`transition) (mkApp3 (mkConst ``update) base src (mkApp (mkConst ``group) (mkNatLit i))) (someState st)

end LegendreP2.Joint.Packed.Refined
