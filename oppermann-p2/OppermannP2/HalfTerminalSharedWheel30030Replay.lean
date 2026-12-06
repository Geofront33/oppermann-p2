import OppermannP2.HalfTerminalSharedWheel30030Program

/-! Packed witnesses for the period-30030 radius scan. -/

namespace OppermannP2.HalfTerminalSharedWheel.Period30030

open LegendreP2 Greaves.Wheel
open Lean Elab Command Meta
set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

private def waveLiteral (tag : Name) (state : Wave) : TermElabM Expr := do
  let payload := mkApp2 (mkConst ``Wave.mk) (ProofNumeral.encode state.value 16384)
    (ProofNumeral.encode state.slope 16384)
  addDecl <| .defnDecl {
    name := tag
    type := mkConst ``Wave
    value := payload
    levelParams := []
    hints := .regular 1
    safety := .safe
  }
  return mkConst tag

private def waveRead (state : Expr) : MetaM Wave := do
  let payload ← withTransparency .all (whnf state)
  let #[value,slope] := payload.getAppArgs | throwError "expected a wave literal"
  let some v := ProofNumeral.read? value | throwError "could not decode heights"
  let some s := ProofNumeral.read? slope | throwError "could not decode slopes"
  return ⟨v,s⟩

private def someWave (result : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Wave) result

elab "wheel30030Replay%" start:num "," count:num "," chunk:num " from " input:ident :
    command => liftTermElabM do
  let start := start.getNat
  let count := count.getNat
  let chunk := chunk.getNat
  unless 0 < chunk && 0 < count && start+count ≤ maxRadius do
    throwError "bad period-30030 radius range"
  let stem ← getCurrNamespace
  let first := mkConst (← realizeGlobalConstNoOverloadWithInfo input)
  let mut state ← if start=0 then pure startWave else waveRead first
  let mut initial := first
  let mut provenance ← mkEqRefl (someWave first)
  let mut changed := 0
  while changed < count do
    let width := min chunk (count-changed)
    let some result := run (start+changed) width state | throwError "corner bounds failed"
    let edge := changed+width
    let slice ← waveLiteral (stem++Name.mkSimple s!"radius{start+edge}") result
    let verified := stem++Name.mkSimple s!"slice{start+changed}"
    let existing ← mkEq (mkApp3 (mkConst ``run) (mkNatLit (start+changed)) (mkNatLit width) initial)
      (someWave slice)
    addDecl (.thmDecl {name:=verified,type:=existing,value:=(←mkEqRefl (someWave slice)),levelParams:=[]})
    let type ← mkEq (mkApp3 (mkConst ``run) (mkNatLit start) (mkNatLit edge) first) (someWave slice)
    let validated := stem++Name.mkSimple s!"through{start+edge}"
    let proof := mkAppN (mkConst ``append) #[mkNatLit start,mkNatLit changed,mkNatLit width,first,initial,
      slice,provenance,mkConst verified]
    addDecl (.thmDecl {name:=validated,type,value:=proof,levelParams:=[]})
    provenance := mkConst validated
    initial := slice
    changed := edge
    state := result
  let output ← waveLiteral (stem++Name.mkSimple "output") state
  let type ← mkEq (mkApp3 (mkConst ``run) (mkNatLit start) (mkNatLit count) first) (someWave output)
  addDecl (.thmDecl {name:=stem++Name.mkSimple "checked",type,value:=provenance,levelParams:=[]})

end OppermannP2.HalfTerminalSharedWheel.Period30030
