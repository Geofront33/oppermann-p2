import OppermannP2.HalfTerminalQuadraticHardSeed

/-! Propose packed hard columns and check each short transition in the kernel. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open Lean Meta Elab Command
open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)

set_option compiler.relaxedMetaCheck true
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

private def asNat (term : Expr) : TermElabM ℕ := do
  let result ← withTransparency .all (whnf term)
  let some word ← getNatValue? result | throwError "expected a packed numeral"
  return word

private def asPair (term : Expr) : TermElabM Pair := do
  let result ← withTransparency .all (whnf term)
  unless result.isAppOfArity ``Pair.mk 2 do throwError "expected a packed pair"
  return ⟨←asNat result.getAppArgs[0]!,←asNat result.getAppArgs[1]!⟩

private def declareWords (name : Name) (word : Pair) : TermElabM Expr := do
  let value := mkApp2 (mkConst ``Pair.mk) (mkRawNatLit word.a) (mkRawNatLit word.b)
  addDecl (.defnDecl {name,type:=mkConst ``Pair,value,levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst name

private def declareEquality (name : Name) (left right : Expr) (proof : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name,type:=←mkEq left right,value:=proof,levelParams:=[]})
  return mkConst name

/-- The proposed word is only retained after kernel reduction of the exact
transition. A distinct numeral at each stride keeps the following reductions
independent of earlier strides. -/
def emitReplay (scanName joinName : Name) (calculate : ℕ → ℕ → Pair → Option Pair)
    (stageLabel : String) (start count stride : ℕ) (input : Syntax) : TermElabM Unit := do
  let ns ← getCurrNamespace
  let initial ← Term.elabTermAndSynthesize input (mkConst ``Pair)
  let mark := mkRawNatLit
  let atSome := fun x => mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Pair) x
  let atScan := fun a n w => mkApp3 (mkConst scanName) (mark a) (mark n) w
  let mut previous := initial
  let mut values ← asPair initial
  let mut done := 0
  let mut chain ← mkEqRefl (atSome initial)
  while done<count do
    let size := min stride (count-done)
    let next := done+size
    let some output := calculate (start+done) size values |
      throwError "integer lane guard failed at {stageLabel} {start+next}"
    let chosen ← declareWords (ns ++ if next=count then `output else Name.mkSimple s!"words{next}") output
    let rhs := atSome chosen
    let step ← declareEquality (ns ++ Name.mkSimple s!"hardStep{next}")
      (atScan (start+done) size previous) rhs (←mkEqRefl rhs)
    let proof := mkAppN (mkConst joinName) #[mark start,mark done,mark size,initial,previous,chosen,chain,step]
    chain ← declareEquality (ns ++ if next=count then `checked else Name.mkSimple s!"hardPrefix{next}")
      (atScan start next initial) rhs proof
    logInfo m!"Checked {stageLabel} {start+next}."
    previous := chosen
    values := output
    done := next

elab "terminalHardReplay% " start:num "," count:num "," stride:num " from " input:term :
    command => liftTermElabM do
  let start := start.getNat
  let count := count.getNat
  let stride := stride.getNat
  unless 0 < count && 0 < stride && 448 ≤ start && start+count ≤ 2816 do
    throwError "invalid range for the exact hard prefix"
  emitReplay ``scan ``scan_join scan "hard score" start count stride input

end OppermannP2.HalfTerminalQuadratic.HardReplay
