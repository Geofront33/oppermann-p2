import OppermannP2.HalfTerminalSharedWheel30030Hard

/-! Split exact ledger checks into short kernel reductions. -/

namespace OppermannP2.HalfTerminalSharedWheel.Period30030

open Lean Elab Command Meta

set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
set_option exponentiation.threshold 1000000

def allInRange (check : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range' start count).all check

def CheckedRange (check : ℕ → Bool) (start count : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start+count → check i=true

theorem allInRange_sound {check : ℕ → Bool} {start count : ℕ}
    (yes : allInRange check start count=true) : CheckedRange check start count := by
  intro i first last
  exact List.all_eq_true.mp yes i (List.mem_range'_1.mpr ⟨first,last⟩)

theorem appendRange {check : ℕ → Bool} {start a b : ℕ}
    (left : CheckedRange check start a) (right : CheckedRange check (start+a) b) :
    CheckedRange check start (a+b) := by
  intro i first last
  by_cases before : i<start+a
  · exact left i first before
  · exact right i (by omega) (by omega)

theorem rangeZero (check : ℕ → Bool) (start : ℕ) : CheckedRange check start 0 := by
  intro i first last
  omega

elab "wheelLedgerReplay%" check:ident start:num count:num chunk:num :
    command => liftTermElabM do
  let start := start.getNat
  let count := count.getNat
  let chunk := chunk.getNat
  unless 0 < count && 0 < chunk do throwError "empty range"
  let tag ← getCurrNamespace
  let test := mkConst (← realizeGlobalConstNoOverloadWithInfo check)
  let begin := mkNatLit start
  let yes := mkConst ``Bool.true
  let mut done := 0
  let mut proven := mkApp2 (mkConst ``rangeZero) test begin
  while done<count do
    let n := min chunk (count-done)
    let position := mkNatLit (start+done)
    let amt := mkNatLit n
    let claim ← mkEq (mkApp3 (mkConst ``allInRange) test position amt) yes
    let certificate := tag++Name.mkSimple s!"numbers{start+done}"
    addDecl (.thmDecl {name:=certificate,type:=claim,value:=(←mkEqRefl yes),levelParams:=[]})
    let batch := mkApp4 (mkConst ``allInRange_sound) test position amt (mkConst certificate)
    let next := mkAppN (mkConst ``appendRange) #[test,begin,mkNatLit done,amt,proven,batch]
    let checked := tag++Name.mkSimple s!"through{start+done+n}"
    let type := mkApp3 (mkConst ``CheckedRange) test begin (mkNatLit (done+n))
    addDecl (.thmDecl {name:=checked,type,value:=next,levelParams:=[]})
    done := done+n
    proven := mkConst checked
  let type := mkApp3 (mkConst ``CheckedRange) test begin (mkNatLit count)
  addDecl (.thmDecl {name:=tag++Name.mkSimple "checked",type,value:=proven,levelParams:=[]})

end OppermannP2.HalfTerminalSharedWheel.Period30030

