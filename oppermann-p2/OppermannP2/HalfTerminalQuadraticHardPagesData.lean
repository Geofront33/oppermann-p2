import OppermannP2.HalfTerminalQuadraticHardPages
import LegendreP2.ProofNumeral

/-! The complete bounded cache of the checked terminal hard columns. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open Lean Meta Elab Command
open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

private partial def briefPages (word : Pair) (start count : ℕ) : Expr :=
  if count≤1 then
    let data := mkApp2 (mkConst ``Pair.mk) (mkRawNatLit (pageSlice word.a start))
      (mkRawNatLit (pageSlice word.b start))
    mkApp (mkConst ``HardPages.page) data
  else
    let lower := count/2
    mkApp3 (mkConst ``HardPages.split) (mkRawNatLit lower) (briefPages word start lower)
      (briefPages word (start+lower) (count-lower))

elab "makeHardPages" : command => liftTermElabM do
  let args := (←getConstInfo ``Through1600.output).value!.getAppArgs
  let some positive := ProofNumeral.read? args[0]! | throwError "missing positive hard column"
  let some negative := ProofNumeral.read? args[1]! | throwError "missing negative hard column"
  let value := briefPages ⟨positive,negative⟩ 0 133
  let name := (←getCurrNamespace) ++ `cachedPages
  let type := mkConst ``HardPages
  addDecl (.defnDecl {name,type,value,levelParams:=[],hints:=.regular 1,safety:=.safe})

makeHardPages

theorem pages_checked : checkPages Through1600.output cachedPages=true := by decide +kernel

#print axioms pages_checked

end OppermannP2.HalfTerminalQuadratic.HardReplay
