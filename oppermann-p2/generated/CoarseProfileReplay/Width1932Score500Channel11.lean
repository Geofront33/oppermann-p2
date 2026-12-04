import OppermannP2.Analytic.D9CoarseProfile
import CoarseProfileReplay.Width1932Score364Channel11

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

namespace CoarseProfileReplay.Width1932Score500Channel11

open Lean Meta Elab Command
open OppermannP2.D9CoarseProfile
open LegendreP2.Rosser.Groups ModelBank VectorWords

def spec : ModelBank.Parameters := parameters 1932 (fun _ _ => 2^53)

elab "checkChannel " num:num : command => liftTermElabM do
  let chan := num.getNat
  let ns ← getCurrNamespace
  let info ← getConstInfo ``CoarseProfileReplay.Width1932Score364Channel11.terminal
  let fields := info.value!.getAppArgs
  let some low := LegendreP2.ProofNumeral.read? fields[0]! | throwError "invalid lower word"
  let some high := LegendreP2.ProofNumeral.read? fields[1]! | throwError "invalid upper word"
  let (out, checked) ← certifySegment ns spec (mkConst ``spec) chan 364 136 ⟨low,high⟩
  addDecl (.defnDecl {
    name := ns ++ `terminal
    levelParams := []
    type := mkConst ``Words
    value := wordsExpr out
    hints := .abbrev
    safety := .safe })
  let run := mkAppN (mkConst ``ModelBank.segment) #[mkConst ``spec, mkNatLit chan, mkNatLit 364,
    (mkConst ``CoarseProfileReplay.Width1932Score364Channel11.terminal), mkNatLit 136]
  let result := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) (mkConst (ns ++ `terminal))
  let ty ← mkEq run result
  addDecl (.thmDecl { name := ns ++ `checkedTail, type := ty, value := checked, levelParams := [] })
  let words := (List.range 1932).map (fun j => toString (out.cell 1932 true j))
  IO.FS.writeFile "generated-outputs/oppermann-coarse-profile-cert/CoarseProfileReplay/Width1932Score500Channel11.txt" (String.intercalate "\n" words ++ "\n")

checkChannel 11
theorem checked : ModelBank.segment spec 11 0 (initial 1932 11) 500 = some terminal :=
  @append_checked spec 11 364 136 (initial 1932 11)
    CoarseProfileReplay.Width1932Score364Channel11.terminal terminal CoarseProfileReplay.Width1932Score364Channel11.checked checkedTail

#print axioms checked

end CoarseProfileReplay.Width1932Score500Channel11
