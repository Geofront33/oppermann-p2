import OppermannP2.Analytic.D9CoarseCompactProfile
import CoarseProfileReplay.CompactWidth1932Score336Channel10

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

namespace CoarseProfileReplay.CompactWidth1932Score339Channel10

open Lean Meta Elab Command
open OppermannP2.D9CoarseProfile
open LegendreP2.Rosser.Groups ModelBank VectorWords

def spec : ModelBank.Parameters := compactParameters 1932 (fun _ _ => 2^53)

elab "checkChannel " num:num : command => liftTermElabM do
  let chan := num.getNat
  let ns ← getCurrNamespace
  let info ← getConstInfo ``CoarseProfileReplay.CompactWidth1932Score336Channel10.terminal
  let fields := info.value!.getAppArgs
  let some low := LegendreP2.ProofNumeral.read? fields[0]! | throwError "invalid lower word"
  let some high := LegendreP2.ProofNumeral.read? fields[1]! | throwError "invalid upper word"
  let (out, checked) ← certifySegment ns spec (mkConst ``spec) chan 336 3 ⟨low,high⟩
  addDecl (.defnDecl {
    name := ns ++ `terminal
    levelParams := []
    type := mkConst ``Words
    value := wordsExpr out
    hints := .abbrev
    safety := .safe })
  let run := mkAppN (mkConst ``ModelBank.segment) #[mkConst ``spec, mkNatLit chan, mkNatLit 336,
    (mkConst ``CoarseProfileReplay.CompactWidth1932Score336Channel10.terminal), mkNatLit 3]
  let result := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) (mkConst (ns ++ `terminal))
  let ty ← mkEq run result
  addDecl (.thmDecl { name := ns ++ `checkedTail, type := ty, value := checked, levelParams := [] })
  let words := (List.range 1932).map (fun j => toString (out.cell 1932 true j))
  IO.FS.writeFile "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Score339Channel10.txt" (String.intercalate "\n" words ++ "\n")

checkChannel 10
theorem checked : ModelBank.segment spec 10 0 (initial 1932 10) 339 = some terminal :=
  @append_checked spec 10 336 3 (initial 1932 10)
    CoarseProfileReplay.CompactWidth1932Score336Channel10.terminal terminal CoarseProfileReplay.CompactWidth1932Score336Channel10.checked checkedTail

#print axioms checked

end CoarseProfileReplay.CompactWidth1932Score339Channel10
