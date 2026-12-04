import OppermannP2.Analytic.D9CoarseCompactProfile


set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

namespace CoarseProfileReplay.CompactWidth1932Score333Channel12

open Lean Meta Elab Command
open OppermannP2.D9CoarseProfile
open LegendreP2.Rosser.Groups ModelBank VectorWords

def spec : ModelBank.Parameters := compactParameters 1932 (fun _ _ => 2^53)

elab "checkChannel " num:num : command => liftTermElabM do
  let chan := num.getNat
  let ns ← getCurrNamespace
  let start := initial 1932 chan
  let (out, checked) ← certifySegment ns spec (mkConst ``spec) chan 0 333 start
  addDecl (.defnDecl {
    name := ns ++ `terminal
    levelParams := []
    type := mkConst ``Words
    value := wordsExpr out
    hints := .abbrev
    safety := .safe })
  let run := mkAppN (mkConst ``ModelBank.segment) #[mkConst ``spec, mkNatLit chan, mkNatLit 0,
    (mkApp2 (mkConst ``OppermannP2.D9CoarseProfile.initial) (mkNatLit 1932) (mkNatLit chan)), mkNatLit 333]
  let result := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) (mkConst (ns ++ `terminal))
  let ty ← mkEq run result
  addDecl (.thmDecl { name := ns ++ `checked, type := ty, value := checked, levelParams := [] })
  let words := (List.range 1932).map (fun j => toString (out.cell 1932 true j))
  IO.FS.writeFile "generated-outputs/oppermann-coarse-compact-profile-cert/CoarseProfileReplay/CompactWidth1932Score333Channel12.txt" (String.intercalate "\n" words ++ "\n")

checkChannel 12

#print axioms checked

end CoarseProfileReplay.CompactWidth1932Score333Channel12
