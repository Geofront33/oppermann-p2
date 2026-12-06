import OppermannP2.HalfTerminalSharedHardReplay

/-! Load proposed hard checkpoints and verify each adjacent pair in the kernel. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.HardColumns

open Lean Meta Elab Command
open LegendreP2 FiniteSieve
open FiniteSieve.Packed (Pair)

set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

private partial def pack (read : ℕ → ℕ) (start count : ℕ) : ℕ :=
  if count ≤ 16 then
    (List.range count).foldl (fun word i => word + (read (start+i) <<< (SimdWords.width*i))) 0
  else
    let first := count/2
    pack read start first + (pack read (start+first) (count-first) <<< (SimdWords.width*first))

private def load (path : System.FilePath) : IO Expr := do
  let binary ← IO.FS.readBinFile path
  let length := terminalHigh+1
  unless binary.size=16*length do throw (IO.userError s!"wrong hard columns size in {path}")
  let read (i : ℕ) : ℕ := (List.range 8).foldl
    (fun value j => value+(binary[8*i+j]!.toNat <<< (8*j))) 0
  let hi := pack read 0 length
  let lo := pack read length length
  return mkApp2 (mkConst ``Pair.mk) (mkRawNatLit hi) (mkRawNatLit lo)

private def putDef (name : Name) (type value : Expr) : TermElabM Expr := do
  addDecl (.defnDecl {name,type,value,levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst name

private def putTheorem (name : Name) (type value : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  return mkConst name

elab "hardFrame%" path:str : term => load path.getString

elab "sharedHardBatch%" path:str first:num count:num " from " input:term : command => liftTermElabM do
  let first := first.getNat
  let count := count.getNat
  unless 0 < count && first+count≤2708 do throwError "invalid shared hard stage span"
  let dir := System.FilePath.mk path.getString
  let stem ← getCurrNamespace
  let pairType := mkConst ``Pair
  let base ← Term.elabTermAndSynthesize input pairType
  let mut before := base
  let mut outputs := #[]
  let mut checked := #[]
  for i in [:count] do
    let stage := first+i+1
    let file := dir / s!"{stage}.hard"
    let after ← putDef (stem ++ Name.mkSimple s!"frame{stage}") pairType (← load file)
    let lhs := mkApp2 (mkConst ``update) (mkNatLit (stage-1)) before
    let rhs := mkApp2 (mkConst ``Option.some [.zero]) pairType after
    let proof ← putTheorem (stem ++ Name.mkSimple s!"checked{stage}") (← mkEq lhs rhs) (← mkEqRefl rhs)
    outputs := outputs.push after
    checked := checked.push proof
    before := after
    logInfo m!"Checked hard columns at stage {stage}."
  let listType := mkApp (mkConst ``List [.zero]) pairType
  let frames ← putDef (stem ++ `frames) listType (← mkListLit pairType outputs.toList)
  let mut proof := mkConst ``True.intro
  for next in checked.toList.reverse do
    proof ← mkAppM ``And.intro #[next,proof]
  let goal := mkApp3 (mkConst ``Verified) (mkNatLit first) base frames
  let _ ← putTheorem (stem ++ `checked) goal proof

end OppermannP2.HalfTerminalQuadratic.Shared.HardColumns
