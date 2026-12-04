import OppermannP2.HalfTerminalFivePackedCompute
import Lean

/-! Load checkpoint proposals as numerals and let the kernel compute each transition. -/

namespace OppermannP2.HalfTerminalFive

open Lean Meta Elab Term Command
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (splat)

set_option compiler.relaxedMetaCheck true

private def signedWord (data : ByteArray) (offset : Nat) : Int :=
  let word := (List.range 8).foldl
    (fun acc k => acc + ((data.get! (offset+k)).toNat <<< (8*k))) 0
  if word < 2^63 then word else (word:Int)-2^64

private def packedPart (data : ByteArray) (offset lane : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | first, 1 =>
    let value := signedWord data (offset+8*first)
    (if lane=0 then value else if lane=1 then -value else (2^72:Int)+value).toNat
  | first, k+2 =>
    let half := (k+2)/2
    packedPart data offset lane first half +
      (packedPart data offset lane (first+half) (k+2-half) <<< (160*half))
termination_by _ k => k
decreasing_by all_goals omega

private def readCheckpoint (file : String) : IO Lean.Expr := do
  let data ← IO.FS.readBinFile file
  let count := 34048
  if data.size != 5*count*8 then throw (IO.userError "incorrect five-column checkpoint length")
  let lane := fun j =>
    let body := packedPart data (j*count*8) j 0 count
    let padding := splat 128 (2^72) <<< (160*count)
    mkRawNatLit (body + if j<2 then 0 else padding)
  let pair := fun a b => mkApp2 (mkConst ``Pair.mk) (lane a) (lane b)
  return mkApp3 (mkConst ``PackedState.mk) (pair 0 1) (pair 2 3) (lane 4)

elab "fiveCheckpoint%" path:str : term => readCheckpoint path.getString

elab "checkFive%" name:ident value:term " against " expected:ident : command =>
  liftTermElabM do
    let e ← elabTermEnsuringType value (mkApp (mkConst ``Option [.zero]) (mkConst ``PackedState))
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let checked ← realizeGlobalConstNoOverloadWithInfo expected
    let rhs := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``PackedState) (mkConst checked)
    let type ← mkEq e rhs
    try
      addDecl (.thmDecl {name:=(←getCurrNamespace) ++ name.getId,levelParams:=[],type,value:=←mkEqRefl rhs})
      logInfo m!"Checked {name.getId}"
    catch error =>
      let message ← error.toMessageData.toString
      throwError "could not check checkpoint: {String.Pos.Raw.extract message ⟨0⟩ ⟨min 320 message.utf8ByteSize⟩}"

end OppermannP2.HalfTerminalFive
