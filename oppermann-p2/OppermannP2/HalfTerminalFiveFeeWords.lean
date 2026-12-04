import OppermannP2.HalfTerminalFiveRowReplay
import Lean

/-! Read candidate fee and stage words for a finite row. -/

namespace OppermannP2.HalfTerminalFive

open Lean Elab Term

structure FeeWords where
  fees : ℕ
  stages : ℕ

def FeeWords.fee (words : FeeWords) (k : ℕ) : ℕ :=
  (words.fees >>> (64*(k-1664))) % 2^64

def FeeWords.stage (words : FeeWords) (k : ℕ) : ℕ :=
  (words.stages >>> (16*(k-1664))) % 2^16

private def little (data : ByteArray) (offset len : Nat) : Nat :=
  (List.range len).foldl (fun acc k => acc + ((data.get! (offset+k)).toNat <<< (8*k))) 0

private def readWords (data : ByteArray) (offset stride : Nat) : Nat → Nat → Nat
  | _,0 => 0
  | first,1 => little data (offset+stride*first) stride
  | first,k+2 =>
    let half := (k+2)/2
    readWords data offset stride first half +
      (readWords data offset stride (first+half) (k+2-half) <<< (8*stride*half))
termination_by _ k => k
decreasing_by all_goals omega

elab "fiveFeeWords%" path:str len:num : term => do
  let n := len.getNat
  let raw ← IO.FS.readBinFile path.getString
  unless raw.size=10*n do throwError "incorrect five-column row input length"
  let fees := mkRawNatLit (readWords raw 0 8 0 n)
  let stages := mkRawNatLit (readWords raw (8*n) 2 0 n)
  return mkApp2 (mkConst ``FeeWords.mk) fees stages

end OppermannP2.HalfTerminalFive
