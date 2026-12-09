import LegendreP2.ProofNumeral

/-! Load little-endian words as numerals for kernel-checkable certificates. -/

open Lean Elab Term

private def readLE (bytes : ByteArray) : Nat → Nat → Nat
  | _, 0 => 0
  | start, fuel+1 =>
    if fuel = 0 then bytes[start]!.toNat else
    let half := (fuel+1)/2
    readLE bytes start half + (readLE bytes (start+half) ((fuel+1)-half) <<< (8*half))
termination_by _ len => len
decreasing_by all_goals omega

elab "sharedWord%" file:str : term => do
  let bytes ← IO.FS.readBinFile (System.FilePath.mk file.getString)
  return LegendreP2.ProofNumeral.encode (readLE bytes 0 bytes.size) 16384
