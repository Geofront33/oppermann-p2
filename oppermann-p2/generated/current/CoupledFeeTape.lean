import SharpCenteredRows
import Lean

/-! Compact input for the existing 128-score pricing packets. -/

namespace OppermannP2.CoupledFee

open Lean Meta Elab Term
open HalfTerminalQuadratic.SharpPacket (Prices)

private def packPage (bytes : ByteArray) (start count : Nat) : Nat :=
  (List.range count).foldl (fun page i =>
    let fee := (List.range 8).foldl
      (fun acc j => acc + (bytes[(start+i)*8+j]!.toNat <<< (8*j))) 0
    page + (fee <<< (160*i))) 0

/-- Each file contains one little-endian u64 for every score in [1792,height).
The next fee is part of each tail packet, and the final sentinel is zero. -/
elab "coupledFeeTape%" path:str height:num : term => do
  let height := height.getNat
  unless 3200 < height do throwError "coupled fee height must exceed 3200"
  let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
  let raw ← IO.FS.readBinFile (directory / path.getString)
  unless raw.size == (height-1792)*8 do throwError "incorrect coupled fee tape length"
  let tailCount := (height-3200+127)/128
  let head := (List.range 11).map fun i => mkRawNatLit (packPage raw (128*i) 128)
  let tail := (List.range tailCount).map fun i =>
    let start := 3200+128*i
    let count := min 129 (height-start)
    mkRawNatLit (packPage raw (start-1792) count)
  return mkApp2 (mkConst ``Prices.mk) (← mkArrayLit (mkConst ``Nat) head)
    (← mkArrayLit (mkConst ``Nat) tail)

end OppermannP2.CoupledFee
