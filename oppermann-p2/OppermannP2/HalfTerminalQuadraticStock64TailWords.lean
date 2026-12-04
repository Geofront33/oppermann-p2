import OppermannP2.HalfTerminalQuadraticStockTailAffine
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified

/-! One stock64 tail tape for both physical readout and budget arithmetic. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term
open LegendreP2.Elementary (up)
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

private def little (data : ByteArray) (offset bytes : ℕ) : ℕ :=
  (List.range bytes).foldl (fun word i => word + (data[offset+i]!.toNat <<< (8*i))) 0

elab "stock64TailWords%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock64 source directory"
  let archive := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64"
  let data ← IO.FS.readBinFile (archive / "common-tail.bin")
  let count := 22238
  unless data.size = 4+20*count && little data 0 2 = 10950 && little data 2 2 = 33188 do
    throwError "incorrect stock64 tail tape dimensions"
  let mut packed := ByteArray.empty
  for i in [:count] do
    let atByte := 4+20*i
    let stageOffset := little data atByte 4
    let offset := stageOffset >>> 16
    let hard := little data (atByte+4) 8
    let mark := little data (atByte+12) 8
    let intercept := mark+offset*hard
    unless hard < 2^63 && mark < 2^63 && intercept < 2^64 do
      throwError "unexpected stock64 tail sign or size at relative address {i}"
    for word in [intercept, hard] do
      for j in [:8] do
        packed := packed.push (UInt8.ofNat (word >>> (8*j)))
    for j in [:4] do
      packed := packed.push (UInt8.ofNat (stageOffset >>> (8*j)))
  -- Four 160-bit records fit in each 640-bit lane.
  let lanes := (count+3)/4
  for _ in [:80*lanes-packed.size] do
    packed := packed.push 0
  return treeExpr packed 0 lanes

private def tailWords : WordTree := stock64TailWords%

private def tailWord (i : ℕ) : ℕ := tailWords.lookup (i/4) >>> (160*(i%4))

/-- Coefficients are indexed relative to physical query address 10950. -/
def tailIntercept (i : ℕ) : ℕ := tailWord i &&& (2^64-1)
def tailSlope (i : ℕ) : ℕ := (tailWord i >>> 64) &&& (2^64-1)
def tailStage (query : ℕ) : ℕ := (tailWord (query-10950) >>> 128) &&& (2^16-1)
def tailOffset (query : ℕ) : ℕ := (tailWord (query-10950) >>> 144) &&& (2^16-1)

def tailLine (query : ℕ) : StockTailAffine.Line :=
  ⟨query+tailOffset query, tailSlope (query-10950),
    (tailIntercept (query-10950):ℤ)-(tailOffset query:ℤ)*tailSlope (query-10950)⟩

theorem tailLine_raw (query span : ℕ) :
    (tailLine query).raw query span =
      ((tailIntercept (query-10950)+span*tailSlope (query-10950):ℕ):ℤ) := by
  unfold tailLine StockTailAffine.Line.raw StockTailAffine.Line.intercept
  push_cast
  ring

theorem tailLine_fee (lo hi k : ℕ) :
    (tailLine (feeAddress lo k 0)).fee lo hi k =
      up (tailIntercept (feeAddress lo k 0-10950)+(hi-lo)*tailSlope (feeAddress lo k 0-10950)) (hi-400) := by
  simp only [StockTailAffine.Line.fee, tailLine_raw, Int.toNat_natCast]

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
