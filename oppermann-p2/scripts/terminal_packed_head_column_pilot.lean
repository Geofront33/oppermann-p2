import TerminalPackedPilot.Physical
import OppermannP2.HalfTerminalQuadraticGapHeadWindow

namespace OppermannPackedStagePilot

open Lean Elab Term OppermannP2.HalfTerminalQuadratic
open LegendreP2.Elementary (up)
open LegendreP2.FiniteSieve.SimdWords (mix mix_get)
open LegendreP2.Joint.Packed (view)
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

private def inputValue (bytes : ByteArray) (i : ℕ) : ℕ :=
  (List.range 8).foldl (fun word j => word+(bytes[8*i+j]!.toNat <<< (8*j))) 0

elab "headSampleWord%" mode:ident : term => do
  let bytes ← IO.FS.readBinFile "data/handoff-2026-12-03/quadratic/common-head-1604.bin"
  unless bytes.size=8*327 do throwError "incorrect head sample size"
  let packed := if mode.getId == `raw then
    (List.range 327).foldl (fun word i => word+(inputValue bytes i <<< (64*i))) 0
  else
    (List.range 653).foldl (fun word i =>
      let cap := if i%2=0 then inputValue bytes (326-i/2) else 2^68
      word+((2^72+cap) <<< (160*i))) 0
  return mkRawNatLit packed

private def rawSample : ℕ := headSampleWord% raw
private def capSample : ℕ := headSampleWord% caps
private def rawAt (i : ℕ) : ℕ := (rawSample >>> (64*i)) % 2^64
private def limitAt (i : Fin 327) : ℕ := up (rawAt i.val) (Gap.rowHi i-472)
private def sampleCoordinates : ℕ := mix 653 coordinate 0

private theorem coordsAt (j : ℕ) (fits : j < 653) : view sampleCoordinates j=j := by
  unfold sampleCoordinates view
  rw [mix_get,ite_eq_left fits]
  exact coordinates j (by omega)

private def matchingCaps : Bool :=
  (List.range 327).all fun i => decide (view capSample (2*(326-i))=(rawAt i:ℤ))

private theorem checkedCaps : matchingCaps=true := by decide +kernel

private theorem capsAt (i : Fin 327) : view capSample (gapHeadLane i)=(rawAt i.val:ℤ) :=
  of_decide_eq_true (List.all_eq_true.mp checkedCaps _ (List.mem_range.mpr i.isLt))

private noncomputable def packedCheck : Bool :=
  second.checkSpanWindow 653 sampleCoordinates (gapHeadFirstAddress 1604/2)
    (4+gapHeadOffset 1604) capSample == some true

private noncomputable def scalarCheck : Bool :=
  (List.range 327).all fun i =>
    decide (rawOffer second.read (gapHeadFirstAddress 1604+4*(326-i)) (4+gapHeadOffset 1604) ≤ (rawAt i:ℤ))

elab "profileHeadCheck%" label:str : term <= expected => do
  let started ← IO.monoNanosNow
  let accepted ← checkReceiptEquality expected (mkConst ``Bool.true)
  let elapsed := (← IO.monoNanosNow)-started
  logInfo m!"{label.getString}: {elapsed/1000} microseconds"
  return accepted

private theorem packedAccepted : packedCheck=true := profileHeadCheck% "Packed window"
private theorem scalarAccepted : scalarCheck=true := profileHeadCheck% "Separate lane comparisons"

theorem head_column_checked :
    second.checkSpanWindow 653 sampleCoordinates (gapHeadFirstAddress 1604/2)
      (4+gapHeadOffset 1604) capSample=some true :=
  beq_iff_eq.mp packedAccepted

theorem head_column_quotes (i : Fin 327) :
    roundedOffer second.read (Gap.rowLo i) (Gap.rowHi i) 1604 (gapHeadOffset 1604) ≤ limitAt i := by
  apply gap_head_quote_of_window coordsAt head_column_checked
  rw [capsAt]
  have height : 0 < Gap.rowHi i-472 := by unfold Gap.rowHi; omega
  have rounds : rawAt i.val ≤ (Gap.rowHi i-472)*limitAt i := (ceilDiv_le_iff_le_mul height).mp le_rfl
  exact_mod_cast rounds

#print axioms head_column_checked
#print axioms head_column_quotes

end OppermannPackedStagePilot
