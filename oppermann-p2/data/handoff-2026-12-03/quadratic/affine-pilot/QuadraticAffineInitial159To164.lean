import OppermannP2.HalfTerminalQuadraticAffineDebit
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open LegendreP2.Elementary (up)
open LegendreP2.Joint.PrimeSegments (scoreAt)

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 0

namespace QuadraticAffineInitial159To164

private def lowLeftWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-low-left.bin" 1216
private def lowRightWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-low-right.bin" 1216
private def mediumLeftWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-medium-left.bin" 96
private def mediumRightWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-medium-right.bin" 96

def lowLeft (k : ℕ) : ℕ := lowLeftWords.get (k-1600)
def lowRight (k : ℕ) : ℕ := lowRightWords.get (k-1600)
def mediumLeft : ℕ → ℕ := mediumLeftWords.get
def mediumRight : ℕ → ℕ := mediumRightWords.get

theorem leftMoment : lowAffineMoment lowLeft+mediumAffineMoment mediumLeft=2971139095916187302729510379461717134822 :=
  fiveReceiptSum% 2971139095916187302729510379461717134822

theorem rightMoment : lowAffineMoment lowRight+mediumAffineMoment mediumRight=3113865214974718747937308196435883607496 :=
  fiveReceiptSum% 3113865214974718747937308196435883607496

namespace Row159

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row159-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (167*lowLeft k+159*lowRight k) 3153421472)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (167*mediumLeft i+159*mediumRight i) 3153421472)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266266624348 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (167*lowLeft k+159*lowRight k) 3153421472 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (167*mediumLeft i+159*mediumRight i) 3153421472 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=167) (b:=159) (h:=3153421472) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266266624348 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row159

namespace Row160

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row160-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (166*lowLeft k+160*lowRight k) 3153846576)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (166*mediumLeft i+160*mediumRight i) 3153846576)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266269066673 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (166*lowLeft k+160*lowRight k) 3153846576 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (166*mediumLeft i+160*mediumRight i) 3153846576 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=166) (b:=160) (h:=3153846576) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266269066673 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row160

namespace Row161

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row161-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (165*lowLeft k+161*lowRight k) 3154271680)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (165*mediumLeft i+161*mediumRight i) 3154271680)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266271508340 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (165*lowLeft k+161*lowRight k) 3154271680 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (165*mediumLeft i+161*mediumRight i) 3154271680 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=165) (b:=161) (h:=3154271680) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266271508340 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row161

namespace Row162

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row162-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (164*lowLeft k+162*lowRight k) 3154696784)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (164*mediumLeft i+162*mediumRight i) 3154696784)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266273949349 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (164*lowLeft k+162*lowRight k) 3154696784 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (164*mediumLeft i+162*mediumRight i) 3154696784 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=164) (b:=162) (h:=3154696784) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266273949349 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row162

namespace Row163

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row163-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (163*lowLeft k+163*lowRight k) 3155121888)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (163*mediumLeft i+163*mediumRight i) 3155121888)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266276389700 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (163*lowLeft k+163*lowRight k) 3155121888 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (163*mediumLeft i+163*mediumRight i) 3155121888 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=163) (b:=163) (h:=3155121888) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266276389700 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row163

namespace Row164

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row164-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (162*lowLeft k+164*lowRight k) 3155546992)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (162*mediumLeft i+164*mediumRight i) 3155546992)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266278829393 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (162*lowLeft k+164*lowRight k) 3155546992 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (162*mediumLeft i+164*mediumRight i) 3155546992 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=162) (b:=164) (h:=3155546992) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266278829393 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row164

#print axioms Row164.initialDebit

end QuadraticAffineInitial159To164
