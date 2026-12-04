import OppermannP2.HalfTerminalQuadraticAffineDebit
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open LegendreP2.Elementary (up)
open LegendreP2.Joint.PrimeSegments (scoreAt)

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 0

namespace QuadraticAffineInitial324To326

private def lowLeftWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-low-left.bin" 1216
private def lowRightWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-low-right.bin" 1216
private def mediumLeftWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-medium-left.bin" 96
private def mediumRightWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-medium-right.bin" 96

def lowLeft (k : ℕ) : ℕ := lowLeftWords.get (k-1600)
def lowRight (k : ℕ) : ℕ := lowRightWords.get (k-1600)
def mediumLeft : ℕ → ℕ := mediumLeftWords.get
def mediumRight : ℕ → ℕ := mediumRightWords.get

theorem leftMoment : lowAffineMoment lowLeft+mediumAffineMoment mediumLeft=2971139095916187302729510379461717134822 :=
  fiveReceiptSum% 2971139095916187302729510379461717134822

theorem rightMoment : lowAffineMoment lowRight+mediumAffineMoment mediumRight=3113865214974718747937308196435883607496 :=
  fiveReceiptSum% 3113865214974718747937308196435883607496

namespace Row324

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-row324-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (2*lowLeft k+324*lowRight k) 3223563632)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (2*mediumLeft i+324*mediumRight i) 3223563632)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266660892552 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (2*lowLeft k+324*lowRight k) 3223563632 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (2*mediumLeft i+324*mediumRight i) 3223563632 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=2) (b:=324) (h:=3223563632) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266660892552 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row324

namespace Row325

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-row325-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (1*lowLeft k+325*lowRight k) 3223988736)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (1*mediumLeft i+325*mediumRight i) 3223988736)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266663229754 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (1*lowLeft k+325*lowRight k) 3223988736 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (1*mediumLeft i+325*mediumRight i) 3223988736 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=1) (b:=325) (h:=3223988736) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266663229754 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row325

namespace Row326

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-row326-initial.bin" 1600
def fee (k : ℕ) : ℕ := original.get (k-1600)

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (0*lowLeft k+326*lowRight k) 3224413840)) 1600 1216=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (0*mediumLeft i+326*mediumRight i) 3224413840)) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord fee+middleWord fee≤266665566340 := by
  have low (k : ℕ) (first : 1600≤k) (last : k < 2816) :
      fee k≤up (0*lowLeft k+326*lowRight k) 3224413840 :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))
  have middle (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (0*mediumLeft i+326*mediumRight i) 3224413840 :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := initial_endpoint_budget fee lowLeft lowRight mediumLeft mediumRight
    (a:=0) (b:=326) (h:=3224413840) (by decide) low middle
  rw [leftMoment,rightMoment] at bound
  have realBound : ((lowWord fee+middleWord fee:ℕ):ℝ)≤266665566340 := bound.trans (by norm_num)
  exact_mod_cast realBound

end Row326

#print axioms Row326.initialDebit

end QuadraticAffineInitial324To326
