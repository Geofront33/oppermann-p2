import OppermannP2.HalfTerminalQuadraticAffineCentered
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalQuadratic OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace QuadraticAffineCentered324To326

private def leftWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-centered-left.bin" 6036
private def rightWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-centered-right.bin" 6036
def left (k : ℕ) : ℕ := leftWords.get (k-3200)
def right (k : ℕ) : ℕ := rightWords.get (k-3200)

theorem leftMoment : absoluteCenteredMoment 3200 6035 left=1636859899718658394730880022655061620 :=
  fiveReceiptSum% 1636859899718658394730880022655061620

theorem rightMoment : absoluteCenteredMoment 3200 6035 right=1705231456998901320070001227675599415 :=
  fiveReceiptSum% 1705231456998901320070001227675599415

namespace Row324

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-row324-centered.bin" 6037
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (2*left k+324*right k) 3223563632

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6036=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9235) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9235 (cap 9235) (fee 9236)=11474646 :=
  fiveReceiptSum% 11474646

theorem centeredDebit : (∑ i∈range 6035, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9235 (cap 9235) (fee 9236)≤172419664366 := by
  have bound := affine_centered_budget_tight left right (first:=3200) (count:=6035)
    (a:=2) (b:=324) (h:=3223563632) (by decide) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6035, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172408189720 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row324

namespace Row325

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-row325-centered.bin" 6037
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (1*left k+325*right k) 3223988736

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6036=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9235) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9235 (cap 9235) (fee 9236)=11472534 :=
  fiveReceiptSum% 11472534

theorem centeredDebit : (∑ i∈range 6035, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9235 (cap 9235) (fee 9236)≤172418136242 := by
  have bound := affine_centered_budget_tight left right (first:=3200) (count:=6035)
    (a:=1) (b:=325) (h:=3223988736) (by decide) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6035, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172406663708 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row325

namespace Row326

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/mix-b-tight-lean/quadratic-row326-centered.bin" 6037
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (0*left k+326*right k) 3224413840

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6036=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9235) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9235 (cap 9235) (fee 9236)=11469422 :=
  fiveReceiptSum% 11469422

theorem centeredDebit : (∑ i∈range 6035, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9235 (cap 9235) (fee 9236)≤172416607520 := by
  have bound := affine_centered_budget_tight left right (first:=3200) (count:=6035)
    (a:=0) (b:=326) (h:=3224413840) (by decide) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6035, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172405138098 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row326

#print axioms Row326.relaxedQuote
#print axioms Row326.centeredDebit

end QuadraticAffineCentered324To326
