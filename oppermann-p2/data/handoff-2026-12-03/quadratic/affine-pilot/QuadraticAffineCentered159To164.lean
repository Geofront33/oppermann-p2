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

namespace QuadraticAffineCentered159To164

private def leftWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-centered-left.bin" 6037
private def rightWords : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-centered-right.bin" 6037
def left (k : ℕ) : ℕ := leftWords.get (k-3200)
def right (k : ℕ) : ℕ := rightWords.get (k-3200)

theorem leftMoment : absoluteCenteredMoment 3200 6036 left=1634160483184258673940811976705684127 :=
  fiveReceiptSum% 1634160483184258673940811976705684127

theorem rightMoment : absoluteCenteredMoment 3200 6036 right=1705134454756172373162567518942494688 :=
  fiveReceiptSum% 1705134454756172373162567518942494688

namespace Row159

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row159-centered.bin" 6038
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (167*left k+159*right k) 3153421472

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6037=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9236) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9236 (cap 9236) (fee 9237)=11683229 :=
  fiveReceiptSum% 11683229

theorem centeredDebit : (∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9236 (cap 9236) (fee 9237)≤172529457959 := by
  have bound := affine_centered_budget left right (first:=3200) (count:=6036)
    (a:=167) (b:=159) (h:=3153421472) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172517774730 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row159

namespace Row160

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row160-centered.bin" 6038
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (166*left k+160*right k) 3153846576

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6037=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9236) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9236 (cap 9236) (fee 9237)=11681912 :=
  fiveReceiptSum% 11681912

theorem centeredDebit : (∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9236 (cap 9236) (fee 9237)≤172528707077 := by
  have bound := affine_centered_budget left right (first:=3200) (count:=6036)
    (a:=166) (b:=160) (h:=3153846576) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172517025165 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row160

namespace Row161

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row161-centered.bin" 6038
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (165*left k+161*right k) 3154271680

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6037=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9236) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9236 (cap 9236) (fee 9237)=11680660 :=
  fiveReceiptSum% 11680660

theorem centeredDebit : (∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9236 (cap 9236) (fee 9237)≤172527956461 := by
  have bound := affine_centered_budget left right (first:=3200) (count:=6036)
    (a:=165) (b:=161) (h:=3154271680) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172516275801 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row161

namespace Row162

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row162-centered.bin" 6038
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (164*left k+162*right k) 3154696784

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6037=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9236) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9236 (cap 9236) (fee 9237)=11679280 :=
  fiveReceiptSum% 11679280

theorem centeredDebit : (∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9236 (cap 9236) (fee 9237)≤172527205920 := by
  have bound := affine_centered_budget left right (first:=3200) (count:=6036)
    (a:=164) (b:=162) (h:=3154696784) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172515526640 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row162

namespace Row163

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row163-centered.bin" 6038
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (163*left k+163*right k) 3155121888

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6037=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9236) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9236 (cap 9236) (fee 9237)=11677965 :=
  fiveReceiptSum% 11677965

theorem centeredDebit : (∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9236 (cap 9236) (fee 9237)≤172526455645 := by
  have bound := affine_centered_budget left right (first:=3200) (count:=6036)
    (a:=163) (b:=163) (h:=3155121888) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172514777680 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row163

namespace Row164

private def original : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/quadratic/affine-pilot/quadratic-row164-centered.bin" 6038
def fee (k : ℕ) : ℕ := original.get (k-3200)
def cap (k : ℕ) : ℕ := up (162*left k+164*right k) 3155546992

private theorem capCheck : checkRange (fun k => decide (fee k≤cap k)) 3200 6037=true :=
  fiveReceiptTrue%

theorem relaxedQuote (k : ℕ) (first : 3200≤k) (last : k≤9236) : fee k≤cap k :=
  of_decide_eq_true (List.all_eq_true.mp capCheck k (List.mem_range'_1.mpr ⟨first,by omega⟩))

private theorem boundaryCost : centeredFee 9236 (cap 9236) (fee 9237)=11676713 :=
  fiveReceiptSum% 11676713

theorem centeredDebit : (∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1))) +
    centeredFee 9236 (cap 9236) (fee 9237)≤172525705636 := by
  have bound := affine_centered_budget left right (first:=3200) (count:=6036)
    (a:=162) (b:=164) (h:=3155546992) (by decide) (by decide)
  rw [leftMoment,rightMoment] at bound
  rw [boundaryCost]
  have realBound : ((∑ i∈range 6036, centeredFee (3200+i) (cap (3200+i)) (cap (3200+i+1)):ℕ):ℝ)≤
      172514028923 := bound.trans (by norm_num [affineMomentScale])
  exact Nat.add_le_add_right (by exact_mod_cast realBound) _

end Row164

#print axioms Row164.relaxedQuote
#print axioms Row164.centeredDebit

end QuadraticAffineCentered159To164
