import OppermannP2.HalfTerminalFiveSharedMiddleBudget

/-! Combine the exact low-score fees with the two shared Abel budgets. -/

namespace OppermannP2.HalfTerminalFive.SharedMiddlePilot

open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee centeredSuffix lowWord middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget
open private sum_range_eq_word from OppermannP2.HalfTerminalFiveMomentReceipts
open HalfTerminalQuadratic (lowWord_eq_bank lowWordFromBank)

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 550000

private theorem suffix_split (fee : ℕ → ℕ) (a b c : ℕ) (last : fee (3200+a+b+c)=0) :
    centeredSuffix (a+b+c) fee =
      (∑ j∈range a, centeredFee (3200+j) (fee (3200+j)) (fee (3200+j+1))) +
      (∑ j∈range b, centeredFee (3200+a+j) (fee (3200+a+j)) (fee (3200+a+j+1))) +
      ∑ j∈range c, centeredFee (3200+a+b+j) (fee (3200+a+b+j)) (fee (3200+a+b+j+1)) := by
  unfold centeredSuffix
  have uncut : (∑ j∈range (a+b+c), centeredFee (3200+j)
      (if j<a+b+c then fee (3200+j) else 0)
      (if j+1<a+b+c then fee (3200+(j+1)) else 0)) =
      ∑ j∈range (a+b+c), centeredFee (3200+j) (fee (3200+j)) (fee (3200+j+1)) := by
    apply sum_congr rfl
    intro j member
    have live := mem_range.mp member
    rw [ite_eq_left live,←Nat.add_assoc]
    by_cases next : j+1<a+b+c
    · exact congrArg _ (ite_eq_left next)
    · rw [ite_eq_right next,show 3200+j+1=3200+a+b+c by omega,last]
  rw [uncut, sum_range_add, sum_range_add]
  simp only [Nat.add_assoc]

def fees (head : FeeBlocks) (d k : ℕ) : ℕ :=
  if k<4449+d then head.fee k
  else if k<8545+d then up (bandCeiling (k-(4449+d))) (26208+d)
  else up (SharedTailWide.ceiling (k-(8545+d))) (26208+d)

private def headTerm (head : FeeBlocks) (d i : ℕ) : ℕ :=
  centeredFee (3200+i) (fees head d (3200+i)) (fees head d (3200+i+1))

theorem debit_of_bounds (head : FeeBlocks) (d low medium exactHead : ℕ)
    (shift : d=0 ∨ d=16 ∨ d=32 ∨ d=48)
    (first : lowWord (fun k => if k<1664 then 0 else fees head d k)=low)
    (second : middleWord (fees head d)=medium)
    (third : receiptPart 0 (1249+d) (headTerm head d)=exactHead) :
    (centeredDebit (26208+d) (fees head d):ℝ) ≤ low+medium+exactHead+price (26208+d) d+
      sharedTailBudget SharedTailWide.words 17663 (26208+d) (624+d) := by
  have last : fees head d (3200+(1249+d)+4096+17663)=0 := by
    unfold fees SharedTailWide.ceiling
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      show 3200+(1249+d)+4096+17663-(8545+d)=17663 by omega,ite_eq_right (by decide)]
    exact Nat.eq_zero_of_le_zero ((ceilDiv_le_iff_le_mul (by omega)).mpr (by simp))
  have middle (j : ℕ) (bound : j≤4096) : fees head d (4449+j+d)=up (bandCeiling j) (26208+d) := by
    unfold fees
    rw [ite_eq_right (by omega)]
    by_cases live : j<4096
    · rw [ite_eq_left (by omega),show 4449+j+d-(4449+d)=j by omega]
    · have final : j=4096 := by omega
      subst j
      rw [ite_eq_right (by omega),show 4449+4096+d-(8545+d)=0 by omega,bandCeiling,ite_eq_right (by decide)]
  have tail (j : ℕ) : fees head d (8545+j+d)=up (SharedTailWide.ceiling j) (26208+d) := by
    unfold fees
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show 8545+j+d-(8545+d)=j by omega]
  rw [centeredDebit,centeredDebitFrom,first,second,
    show 26208+d-3200=(1249+d)+4096+17663 by omega,suffix_split _ _ _ _ last]
  have exactPrefix : (∑ j∈range (1249+d), headTerm head d j)=exactHead :=
    (sum_range_eq_word _ _).trans third
  have midTerms :
      (∑ j∈range 4096, centeredFee (3200+(1249+d)+j)
        (fees head d (3200+(1249+d)+j)) (fees head d (3200+(1249+d)+j+1))) =
      ∑ j∈range 4096, centeredFee (4449+j+d) (up (bandCeiling j) (26208+d))
        (up (bandCeiling (j+1)) (26208+d)) := by
    apply sum_congr rfl
    intro j member
    have live := mem_range.mp member
    rw [show 3200+(1249+d)+j=4449+j+d by omega,
      show 4449+j+d+1=4449+(j+1)+d by omega,middle _ (by omega),middle _ (by omega)]
  have tailTerms :
      (∑ j∈range 17663, centeredFee (3200+(1249+d)+4096+j)
        (fees head d (3200+(1249+d)+4096+j)) (fees head d (3200+(1249+d)+4096+j+1))) =
      ∑ j∈range 17663, centeredFee (7921+j+(624+d)) (up (SharedTailWide.ceiling j) (26208+d))
        (up (SharedTailWide.ceiling (j+1)) (26208+d)) := by
    apply sum_congr rfl
    intro j _
    rw [show 3200+(1249+d)+4096+j=8545+j+d by omega,
      show 8545+j+d+1=8545+(j+1)+d by omega,tail,tail]
    rw [show 8545+j+d=7921+j+(624+d) by omega]
  change (((low+medium)+((∑ j∈range (1249+d), headTerm head d j)+_+_):ℕ):ℝ) ≤ _
  rw [exactPrefix,midTerms,tailTerms]
  have midBound := cost_le_price (h:=26208+d) (by omega) shift
  have tailBound := SharedTailWide.fee_budget (h:=26208+d) (d:=624+d) (by omega) (by omega)
  simp only [Nat.cast_add,Nat.cast_sum] at *
  simpa only [←add_assoc] using
    (add_le_add (add_le_add (le_refl ((low:ℝ)+medium+exactHead)) midBound) tailBound)

def head39 : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-middle/row39-head.bin" 2785

private theorem low39 : lowWord (fun k => if k<1664 then 0 else fees head39 0 k)=207840565802 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else fees head39 0 k)=207840565802 from
      fiveReceiptSum% 207840565802)

private theorem medium39 : middleWord (fees head39 0)=35695385555 := fiveReceiptSum% 35695385555

private theorem centered39 : receiptPart 0 1249 (headTerm head39 0)=72936525199 :=
  fiveMomentPart% 1249, headTerm head39 0, "data/handoff-2026-12-03/five/shared-middle/row39-head-chunks.txt", 0

theorem debit39 : centeredDebit 26208 (fees head39 0)≤529333760555 := by
  have bound := debit_of_bounds head39 0 207840565802 35695385555 72936525199
    (by decide) low39 medium39 centered39
  have middle : price 26208 0 ≤ 92463208630 := four_prices.1
  have tail : sharedTailBudget SharedTailWide.words 17663 26208 624≤120398075369 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have realBound : (centeredDebit 26208 (fees head39 0):ℝ)≤529333760555 := by
    refine bound.trans ((add_le_add
      (add_le_add (le_refl ((207840565802:ℝ)+35695385555+72936525199)) middle) tail).trans ?_)
    norm_num
  exact_mod_cast realBound

def head40 : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-middle/row40-head.bin" 2801

private theorem low40 : lowWord (fun k => if k<1664 then 0 else fees head40 16 k)=207850276557 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else fees head40 16 k)=207850276557 from
      fiveReceiptSum% 207850276557)

private theorem medium40 : middleWord (fees head40 16)=35697335701 := fiveReceiptSum% 35697335701

private theorem centered40 : receiptPart 0 1265 (headTerm head40 16)=73606590989 :=
  fiveMomentPart% 1265, headTerm head40 16, "data/handoff-2026-12-03/five/shared-middle/row40-head-chunks.txt", 0

theorem debit40 : centeredDebit 26224 (fees head40 16)≤529495346190 := by
  have bound := debit_of_bounds head40 16 207850276557 35697335701 73606590989
    (by decide) low40 medium40 centered40
  have middle : price 26224 16 ≤ 92157077234 := four_prices.2.1
  have tail : sharedTailBudget SharedTailWide.words 17663 26224 640≤120184065709 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have realBound : (centeredDebit 26224 (fees head40 16):ℝ)≤529495346190 := by
    refine bound.trans ((add_le_add
      (add_le_add (le_refl ((207850276557:ℝ)+35697335701+73606590989)) middle) tail).trans ?_)
    norm_num
  exact_mod_cast realBound

def head41 : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-middle/row41-head.bin" 2817

private theorem low41 : lowWord (fun k => if k<1664 then 0 else fees head41 32 k)=207859975433 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else fees head41 32 k)=207859975433 from
      fiveReceiptSum% 207859975433)

private theorem medium41 : middleWord (fees head41 32)=35699283489 := fiveReceiptSum% 35699283489

private theorem centered41 : receiptPart 0 1281 (headTerm head41 32)=74271925125 :=
  fiveMomentPart% 1281, headTerm head41 32, "data/handoff-2026-12-03/five/shared-middle/row41-head-chunks.txt", 0

theorem debit41 : centeredDebit 26240 (fees head41 32)≤529654569131 := by
  have bound := debit_of_bounds head41 32 207859975433 35699283489 74271925125
    (by decide) low41 medium41 centered41
  have middle : price 26240 32 ≤ 91852710581 := four_prices.2.2.1
  have tail : sharedTailBudget SharedTailWide.words 17663 26240 656≤119970674503 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have realBound : (centeredDebit 26240 (fees head41 32):ℝ)≤529654569131 := by
    refine bound.trans ((add_le_add
      (add_le_add (le_refl ((207859975433:ℝ)+35699283489+74271925125)) middle) tail).trans ?_)
    norm_num
  exact_mod_cast realBound

def head42 : FeeBlocks := fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-middle/row42-head.bin" 2833

private theorem low42 : lowWord (fun k => if k<1664 then 0 else fees head42 48 k)=207869662512 :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else fees head42 48 k)=207869662512 from
      fiveReceiptSum% 207869662512)

private theorem medium42 : middleWord (fees head42 48)=35701228896 := fiveReceiptSum% 35701228896

private theorem centered42 : receiptPart 0 1297 (headTerm head42 48)=74932562550 :=
  fiveMomentPart% 1297, headTerm head42 48, "data/handoff-2026-12-03/five/shared-middle/row42-head-chunks.txt", 0

theorem debit42 : centeredDebit 26256 (fees head42 48)≤529811446598 := by
  have bound := debit_of_bounds head42 48 207869662512 35701228896 74932562550
    (by decide) low42 medium42 centered42
  have middle : price 26256 48 ≤ 91550093485 := four_prices.2.2.2
  have tail : sharedTailBudget SharedTailWide.words 17663 26256 672≤119757899155 := by
    norm_num [sharedTailBudget,momentBudget,SharedTailWide.words,receiptWord,momentScale]
  have realBound : (centeredDebit 26256 (fees head42 48):ℝ)≤529811446598 := by
    refine bound.trans ((add_le_add
      (add_le_add (le_refl ((207869662512:ℝ)+35701228896+74932562550)) middle) tail).trans ?_)
    norm_num
  exact_mod_cast realBound

#print axioms debit_of_bounds
#print axioms debit39
#print axioms debit40
#print axioms debit41
#print axioms debit42

end OppermannP2.HalfTerminalFive.SharedMiddlePilot
