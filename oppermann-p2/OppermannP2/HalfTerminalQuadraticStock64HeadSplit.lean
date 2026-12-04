import OppermannP2.HalfTerminalQuadraticStock64Prefix
import OppermannP2.HalfTerminalQuadraticStock64TailBudget
import OppermannP2.HalfTerminalBankReplay

/-! Charge the exact archived prefix separately from the replacement fees.
The Abel variation at 5632 crosses the boundary and is charged once. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open LegendreP2.Elementary (up)
open LegendreP2.Joint.PrimeSegments (scoreAt)

set_option Elab.async false

def prefixSubtotal (i : Fin 99) : ℕ :=
  lowWordFromBank (prefixFee i)+middleWord (prefixFee i)+
    (∑ j ∈ range 2432, centeredFeeSharperLower (3200+j) (prefixFee i (3200+j)) (prefixFee i (3201+j)))+
    up (prefixFee i 5632*incNumerator 5632) (incDenominator 5632)

def prefixSeam (left right : ℕ) : ℕ :=
  up ((left-right)*centeredUpperTicks 5633) centeredPrecision+
  up (right-left) (centeredLowerDivisor 5633)

def middleHeadCharge (fee : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (tailStart-5633), centeredFeeSharperLower (5633+j) (fee (5633+j)) (fee (5634+j))

theorem headCharge_split (i : Fin 99) {fee : ℕ → ℕ}
    (samePrefix : ∀ k, 1600 ≤ k → k < 5633 → fee k = prefixFee i k) :
    headCharge fee = prefixSubtotal i+prefixSeam (prefixFee i 5632) (fee 5633)+middleHeadCharge fee := by
  have low : lowWord fee = lowWord (prefixFee i) := by
    unfold lowWord
    apply sum_congr rfl
    intro j included
    have inside : j < 1216 := mem_range.mp included
    change up (fee (1600+j)*_) _ = up (prefixFee i (1600+j)*_) _
    rw [samePrefix _ (by omega) (by omega)]
  have middle : middleWord fee = middleWord (prefixFee i) := by
    unfold middleWord
    apply sum_congr rfl
    intro j included
    have inside := mem_range.mp included
    simp only [fourFees,scoreAt]
    rw [samePrefix (2816+4*j) (by omega) (by omega),samePrefix (2816+4*j+1) (by omega) (by omega),
      samePrefix (2816+4*j+2) (by omega) (by omega),samePrefix (2816+4*j+3) (by omega) (by omega)]
  let term := fun j => centeredFeeSharperLower (3200+j) (fee (3200+j)) (fee (3200+j+1))
  have initial : (∑ j ∈ range 2432, term j) =
      ∑ j ∈ range 2432, centeredFeeSharperLower (3200+j) (prefixFee i (3200+j)) (prefixFee i (3201+j)) := by
    apply sum_congr rfl
    intro j included
    have inside := mem_range.mp included
    simp only [term]
    rw [samePrefix (3200+j) (by omega) (by omega),samePrefix (3200+j+1) (by omega) (by omega),
      show 3200+j+1=3201+j by omega]
  have last : term 2432 = up (prefixFee i 5632*incNumerator 5632) (incDenominator 5632)+
      prefixSeam (prefixFee i 5632) (fee 5633) := by
    simp only [term,centeredFeeSharperLower,centeredFeeWithLower,prefixSeam,show 3200+2432=5632 by decide,
      show 5632+1=5633 by decide,samePrefix 5632 (by decide) (by decide),Nat.add_assoc]
  have remaining : (∑ j ∈ range (tailStart-5633), term (2433+j)) = middleHeadCharge fee := by
    unfold middleHeadCharge
    apply sum_congr rfl
    intro j _
    simp only [term,←Nat.add_assoc,show 3200+2433=5633 by decide,show 5633+j+1=5634+j by omega]
  have split : tailStart-3200 = (2432+1)+(tailStart-5633) := by decide
  change lowWord fee+middleWord fee+(∑ j ∈ range (tailStart-3200), term j) = _
  rw [low,lowWord_eq_bank,middle,split,sum_range_add,sum_range_succ term 2432,initial,last,remaining]
  unfold prefixSubtotal
  omega

theorem headCharge_of_parts (i : Fin 99) {fee : ℕ → ℕ} {p s m : ℕ}
    (samePrefix : ∀ k, 1600 ≤ k → k < 5633 → fee k = prefixFee i k)
    (initial : prefixSubtotal i ≤ p)
    (seam : prefixSeam (prefixFee i 5632) (fee 5633) ≤ s)
    (middle : middleHeadCharge fee ≤ m) :
    headCharge fee ≤ p+s+m := by
  rw [headCharge_split i samePrefix]
  exact Nat.add_le_add (Nat.add_le_add initial seam) middle

#print axioms headCharge_split
#print axioms headCharge_of_parts

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
