import OppermannP2.HalfTerminalQuadraticAffinePrincipal
import OppermannP2.HalfTerminalQuadraticStock64PrefixAffine
import OppermannP2.HalfTerminalQuadraticStock64HeadSplit

/-! The three principal sums from the archived stock64 prefix can use
one common scale and two signed affine coefficients per row. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open LegendreP2.Elementary (up)
open LegendreP2.Joint.PrimeSegments (recorded scoreAt)
open HeadAffineBounds (principal variationDebit centered_split up_rescale up_of_raised_weight affine_principal_cap)
open Rebate800WideRows (endpointOffer)
open private le_up_mul from LegendreP2.Elementary

set_option Elab.async false

def prefixPrincipalBankFactor : ℕ := 10^12*12001*44000
def prefixPrincipalScale : ℕ := 2^70*prefixPrincipalBankFactor
def prefixPrincipalCount : ℕ := 3745

/-- The first 1,216 indices are individual buckets. The next 96 select
one price per quartet; the final 2,433 use the centered principal kernel. -/
def prefixPrincipalScore (choice : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < 1216 then 1600+j else
    if j < 1312 then scoreAt (j-1216)+choice (j-1216) else 3200+(j-1312)

def prefixPrincipalWeight (j : ℕ) : ℕ :=
  if j < 1216 then
    (LegendreP2.Greaves.Bank.numbers (1600+j) (1600+j+1)).2*prefixPrincipalBankFactor
  else if j < 1312 then
    (recorded (j-1216)).upper*prefixPrincipalBankFactor
  else
    let k := 3200+(j-1312)
    up (prefixPrincipalScale*incNumerator k) (incDenominator k)

def prefixPrincipalPair (i : Fin 99) (choice : ℕ → ℕ) (j : ℕ) : ℤ × ℤ :=
  let k := prefixPrincipalScore choice j
  let point := prefixPoint i k
  (point.hard,point.mark+((point.address:ℤ)-33137-k)*point.hard)

def prefixPrincipalA (i : Fin 99) (choice : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range prefixPrincipalCount, (prefixPrincipalPair i choice j).1*(prefixPrincipalWeight j:ℤ)

def prefixPrincipalB (i : Fin 99) (choice : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range prefixPrincipalCount, (prefixPrincipalPair i choice j).2*(prefixPrincipalWeight j:ℤ)

def prefixPrincipalWeightSum : ℕ := ∑ j ∈ range prefixPrincipalCount, prefixPrincipalWeight j

/-- The row-independent sum of weights uses the existing linear bank scan. -/
def prefixPrincipalWeightReplay : ℕ :=
  (lowWordFromBank (fun _ => 2^70)+(∑ j ∈ range 96, (recorded j).upper))*prefixPrincipalBankFactor+
    ∑ j ∈ range 2433, up (prefixPrincipalScale*incNumerator (3200+j)) (incDenominator (3200+j))

theorem prefixPrincipalWeightSum_eq_replay : prefixPrincipalWeightSum = prefixPrincipalWeightReplay := by
  have low : (∑ j ∈ range 1216, prefixPrincipalWeight j) =
      lowWordFromBank (fun _ => 2^70)*prefixPrincipalBankFactor := by
    let payment := fun j => up ((2^70)*(LegendreP2.Greaves.Bank.numbers (1600+j) (1600+j+1)).2) (2^70)
    have exactWeight (mass : ℕ) : up ((2^70)*mass) (2^70) = mass := by
      have dp : 0 < (2:ℕ)^70 := by decide
      apply le_antisymm
      · exact (ceilDiv_le_iff_le_mul dp).mpr le_rfl
      · apply Nat.le_of_mul_le_mul_left _ dp
        calc
          (2:ℕ)^70*mass ≤ up ((2^70)*mass) (2^70)*(2^70) := le_up_mul _ _ dp
          _ = (2^70)*up ((2^70)*mass) (2^70) := Nat.mul_comm _ _
    have sum_eq : (∑ j ∈ range 1216, prefixPrincipalWeight j) =
        ∑ j ∈ range 1216, payment j*prefixPrincipalBankFactor := by
      apply sum_congr rfl
      intro j used
      have before : j < 1216 := mem_range.mp used
      simp only [prefixPrincipalWeight,ite_eq_left before,payment,exactWeight]
    have bank := lowWord_eq_bank (fun _ => 2^70)
    change (∑ j ∈ range 1216, payment j) = _ at bank
    rw [←sum_mul,bank] at sum_eq
    exact sum_eq
  have middle : (∑ j ∈ range 96, prefixPrincipalWeight (1216+j)) =
      (∑ j ∈ range 96, (recorded j).upper)*prefixPrincipalBankFactor := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j used
    have before := mem_range.mp used
    simp only [prefixPrincipalWeight,ite_eq_right (show ¬1216+j<1216 by omega),
      ite_eq_left (show 1216+j<1312 by omega),Nat.add_sub_cancel_left]
  have centered : (∑ j ∈ range 2433, prefixPrincipalWeight (1312+j)) =
      ∑ j ∈ range 2433, up (prefixPrincipalScale*incNumerator (3200+j)) (incDenominator (3200+j)) := by
    apply sum_congr rfl
    intro j _
    simp only [prefixPrincipalWeight,ite_eq_right (show ¬1312+j<1216 by omega),
      ite_eq_right (show ¬1312+j<1312 by omega),Nat.add_sub_cancel_left]
  unfold prefixPrincipalWeightSum prefixPrincipalCount prefixPrincipalWeightReplay
  rw [show 3745=(1216+96)+2433 by decide,sum_range_add prefixPrincipalWeight (1216+96) 2433,
    sum_range_add prefixPrincipalWeight 1216 96,low,middle,centered,Nat.add_mul]

def prefixPrincipalCap (height : ℕ) (A B : ℤ) (W : ℕ) : ℕ :=
  up (((A+(W:ℤ))*(height:ℤ)+B).toNat) (prefixPrincipalScale*height)+prefixPrincipalCount

def prefixPrincipal (i : Fin 99) : ℕ :=
  lowWordFromBank (prefixFee i)+middleWord (prefixFee i)+
    ∑ j ∈ range 2433, principal (3200+j) (prefixFee i (3200+j))

def prefixInnerVariation (i : Fin 99) : ℕ :=
  ∑ j ∈ range 2432,
    variationDebit (3200+j) (prefixFee i (3200+j)) (prefixFee i (3200+j+1))

theorem prefixSubtotal_split (i : Fin 99) : prefixSubtotal i = prefixPrincipal i+prefixInnerVariation i := by
  unfold prefixSubtotal prefixPrincipal prefixInnerVariation
  rw [show 2433=2432+1 by decide,Finset.sum_range_succ (fun j=>principal (3200+j) (prefixFee i (3200+j))) 2432]
  have centered : (∑ j ∈ range 2432, centeredFeeSharperLower (3200+j) (prefixFee i (3200+j))
      (prefixFee i (3201+j))) =
      (∑ j ∈ range 2432, principal (3200+j) (prefixFee i (3200+j)))+
      ∑ j ∈ range 2432, variationDebit (3200+j) (prefixFee i (3200+j)) (prefixFee i (3200+j+1)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [show 3201+j=3200+j+1 by omega,centered_split]
  rw [centered]
  simp only [show 3200+2432=5632 by decide,principal]
  omega

theorem prefixPrincipalScore_bounds {choice : ℕ → ℕ} (valid : ∀ j < 96, choice j < 4)
    {j : ℕ} (used : j < prefixPrincipalCount) :
    1600 ≤ prefixPrincipalScore choice j ∧ prefixPrincipalScore choice j < 5633 := by
  unfold prefixPrincipalScore prefixPrincipalCount at *
  split_ifs with early mid
  · omega
  · have picked := valid (j-1216) (by omega)
    unfold scoreAt
    omega
  · omega

private theorem selected_fourFees (i : Fin 99) {j t : ℕ} (used : j < 96) (choice : t < 4)
    (dominates : ∀ a < 4, prefixNumerator (prefixPoint i (scoreAt j+a)) (scoreAt j+a) ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i (scoreAt j+t)) (scoreAt j+t) ((rowAt i).hi-400)) :
    fourFees (prefixFee i) (scoreAt j) = prefixFee i (scoreAt j+t) := by
  have largest (a : ℕ) (ha : a < 4) : prefixFee i (scoreAt j+a) ≤ prefixFee i (scoreAt j+t) := by
    apply prefixFee_le_of_affine_order
    · unfold scoreAt; omega
    · unfold scoreAt; omega
    · unfold scoreAt; omega
    · unfold scoreAt; omega
    · exact dominates a ha
  unfold fourFees
  apply le_antisymm
  · exact max_le (max_le (by simpa using largest 0 (by decide)) (largest 1 (by decide)))
      (max_le (largest 2 (by decide)) (largest 3 (by decide)))
  · interval_cases t
    · simpa only [Nat.add_zero] using (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

theorem prefixPrincipal_le (i : Fin 99) (choice : ℕ → ℕ)
    (valid : ∀ j < 96, choice j < 4)
    (dominates : ∀ j < 96, ∀ t < 4,
      prefixNumerator (prefixPoint i (scoreAt j+t)) (scoreAt j+t) ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i (scoreAt j+choice j)) (scoreAt j+choice j) ((rowAt i).hi-400))
    (nonnegative : ∀ j < prefixPrincipalCount,
      0 ≤ prefixNumerator (prefixPoint i (prefixPrincipalScore choice j))
        (prefixPrincipalScore choice j) ((rowAt i).hi-400)) :
    prefixPrincipal i ≤ prefixPrincipalCap ((rowAt i).hi-400)
      (prefixPrincipalA i choice) (prefixPrincipalB i choice) prefixPrincipalWeightSum := by
  let F := fun j => up (prefixFee i (prefixPrincipalScore choice j)*prefixPrincipalWeight j) prefixPrincipalScale
  have low : lowWordFromBank (prefixFee i) = ∑ j ∈ range 1216, F j := by
    rw [←lowWord_eq_bank]
    unfold lowWord
    apply sum_congr rfl
    intro j used
    have before : j < 1216 := mem_range.mp used
    change up (prefixFee i (1600+j)*(LegendreP2.Greaves.Bank.numbers (1600+j) (1600+j+1)).2) (2^70) = F j
    simp only [F,prefixPrincipalScore,prefixPrincipalWeight,ite_eq_left before,prefixPrincipalScale,← Nat.mul_assoc]
    exact (up_rescale _ (by decide) (by decide : 0 < prefixPrincipalBankFactor)).symm
  have middle : middleWord (prefixFee i) = ∑ j ∈ range 96, F (1216+j) := by
    unfold middleWord
    apply sum_congr rfl
    intro j used
    have before := mem_range.mp used
    rw [selected_fourFees i before (valid j before) (dominates j before)]
    simp only [F,prefixPrincipalScore,prefixPrincipalWeight,ite_eq_right (show ¬1216+j<1216 by omega),
      ite_eq_left (show 1216+j<1312 by omega),Nat.add_sub_cancel_left,prefixPrincipalScale,← Nat.mul_assoc]
    exact (up_rescale _ (by decide) (by decide : 0 < prefixPrincipalBankFactor)).symm
  have centered : (∑ j ∈ range 2433, principal (3200+j) (prefixFee i (3200+j))) ≤
      ∑ j ∈ range 2433, F (1312+j) := by
    apply sum_le_sum
    intro j _
    simp only [F,prefixPrincipalScore,prefixPrincipalWeight,ite_eq_right (show ¬1312+j<1216 by omega),
      ite_eq_right (show ¬1312+j<1312 by omega),Nat.add_sub_cancel_left,principal]
    exact up_of_raised_weight _ _ (by unfold incDenominator; positivity) (by decide)
  have first_bound : prefixPrincipal i ≤ ∑ j ∈ range prefixPrincipalCount, F j := by
    unfold prefixPrincipal prefixPrincipalCount
    rw [show 3745=(1216+96)+2433 by decide,Finset.sum_range_add F (1216+96) 2433,Finset.sum_range_add F 1216 96]
    rw [low,middle]
    exact Nat.add_le_add_left centered _
  have scoreNumer (j : ℕ) :
      ( ((rowAt i).hi-400:ℕ):ℤ)*(prefixPrincipalPair i choice j).1+(prefixPrincipalPair i choice j).2 =
        prefixNumerator (prefixPoint i (prefixPrincipalScore choice j)) (prefixPrincipalScore choice j) ((rowAt i).hi-400) := by
    unfold prefixPrincipalPair prefixNumerator
    ring
  have fee_eq (j : ℕ) (used : j ∈ range prefixPrincipalCount) :
      F j = up (up ((( ((rowAt i).hi-400:ℕ):ℤ)*(prefixPrincipalPair i choice j).1+
        (prefixPrincipalPair i choice j).2).toNat) ((rowAt i).hi-400)*prefixPrincipalWeight j) prefixPrincipalScale := by
    have bounds := prefixPrincipalScore_bounds valid (mem_range.mp used)
    let k := prefixPrincipalScore choice j
    let Y := (rowAt i).hi-400
    have price : prefixFee i k = up (prefixNumerator (prefixPoint i k) k Y).toNat Y := by
      change up (endpointOffer (rowAt i).lo (rowAt i).hi k (prefixPoint i k)).toNat Y = _
      rw [prefix_endpoint_numerator i bounds.1 bounds.2]
    exact congrArg (fun price => up (price*prefixPrincipalWeight j) prefixPrincipalScale)
      (price.trans (congrArg (fun raw : ℤ => up raw.toNat Y) (scoreNumer j).symm))
  have trim : 0 < (rowAt i).hi-400 := by have := rowAt_bounds i; omega
  calc
    _ ≤ ∑ j ∈ range prefixPrincipalCount, F j := first_bound
    _ = _ := sum_congr rfl fee_eq
    _ ≤ _ := affine_principal_cap _ (fun j => (prefixPrincipalPair i choice j).1)
      (fun j => (prefixPrincipalPair i choice j).2) prefixPrincipalWeight trim (by decide)
      (fun j used => (scoreNumer j).symm ▸ nonnegative j (mem_range.mp used))

#print axioms prefixSubtotal_split
#print axioms prefixPrincipal_le
#print axioms prefixPrincipalWeightSum_eq_replay

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
