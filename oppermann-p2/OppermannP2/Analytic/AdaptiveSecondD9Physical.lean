import OppermannP2.Analytic.AdaptiveSecondD9Ledger
import OppermannP2.HalfTablePackedShift

/-! Exact shifted physical readouts for the final 21 marker blocks in
the height-1957 cell. -/

namespace OppermannP2.AdaptiveSecondD9Ledger

open Finset LegendreP2
open DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed.FirstD9 (shifted1957 shifted1957_sound shiftedMarkWord shifted_mark_sound)
open AdaptiveFirstLedger (halves)
open private previous_height from OppermannP2.Analytic.AdaptiveSecondD9Ledger
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
set_option Elab.async false

theorem physical_suffix_word :
    (∑ i ∈ Icc 218 238, shiftedMarkWord i) = 250092137624 := by decide +kernel

def MarkerBound (n A i word : ℕ) : Prop :=
  (scale:ℝ) * ∑ p ∈ FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 956 i),
    max 0 ((956:ℝ)-SievePointwise.score p)*SieveMass.cofactorMass n A p (boundary 190) ≤
    (word:ℝ)*956*halfTableVolume n 190

private theorem split_cost (analytic : ℕ → ℕ) :
    (∑ i ∈ Icc 47 238, (if i < 218 then analytic i else shiftedMarkWord i)) =
      (∑ i ∈ Ico 47 218, analytic i) + 250092137624 := by
  let word := fun i => if i < 218 then analytic i else shiftedMarkWord i
  have all : (Icc 47 238 : Finset ℕ) = Ico 47 239 := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  have tail : (Ico 218 239 : Finset ℕ) = Icc 218 238 := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  calc
    _ = (∑ i ∈ Ico 47 218, word i) + ∑ i ∈ Ico 218 239, word i := by
      rw [all]
      exact (sum_Ico_consecutive word (by decide) (by decide)).symm
    _ = _ := by
      apply congrArg₂ (·+·)
      · exact sum_congr rfl (fun i hi => ite_eq_left (mem_Ico.mp hi).2)
      · refine ((sum_congr (f := word) (g := shiftedMarkWord) rfl fun i hi =>
          ite_eq_right (Nat.not_lt_of_ge (mem_Ico.mp hi).1)).trans ?_)
        exact (congrArg (fun s : Finset ℕ => ∑ i ∈ s, shiftedMarkWord i) tail).trans
          physical_suffix_word

/-- The only undischarged inputs are the first 171 marker bounds. -/
theorem mark_bound_of_prefix (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1957 ≤ ((n+1)^2-1)^4) (analytic : ℕ → ℕ)
    (bound : ∀ i ∈ Ico 47 218, MarkerBound n A i (analytic i)) :
    MarkBound n A ((∑ i ∈ Ico 47 218, analytic i) + 250092137624) := by
  let word := fun i => if i < 218 then analytic i else shiftedMarkWord i
  have perBit : ∀ i ∈ Icc 47 238, MarkerBound n A i (word i) := by
    intro i hi
    by_cases early : i < 218
    · simpa only [word,ite_eq_left early] using bound i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1,early⟩)
    · simpa only [word,ite_eq_right early,MarkerBound] using shifted_mark_sound theta root (left := A) hn height hi
  have raw := FineD9.markedBitMin_sound (z := 190) (Y := 956) theta
    ((by decide : 2 ≤ (2:ℕ)^48).trans hn) (by decide) (by decide) (by decide)
    (shifted1957_sound theta root (left := A) hn height) word perBit
  have dropMin :
      (∑ i ∈ Icc 47 238, min (word i) (shiftedMarkWord i)) ≤
      (∑ i ∈ Ico 47 218, analytic i) + 250092137624 :=
    (sum_le_sum (fun i _ => min_le_left (word i) (shiftedMarkWord i))).trans_eq (split_cost analytic)
  exact raw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dropMin) (by norm_num))
    (HalfTable.halfTableVolume_nonneg n 190))

/-- The old rough and refund certificates, together with the checked
physical suffix, leave this budget for the 171 analytic markers. -/
theorem holdsAt_of_prefix (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lo : 2^1957 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1958)
    (analytic : ℕ → ℕ)
    (marks : ∀ A ∈ halves n, ∀ i ∈ Ico 47 218, MarkerBound n A i (analytic i))
    (budget : (∑ i ∈ Ico 47 218, analytic i) ≤ 8442680864677) : HoldsAt n := by
  have area : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have hn := WeightedFirstMarked.enough48 (previous_height lo)
  have height : 2^1957 ≤ ((n+1)^2-1)^4 := area.symm ▸ lo
  exact holdsAt_of_marks theta root lo hi
    (fun A ha => mark_bound_of_prefix theta root hn height analytic (marks A ha)) (by omega)

end OppermannP2.AdaptiveSecondD9Ledger
