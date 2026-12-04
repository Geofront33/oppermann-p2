import OppermannP2.HalfTerminalQuadraticHeadBlockDebit
import OppermannP2.HalfTerminalQuadraticStock64Prefix

/-! Sum the archived Abel variation from the fee changes at slab endpoints. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset
open HeadAffineBounds (variationDebit antitone_variation_le)
open LegendreP2.Elementary (up)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

private def clampScore (k : ℕ) : ℕ := max 3200 (min 5632 k)

private theorem clamp_eq {k : ℕ} (first : 3200 ≤ k) (last : k ≤ 5632) : clampScore k = k := by
  simp only [clampScore, min_eq_right last, max_eq_right first]

private theorem clamp_antitone (i : Fin 99)
    (decrease : ∀ k, 3200 ≤ k → k < 5632 → prefixFee i (k+1) ≤ prefixFee i k) :
    Antitone (fun k => prefixFee i (clampScore k)) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases early : k < 3200
  · have ends : clampScore (k+1)=3200 ∧ clampScore k=3200 := by
      unfold clampScore
      constructor <;> apply max_eq_left <;> omega
    simp only [ends.1,ends.2,le_refl]
  by_cases late : 5632 ≤ k
  · simp only [clampScore, min_eq_left late, min_eq_left (show 5632≤k+1 by omega), le_refl]
  rw [clamp_eq (by omega : 3200≤k+1) (by omega), clamp_eq (by omega : 3200≤k) (by omega)]
  exact decrease k (by omega) (by omega)

private def slabs : List ℕ :=
  [3583,3711,3839,3967,4095,4223,4351,4479,4607,4735,4863,4991,5119,5247,5375,5503,5631,5632]

private theorem ticks_same_block {k l : ℕ} (ordered : k ≤ l) (same : k/256=l/256) :
    centeredUpperTicks k ≤ centeredUpperTicks l := by
  unfold centeredUpperTicks
  by_cases early : k < 3584
  · have also : l < 3584 := by omega
    simp only [ite_eq_left early, ite_eq_left also, le_refl]
  · have also : ¬l < 3584 := by omega
    rw [ite_eq_right early, ite_eq_right also, same]
    apply min_le_min le_rfl
    apply Nat.add_le_add_left
    unfold up
    apply Nat.div_le_div_right
    have numerator := Nat.mul_le_mul_right centeredPrecision (Nat.mul_le_mul_left (4*69315) ordered)
    exact Nat.sub_le_sub_right (Nat.add_le_add_right numerator _) _

private def checkSlabs : ℕ → List ℕ → Bool
  | first, [] => first == 5632
  | first, stop :: rest =>
    decide (first < stop ∧ stop ≤ 5632 ∧ (stop < 3584 ∨ (first+1)/256=stop/256)) &&
      checkSlabs stop rest

private theorem slabs_checked : checkSlabs 3200 slabs = true := by decide +kernel

private def capSlabs (fee : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | first, stop :: rest =>
    up ((fee first-fee stop)*centeredUpperTicks stop) centeredPrecision+(stop-first-1)+
      capSlabs fee stop rest

private theorem capSlabs_sound (fee : ℕ → ℕ) (decrease : Antitone fee)
    {bands : List ℕ} {start : ℕ} (verified : checkSlabs start bands = true) :
    (∑ j ∈ range (5632-start), variationDebit (start+j) (fee (start+j)) (fee (start+j+1))) ≤
      capSlabs fee start bands := by
  induction bands generalizing start with
  | nil =>
    have stop : start=5632 := beq_iff_eq.mp verified
    simp [stop,capSlabs]
  | cons stop rest ih =>
    simp only [checkSlabs, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨lo,hi,region⟩,following⟩ := verified
    let len := stop-start
    have next : start+len=stop := by unfold len; omega
    have tickBound (j : ℕ) (live : j ∈ range len) :
        centeredUpperTicks (start+j+1) ≤ centeredUpperTicks stop := by
      have fit := mem_range.mp live
      have ordered : start+j+1 ≤ stop := by unfold len at fit; omega
      obtain flat | same := region
      · simp only [centeredUpperTicks, ite_eq_left (ordered.trans_lt flat), ite_eq_left flat, le_refl]
      · exact ticks_same_block ordered (by omega)
    have one := antitone_variation_le fee decrease start len (centeredUpperTicks stop) tickBound
    have restBound := ih following
    have size : 5632-start=len+(5632-stop) := by unfold len; omega
    rw [size, Finset.sum_range_add]
    simpa only [capSlabs, ←Nat.add_assoc, next, len] using Nat.add_le_add one restBound

def prefixVariationCap (i : Fin 99) : ℕ := capSlabs (fun k => prefixFee i (clampScore k)) 3200 slabs

theorem prefix_variation_bound (i : Fin 99)
    (decrease : ∀ k, 3200 ≤ k → k < 5632 → prefixFee i (k+1) ≤ prefixFee i k) :
    (∑ j ∈ range 2432, variationDebit (3200+j) (prefixFee i (3200+j)) (prefixFee i (3200+j+1))) ≤
      prefixVariationCap i := by
  let fee := fun k => prefixFee i (clampScore k)
  have sums : (∑ j ∈ range 2432, variationDebit (3200+j) (prefixFee i (3200+j)) (prefixFee i (3200+j+1))) =
      (∑ j ∈ range 2432, variationDebit (3200+j) (fee (3200+j)) (fee (3200+j+1))) := by
    apply sum_congr rfl
    intro j live
    have h : j < 2432 := mem_range.mp live
    have first : clampScore (3200+j) = 3200+j := clamp_eq (by omega) (by omega)
    have last : clampScore (3200+j+1) = 3200+j+1 := clamp_eq (by omega) (by omega)
    simp only [fee, first, last]
  rw [sums]
  exact capSlabs_sound fee (clamp_antitone i decrease) slabs_checked

#print axioms prefix_variation_bound

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
