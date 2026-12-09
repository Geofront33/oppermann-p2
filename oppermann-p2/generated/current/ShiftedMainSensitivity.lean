import OppermannP2.Analytic.ScoreSieveShiftSensitivity
import OppermannP2.Analytic.ScoreSieveNarrowPrimeMass
import Batteries.Tactic.OpenPrivate

/-! The same marked-score partition works with any certified left
height. Only the prime-bin error uses that left height. -/

namespace OppermannP2.ShiftedMainSensitivity

open Finset Real LegendreP2 TentTailCount ScoreSieveLevels
open ScoreSieveShiftedHarmonic (maxShift sensitivity)
open ScoreSieveMarked (ordinaryHeight lastHeight grossHeight spatialHeight richert)
open ScoreSievePhysical (markedPrimes mem_markedPrimes)
open private envelope rationalDepth mesh mesh_bounds mesh_mono cover depth_pos sensitivity_nonneg cell_envelope
  from OppermannP2.Analytic.ScoreSieveShiftSensitivity

noncomputable section

private def rationalCharge (height a b : ℚ) : ℚ :=
  ((31/250)*(1-(263/125)*a)*(1+(max 0 (rationalDepth a/(31/250)-3))^2/4) /
    (rationalDepth b*(rationalDepth b-1/1000))) * ((b-a)/a + 5/(a*height)^3)

private theorem cast_charge (height a b : ℚ) :
    (rationalCharge height a b:ℝ) =
      envelope a b * (((b:ℝ)-a)/a + 5/((a:ℝ)*(height:ℝ))^3) := by
  unfold rationalCharge envelope rationalDepth markedExponent
  push_cast [Rat.cast_min,Rat.cast_max]
  norm_num

theorem marked_sensitivity_from_anchor_80 {n : ℕ} (theta : DyadicPrimeMass.Theta4) {anchor : ℚ}
    (start : 80 ≤ ordinaryHeight*(anchor:ℝ)) (height : (anchor:ℝ) ≤ logReference n)
    (enclosure : (∑ k : Fin 3, ∑ i : Fin 64,
      rationalCharge anchor (mesh k i) (mesh k ((i:ℕ)+1))) ≤ 1.028) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 := by
  classical
  let L := logReference n
  let P := markedPrimes L
  let F (p : ℕ) := sensitivity (log p/L)/p
  let bands : Finset (Fin 3 × Fin 64) := Finset.univ
  let left (z : Fin 3 × Fin 64) : ℝ := mesh z.1 z.2
  let right (z : Fin 3 × Fin 64) : ℝ := mesh z.1 ((z.2:ℕ)+1)
  let covers (z : Fin 3 × Fin 64) (p : ℕ) : Prop :=
    left z ≤ log p/L ∧ log p/L ≤ right z
  have ap0 : 0 < (anchor:ℝ) := by
    have s := start
    norm_num at s
    linarith only [s]
  have lp : 0 < L := ap0.trans_le height
  have limits (p : ℕ) (hp : p ∈ P) : ordinaryHeight ≤ log p/L ∧ log p/L ≤ lastHeight := by
    obtain ⟨prime,lo,hi⟩ := mem_markedPrimes.mp hp
    have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
    exact ⟨(le_div_iff₀ lp).mpr (by simpa only [log_exp] using log_le_log (exp_pos _) lo),
      (div_le_iff₀ lp).mpr (by simpa only [log_exp] using log_le_log pp hi.le)⟩
  have f0 (p : ℕ) (hp : p ∈ P) : 0 ≤ F p :=
    div_nonneg (sensitivity_nonneg (limits p hp).2) (Nat.cast_nonneg _)
  have majorant : (∑ p ∈ P, F p) ≤ ∑ z ∈ bands, ∑ p ∈ P.filter (covers z), F p := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    obtain ⟨k,i,lo,hi⟩ := cover (limits p hp).1 (limits p hp).2
    have one : (if covers (k,i) p then F p else 0) = F p := ite_eq_left ⟨lo,hi⟩
    calc
      F p = (if covers (k,i) p then F p else 0) := one.symm
      _ ≤ ∑ z ∈ bands, if covers z p then F p else 0 :=
        single_le_sum (f := fun z => if covers z p then F p else 0)
          (fun z _ => by split
                         · exact f0 p hp
                         · exact le_rfl) (mem_univ (k,i))
  refine majorant.trans ?_
  have each (z : Fin 3 × Fin 64) : (∑ p ∈ P.filter (covers z), F p) ≤
      (rationalCharge anchor (mesh z.1 z.2) (mesh z.1 ((z.2:ℕ)+1)):ℝ) := by
    have below : ordinaryHeight ≤ left z := (mesh_bounds _ _ (by omega : (z.2:ℕ) ≤ 64)).1
    have hi : right z ≤ lastHeight := (mesh_bounds _ _ (by omega : (z.2:ℕ)+1 ≤ 64)).2
    have ap : 0 < left z := (by norm_num : 0 < ordinaryHeight).trans_le below
    have order : left z ≤ right z := mesh_mono _ (Nat.le_succ _)
    have e0 : 0 ≤ envelope (left z) (right z) := by
      have w : 0 ≤ 1-richert*left z := by
        have hh := order.trans hi
        norm_num at hh ⊢
        linarith only [hh]
      have d := depth_pos hi
      unfold envelope
      exact div_nonneg (by positivity) (mul_nonneg
        ((by norm_num : (0:ℝ) ≤ maxShift).trans d.le) (sub_nonneg.mpr d.le))
    have hl : 80 ≤ left z*L :=
      start.trans (mul_le_mul below height ap0.le ap.le)
    have mass := ScoreSieveNarrowPrimeMass.prime_bin theta (P.filter (covers z)) lp order
      hl
      (fun p hp => by
        obtain ⟨mem,lo,hi⟩ := mem_filter.mp hp
        have prime := (mem_markedPrimes.mp mem).1
        have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
        exact ⟨prime, (le_log_iff_exp_le pp).mp ((le_div_iff₀ lp).mp lo),
          (log_le_iff_le_exp pp).mp ((div_le_iff₀ lp).mp hi)⟩)
    have logBound : log (right z/left z) ≤ (right z-left z)/left z := by
      have ratio := log_le_sub_one_of_pos (div_pos (ap.trans_le order) ap)
      rwa [show right z/left z - 1 = (right z-left z)/left z by rw [sub_div, div_self ap.ne']] at ratio
    have errorBound : 2/(left z*L)^3 ≤ 5/(left z*L)^3 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have shift : 5/(left z*L)^3 ≤ 5/(left z*(anchor:ℝ))^3 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply inv_anti₀ (pow_pos (mul_pos ap ap0) _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left height ap.le) _
    calc
      _ ≤ ∑ p ∈ P.filter (covers z), envelope (left z) (right z)*(p:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,lo,high⟩ := mem_filter.mp hp
        unfold F
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (cell_envelope lo high hi) (by positivity)
      _ ≤ envelope (left z) (right z) * ((right z-left z)/left z + 5/(left z*(anchor:ℝ))^3) := by
        rw [← mul_sum]
        have estimate : (∑ p ∈ P.filter (covers z), (p:ℝ)⁻¹) ≤
            (right z-left z)/left z + 5/(left z*L)^3 :=
          mass.trans (add_le_add logBound errorBound)
        exact mul_le_mul_of_nonneg_left (estimate.trans (add_le_add_right shift _)) e0
      _ = _ := (cast_charge anchor _ _).symm
  have calcSum := sum_le_sum (s := bands) (fun z _ => each z)
  apply calcSum.trans
  have realEnclosure : ((∑ k : Fin 3, ∑ i : Fin 64, rationalCharge anchor (mesh k i) (mesh k ((i:ℕ)+1)) : ℚ):ℝ) ≤ 1.028 := by
    have bound : ((∑ k : Fin 3, ∑ i : Fin 64, rationalCharge anchor (mesh k i) (mesh k ((i:ℕ)+1)) : ℚ):ℝ)
        ≤ ((1.028:ℚ):ℝ) := Rat.cast_le.mpr enclosure
    exact bound.trans_eq (by norm_num)
  rw [Rat.cast_sum] at realEnclosure
  simp_rw [Rat.cast_sum] at realEnclosure
  simpa [bands, Fintype.sum_prod_type] using realEnclosure

theorem marked_sensitivity_from_anchor_90 {n : ℕ} (theta : DyadicPrimeMass.Theta4) {anchor : ℚ}
    (start : 90 ≤ ordinaryHeight*(anchor:ℝ)) (height : (anchor:ℝ) ≤ logReference n)
    (enclosure : (∑ k : Fin 3, ∑ i : Fin 64,
      rationalCharge anchor (mesh k i) (mesh k ((i:ℕ)+1))) ≤ 1.028) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_from_anchor_80 theta (by linarith only [start]) height enclosure

theorem marked_sensitivity_from_anchor {n : ℕ} (theta : DyadicPrimeMass.Theta4) {anchor : ℚ}
    (start : 100 ≤ ordinaryHeight*(anchor:ℝ)) (height : (anchor:ℝ) ≤ logReference n)
    (enclosure : (∑ k : Fin 3, ∑ i : Fin 64,
      rationalCharge anchor (mesh k i) (mesh k ((i:ℕ)+1))) ≤ 1.028) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_from_anchor_90 theta (by linarith only [start]) height enclosure

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem rational_budget_684 :
    (∑ k : Fin 3, ∑ i : Fin 64, rationalCharge 684 (mesh k i) (mesh k ((i:ℕ)+1))) ≤ 1.028 := by
  decide +kernel

theorem marked_sensitivity_at_684 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 684 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_from_anchor_80 theta (anchor := 684) (by norm_num)
    (by simpa using height) rational_budget_684

theorem marked_sensitivity_at_968 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_at_684 theta (le_trans (by norm_num) height)

theorem marked_sensitivity_at_846 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_at_684 theta (le_trans (by norm_num) height)

theorem marked_sensitivity_at_746 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 746 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_at_684 theta (le_trans (by norm_num) height)

theorem marked_sensitivity_at_711 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 711 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_at_684 theta (le_trans (by norm_num) height)

theorem marked_sensitivity_at_693 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 693 ≤ logReference n) :
    (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028 :=
  marked_sensitivity_at_684 theta (le_trans (by norm_num) height)

#print axioms marked_sensitivity_at_693
#print axioms marked_sensitivity_at_711
#print axioms marked_sensitivity_at_968

end
end OppermannP2.ShiftedMainSensitivity
