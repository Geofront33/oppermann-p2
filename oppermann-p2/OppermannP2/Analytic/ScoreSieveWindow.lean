import OppermannP2.Analytic.ScoreSieveDyadicPartition

/-! Apply the raw dyadic budget at the endpoints of the two Oppermann halves. -/

namespace OppermannP2.ScoreSieveReduction

open Real Finset LegendreP2 TentTailCount ScoreSievePhysical ScoreSieveDyadicBudget
open ScoreSieveFirstLayer
open private holdsAt_of_counts from OppermannP2.Analytic.ScoreSieveReduction

theorem window_parameters_at_1000 {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (hab : A ≤ B) (hb : B ≤ n^2+2*n) (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    0 < reference n ∧ 2 ≤ B-A ∧ reference n/2 ≤ A ∧
      (A:ℝ)+2*halfRadius (B-A) ≤ reference n ∧ 0.4851*sqrt (reference n) ≤ halfRadius (B-A) := by
  have xOne : 1 ≤ reference n := by
    change (1:ℝ) ≤ ((n^2+2*n:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ n^2+2*n by omega)
  have xp := (by norm_num : (0:ℝ) < 1).trans_le xOne
  obtain ⟨rounded,large⟩ := ScoreSieveCount.radius_of_window_at_1000 height length
  have root := one_le_rpow xOne (by norm_num : (0:ℝ) ≤ 14/29)
  have rNat : 100 ≤ halfRadius (B-A) := by
    have r : (100:ℝ) ≤ halfRadius (B-A) := by linarith only [root,large]
    exact_mod_cast r
  have wide : 2 ≤ B-A := by unfold halfRadius at rNat; omega
  have q : (n:ℝ)^2 ≤ A := by exact_mod_cast ha
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lo : reference n/2 ≤ A := by
    change ((n^2+2*n:ℕ):ℝ)/2 ≤ A
    push_cast
    nlinarith only [q,mul_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg _) (sub_nonneg.mpr hnR)]
  have hiNat : A+2*halfRadius (B-A) ≤ n^2+2*n := by
    unfold halfRadius
    omega
  have hi : (A:ℝ)+2*halfRadius (B-A) ≤ reference n := by
    change _ ≤ ((n^2+2*n:ℕ):ℝ)
    exact_mod_cast hiNat
  have hr := (mul_le_mul_of_nonneg_left length (by norm_num : (0:ℝ) ≤ 0.49)).trans rounded
  rw [← mul_assoc, show (0.49:ℝ)*0.99 = 0.4851 by norm_num] at hr
  exact ⟨xp,wide,lo,hi,hr⟩

theorem window_parameters {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (hab : A ≤ B) (hb : B ≤ n^2+2*n) (height : 1430 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    0 < reference n ∧ 2 ≤ B-A ∧ reference n/2 ≤ A ∧
      (A:ℝ)+2*halfRadius (B-A) ≤ reference n ∧ 0.4851*sqrt (reference n) ≤ halfRadius (B-A) :=
  window_parameters_at_1000 hn ha hab hb (by linarith only [height]) length

/-- The remaining high-range input is the raw estimate for the actual signed
screened sum, on a window satisfying the parameters provided here. -/
theorem holdsAt_of_tapered_raw {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (lo : Nat.sqrt (2^2064) ≤ n)
    (bound : ∀ side : Bool, let (A,B) := TailModel.ends n side
      1430 ≤ logReference n → 0 < reference n → 2 ≤ B-A → reference n/2 ≤ A →
      (A:ℝ)+2*halfRadius (B-A) ≤ reference n → 0.4851*sqrt (reference n) ≤ halfRadius (B-A) →
      ∀ terminal : ℕ → ℤ,
        (∀ p ∈ primesBelow (cutoff n), ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
        |signedRemainder n A B terminal| ≤ rawTaperedEnvelope (reference n)) : HoldsAt n := by
  apply holdsAt_of_counts (by decide : 16 ≤ 2064) lo (by norm_num : (0:ℝ) ≤ 5000)
  intro side ha hab hb hn height length
  change 2064 * log 2 ≤ logReference n at height
  have hL : 1430 ≤ logReference n := by linarith only [height,log_two_gt_d9]
  obtain ⟨xp,wide,reduce,top,radius⟩ :=
    window_parameters (by omega : 2 ≤ n) ha hab.le hb hL length
  have spatial := spatial_of_tapered_raw theta hL length (bound side hL xp wide reduce top radius)
  exact count_tapered_at (by omega : 2 ≤ n) ha hab hb theta height length spatial

#print axioms window_parameters_at_1000
#print axioms window_parameters
#print axioms holdsAt_of_tapered_raw

end OppermannP2.ScoreSieveReduction
