import OppermannP2.Analytic.ScoreSieveLayerComparison
import LegendreP2.NestedSieveNormalization

/-! The actual averaged score sieve is bounded by the continuous sieve
functions. The layer estimates are summed at their correct parities. -/

namespace OppermannP2.ScoreSieveHarmonic

open Finset EulerScoreLaw ScoreSieveAverage ScoreSieveFirstLayer ScoreSieveLayerComparison
open LegendreP2.NestedLayers

noncomputable section

private theorem sum_pair (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range (2*k), f j) = ∑ j ∈ range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem correction_parity {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (primes : PrimeList z ps) (checked : Bool) :
    correction law charge weight cap checked ps / density weight ps =
      ∑ j ∈ range ps.length, normalizedLayer cap checked ps (2*j+if checked then 0 else 1) := by
  have length : range ps.length ⊆ range (2*ps.length) := by
    intro j hj
    exact mem_range.mpr ((mem_range.mp hj).trans_le (by omega))
  have extend : (∑ j ∈ range ps.length, failureLayer law charge weight cap checked ps j) =
      ∑ j ∈ range (2*ps.length), failureLayer law charge weight cap checked ps j :=
    sum_subset length (fun j _ h => failureLayer_zero (by simpa using h))
  rw [correction_eq_sum_layers, extend, sum_pair, sum_div]
  apply sum_congr rfl
  intro j _
  cases checked
  · simp only [Bool.false_eq_true, ite_false, normalizedLayer]
    rw [failureLayer_wrong_parity primes.normalized (by simp : false ≠ decide (2*j%2=0)), zero_add]
  · simp only [ite_true, add_zero, normalizedLayer]
    rw [failureLayer_wrong_parity primes.normalized (by simp : true ≠ decide ((2*j+1)%2=0)), add_zero]

theorem lower_mass {z : ℝ} {ps : List ℕ} {cap : ℕ} {s : ℝ}
    (hz : 3 ≤ z) (primes : PrimeList z ps) (capPos : 0 < cap)
    (two : 2 ≤ s) (sLe : s ≤ scoreParam z cap) :
    ordinaryLower s ≤ soft law charge weight cap false ps / density weight ps := by
  rw [soft_eq_density charge weight _ _ primes.normalized, add_div, div_self (density_pos hz primes).ne',
    mul_div_assoc, correction_parity primes, ordinaryLower_eq two]
  simp only [Bool.false_eq_true, ite_false, neg_one_mul, ← sub_eq_add_neg, lower, series]
  apply sub_le_sub_left
  have part (j : ℕ) : normalizedLayer cap false ps (2*j+1) ≤ fn (2*j+2) s := by
    have even : ¬ Odd (2*j+2) := by rw [Nat.odd_iff]; omega
    have starts : start (2*j+2) = 2 := by simp [start, even]
    have layer := normalized_layer_le (k:=2*j+1) hz primes capPos (by rw [starts]; exact two.trans sLe)
    simp only [decide_eq_false even] at layer
    exact layer.trans (antitone _ (by rwa [Set.mem_Ici, starts]) (by
      rw [Set.mem_Ici, starts]; exact two.trans sLe) sLe)
  refine (sum_le_sum (fun j _ => part j)).trans ?_
  have summable := (abs_summable (m:=2) (by decide) (by simpa [start, Nat.odd_iff] using two)).of_norm
  exact summable.sum_le_tsum _ (fun j _ => nonneg _ _)

private theorem upper_mass_high {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (primes : PrimeList z ps) (capPos : 0 < cap)
    (one : 1 ≤ scoreParam z cap) :
    soft law charge weight cap true ps / density weight ps ≤ upper (scoreParam z cap) := by
  rw [soft_eq_density charge weight _ _ primes.normalized, add_div, div_self (density_pos hz primes).ne',
    mul_div_assoc, correction_parity primes]
  simp only [ite_true, one_mul, add_zero, upper, series]
  apply add_le_add_right
  have part (j : ℕ) : normalizedLayer cap true ps (2*j) ≤ fn (2*j+1) (scoreParam z cap) := by
    have odd : Odd (2*j+1) := by rw [Nat.odd_iff]; omega
    have layer := normalized_layer_le (k:=2*j) hz primes capPos
      (by simpa only [start, ite_eq_left odd] using one)
    simpa only [decide_eq_true odd] using layer
  refine (sum_le_sum (fun j _ => part j)).trans ?_
  have summable := (abs_summable (m:=1) (by decide) (by simpa [start, Nat.odd_iff] using one)).of_norm
  exact summable.sum_le_tsum _ (fun j _ => nonneg _ _)

theorem upper_mass {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (primes : PrimeList z ps) (capPos : 0 < cap) :
    soft law charge weight cap true ps / density weight ps ≤ ordinaryUpper (scoreParam z cap) := by
  by_cases one : 1 ≤ scoreParam z cap
  · rw [ordinaryUpper_eq one]
    exact upper_mass_high hz primes capPos one
  let s := scoreParam z cap
  have sp : 0 < s := by
    rw [show s = budgetScale cap * Volume.sieveVolume z from scoreParam_eq ..]
    exact mul_pos (budgetScale_pos capPos) (Volume.sieveVolume_pos _)
  have hs : s ≤ 1 := (lt_of_not_ge one).le
  rw [ordinaryUpper, max_eq_left hs, one_mul, le_div_iff₀ sp,
    soft_eq_density charge weight _ _ primes.normalized, add_div,
    div_self (density_pos hz primes).ne', mul_div_assoc, correction_parity primes]
  simp only [ite_true, one_mul, add_zero]
  change _ * s ≤ upper 1
  rw [mul_comm _ s, mul_add, mul_one, mul_sum]
  have part (j : ℕ) :
      (if j=0 then s-1 else 0) + s*normalizedLayer cap true ps (2*j) ≤ fn (2*j+1) 1 := by
    cases j with
    | zero =>
      have first := normalized_first_layer_scaled hz primes capPos hs
      rw [show 2*0+1 = 1 from rfl, one_eq (by norm_num : (1:ℝ) ≤ 1)]
      norm_num
      linarith only [first]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, zero_add]
      have b := normalized_odd_succ_scaled_le_one (k:=2*j+1) hz primes capPos
        (by rw [Nat.odd_iff]; omega : Odd (2*j+2+1)) hs
      convert b using 2
  have wider : ∑ j ∈ range ps.length, s*normalizedLayer cap true ps (2*j) =
      ∑ j ∈ range (ps.length+1), s*normalizedLayer cap true ps (2*j) := by
    rw [sum_range_succ]
    have zero : failureLayer law charge weight cap true ps (2*ps.length) = 0 :=
      failureLayer_zero (by omega)
    simp [normalizedLayer, zero]
  have constant : ∑ j ∈ range (ps.length+1), (if j=0 then s-1 else 0) = s-1 := by simp
  rw [wider]
  have hsum := (sum_le_sum (fun j (_ : j ∈ range (ps.length+1)) => part j)).trans
    (((abs_summable (m:=1) (s:=1) (by decide) (by norm_num [start,Nat.odd_iff])).of_norm).sum_le_tsum _
      (fun j _ => nonneg (2*j+1) 1))
  rw [sum_add_distrib, constant] at hsum
  unfold upper series
  linarith only [hsum]

#print axioms lower_mass
#print axioms upper_mass

end
end OppermannP2.ScoreSieveHarmonic
