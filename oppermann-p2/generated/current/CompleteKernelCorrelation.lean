import DeterminantCorrelation
import OddReciprocalPhase
import PhaseStability

namespace OppermannP2.CompleteKernelCorrelation

open Finset Real LegendreP2.Bilinear

noncomputable section

private theorem one_sign (U : Finset ℕ) {stride K : ℕ} {c s : ℤ}
    (positive : 0 < stride) (step : stride ≤ s.natAbs) (count : U.card ≤ K)
    (sign : ∀ j ∈ U, 0 < c + s * (j : ℤ)) :
    (∑ j ∈ U, 1 / sqrt ((c + s * (j : ℤ)).natAbs : ℝ)) ≤
      1 + 2 * sqrt ((K : ℝ) / stride) := by
  refine le_trans ?_ (DeterminantSpacing.affine_pos_inverse_root U positive step count sign)
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  have same := congrArg Int.natAbs (Int.toNat_of_nonneg (sign j hj).le)
  rw [Int.natAbs_natCast] at same
  rw [same]

/-- The two signs of a nonzero affine determinant can be summed without
any lower bound on the smallest nonzero determinant. -/
theorem affine_inverse_root (U : Finset ℕ) {stride K : ℕ} {c s : ℤ}
    (positive : 0 < stride) (step : stride ≤ s.natAbs) (count : U.card ≤ K) :
    (∑ j ∈ U.filter (fun j : ℕ => c + s * (j : ℤ) ≠ 0),
      1 / sqrt ((c + s * Int.ofNat j).natAbs : ℝ)) ≤
      2 + 4 * sqrt ((K : ℝ) / stride) := by
  let f (j : ℕ) := c + s * (j : ℤ)
  let A := U.filter fun j => 0 < f j
  let B := U.filter fun j => f j < 0
  have upper := one_sign A positive step ((card_filter_le U _).trans count)
    (fun j hj => (mem_filter.mp hj).2)
  have hstep : stride ≤ (-s).natAbs := by simpa using step
  have neg (j : ℕ) : -c + (-s) * (j : ℤ) = -f j := by unfold f; ring
  have lower := one_sign B positive hstep ((card_filter_le U _).trans count)
    (fun j hj => (neg j).symm ▸ neg_pos.mpr (mem_filter.mp hj).2)
  simp_rw [neg, Int.natAbs_neg] at lower
  have split (j : ℕ) :
      (if f j ≠ 0 then 1 / sqrt ((f j).natAbs : ℝ) else 0) =
        (if 0 < f j then 1 / sqrt ((f j).natAbs : ℝ) else 0) +
        (if f j < 0 then 1 / sqrt ((f j).natAbs : ℝ) else 0) := by
    rcases lt_trichotomy (f j) 0 with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, h.ne.symm, not_lt_of_ge h.le]
  have partition :
      (∑ j ∈ U.filter (fun j => f j ≠ 0), 1 / sqrt ((f j).natAbs : ℝ)) =
        (∑ j ∈ A, 1 / sqrt ((f j).natAbs : ℝ)) +
        (∑ j ∈ B, 1 / sqrt ((f j).natAbs : ℝ)) := by
    simp_rw [A, B, sum_filter, split, sum_add_distrib]
  change (∑ j ∈ U.filter (fun j => f j ≠ 0), 1 / sqrt ((f j).natAbs : ℝ)) ≤ _
  rw [partition]
  change (∑ j ∈ A, 1 / sqrt ((f j).natAbs : ℝ)) ≤ _ at upper
  linarith only [upper, lower]

/-- Write the short physical divisor as `2*j+1` in `[2*P,4*P)`. On
every short mask, a nonzero frequency `k` gives determinant stride
`2*|k|`, and the mask has at most `P` positions. Thus the inverse root
cost sums over actual divisors at fixed frequencies. -/
theorem odd_short_inverse_root (J : Finset ℕ) {P : ℕ} {k c : ℤ}
    (hp : 0 < P) (hk : k ≠ 0) (short : J ⊆ Ico P (2 * P)) :
    let δ (j : ℕ) := k * (2 * (j : ℤ) + 1) - c
    (∑ j ∈ J.filter (fun j => δ j ≠ 0),
      (1 / (2 * (j : ℝ) + 1)) / sqrt ((δ j).natAbs : ℝ)) ≤
      (2 + 4 * sqrt ((P : ℝ) / (2 * (k.natAbs : ℝ)))) / (2 * (P : ℝ)) := by
  intro δ
  have hcard : J.card ≤ P := (card_le_card short).trans (by rw [Nat.card_Ico]; omega)
  have abs_step : ((2 : ℤ) * k).natAbs = 2 * k.natAbs := by rw [Int.natAbs_mul]; rfl
  have hstride : 0 < 2 * k.natAbs := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hk)
  have unweighted := affine_inverse_root J hstride (le_of_eq abs_step.symm) hcard
    (c := k - c) (s := 2*k)
  have same (j : ℕ) : k - c + (2*k)*(j : ℤ) = δ j := by dsimp [δ]; ring
  change (∑ j ∈ J.filter (fun j : ℕ => k - c + (2*k)*(j : ℤ) ≠ 0),
    1 / sqrt ((k - c + (2*k)*Int.ofNat j).natAbs : ℝ)) ≤ _ at unweighted
  have same' (j : ℕ) : k - c + (2*k)*Int.ofNat j = δ j := same j
  simp_rw [same, same', Nat.cast_mul, Nat.cast_ofNat] at unweighted
  calc
    _ ≤ ∑ j ∈ J.filter (fun j => δ j ≠ 0),
        (1 / sqrt ((δ j).natAbs : ℝ)) / (2 * (P : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have pj : (P : ℝ) ≤ j := by
        exact_mod_cast (mem_Ico.mp (short (mem_filter.mp hj).1)).1
      have δpos : 0 < ((δ j).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (mem_filter.mp hj).2
      rw [div_div, div_div, mul_comm (sqrt ((δ j).natAbs : ℝ))]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [pj]) (sqrt_nonneg _)
    _ = (∑ j ∈ J.filter (fun j => δ j ≠ 0), 1 / sqrt ((δ j).natAbs : ℝ)) /
        (2 * (P : ℝ)) := by simp_rw [div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right unweighted (by positivity)

/-- The reciprocal coefficient after the two tent shifts. -/
def shiftedPhase (t s₁ s₂ : ℝ) (k₁ k₂ d₁ d₂ : ℤ) : ℝ :=
  (t + s₁) * (k₁ : ℝ) / (d₁ : ℝ) - (t + s₂) * (k₂ : ℝ) / (d₂ : ℝ)

private theorem nat_abs_cast (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]

/-- Independent tent shifts are admissible down to an integer determinant
of magnitude one. The upper bound retains both frequency magnitudes
for the separate summation of the positive term. -/
theorem shiftedPhase_bounds {N : ℕ} {X r K t s₁ s₂ : ℝ} {k₁ k₂ d₁ d₂ : ℤ}
    (np : 0 < N) (xp : 0 < X) (r0 : 0 ≤ r) (rx : r ≤ X) (K0 : 0 ≤ K)
    (tl : X / 4 ≤ t) (tu : t ≤ X / 2) (hs₁ : |s₁| ≤ r / 2) (hs₂ : |s₂| ≤ r / 2)
    (hk₁ : |(k₁ : ℝ)| ≤ K) (hk₂ : |(k₂ : ℝ)| ≤ K)
    (d₁l : (N : ℝ) ≤ (d₁ : ℝ)) (d₂l : (N : ℝ) ≤ (d₂ : ℝ))
    (d₁u : (d₁ : ℝ) ≤ 2 * (N : ℝ)) (d₂u : (d₂ : ℝ) ≤ 2 * (N : ℝ))
    (hcap : 2 * r * K * (N : ℝ) ≤ X / 8) (hdet : k₁ * d₂ - k₂ * d₁ ≠ 0) :
    X * ((k₁ * d₂ - k₂ * d₁).natAbs : ℝ) / (32 * (N : ℝ)^2) ≤
      |shiftedPhase t s₁ s₂ k₁ k₂ d₁ d₂| ∧
    |shiftedPhase t s₁ s₂ k₁ k₂ d₁ d₂| ≤
      X * ((k₁.natAbs : ℝ) + (k₂.natAbs : ℝ)) / (N : ℝ) := by
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  have d₁p : (0 : ℝ) < d₁ := nr.trans_le d₁l
  have d₂p : (0 : ℝ) < d₂ := nr.trans_le d₂l
  have phase_eq :
      (t * ((k₁ * d₂ - k₂ * d₁ : ℤ) : ℝ) +
          (s₁ * k₁ * d₂ - s₂ * k₂ * d₁)) / ((d₁ : ℝ) * d₂) =
      shiftedPhase t s₁ s₂ k₁ k₂ d₁ d₂ := by
    unfold shiftedPhase
    push_cast
    field_simp [d₁p.ne', d₂p.ne']
    ring
  constructor
  · have lower := D9FullFrequency.shiftedPhase_lower X r (N : ℝ) K t s₁ s₂ k₁ k₂ d₁ d₂
      xp.le r0 nr K0 tl hs₁ hs₂ hk₁ hk₂ (by exact_mod_cast d₁p) (by exact_mod_cast d₂p)
      d₁u d₂u hcap hdet
    rwa [nat_abs_cast, ← phase_eq]
  · have term (s : ℝ) (k d : ℤ) (hs : |s| ≤ r / 2) (dl : (N : ℝ) ≤ (d : ℝ)) :
        |(t + s) * (k : ℝ) / (d : ℝ)| ≤ X * (k.natAbs : ℝ) / (N : ℝ) := by
      have shift : |t + s| ≤ X := (abs_add_le t s).trans (by
        rw [abs_of_nonneg (by linarith : 0 ≤ t)]
        linarith only [tu, hs, rx])
      rw [abs_div, abs_mul, abs_of_pos (nr.trans_le dl), ← nat_abs_cast]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right shift (by positivity)) (nr.trans_le dl).le).trans
        (div_le_div_of_nonneg_left (by positivity) nr dl)
    calc
      _ ≤ |(t + s₁) * (k₁ : ℝ) / (d₁ : ℝ)| + |(t + s₂) * (k₂ : ℝ) / (d₂ : ℝ)| :=
        abs_sub _ _
      _ ≤ _ := (add_le_add (term s₁ k₁ d₁ hs₁ d₁l) (term s₂ k₂ d₂ hs₂ d₂l)).trans_eq
        (by ring)

/-- The shifted determinant loses a factor four in the coefficient
lower bound, exactly offset by the inverse term of the odd progression.
The resulting inverse cost is the original determinant cost. -/
theorem shifted_odd_cost {M N : ℕ} {X C : ℝ} {k₁ k₂ δ : ℤ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (hδ : δ ≠ 0)
    (lo : X * (δ.natAbs : ℝ) / (32 * (N : ℝ)^2) ≤ |C|)
    (hi : |C| ≤ X * ((k₁.natAbs : ℝ) + (k₂.natAbs : ℝ)) / (N : ℝ)) :
    0 < |C| ∧
    32 * sqrt (|C| / (M : ℝ)) + 8 * (M : ℝ) / sqrt (|C| / (M : ℝ)) ≤
      32 * sqrt (X * ((k₁.natAbs : ℝ) + (k₂.natAbs : ℝ)) / ((M : ℝ) * N)) +
      DeterminantCorrelation.inverseCost M N X / sqrt (δ.natAbs : ℝ) := by
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  have dr : 0 < (δ.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hδ
  refine ⟨(by positivity : 0 < X * (δ.natAbs : ℝ) / (32 * (N : ℝ)^2)).trans_le lo, ?_⟩
  apply add_le_add
  · rw [mul_comm (M : ℝ) (N : ℝ), ← div_div]
    exact mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (div_le_div_of_nonneg_right hi mr.le)) (by norm_num)
  · let B := 8 * (M : ℝ) * (N : ℝ)^2 / X
    have bp : 0 < B := by unfold B; positivity
    have weaker := div_le_div_of_nonneg_right lo mr.le
    have scale : X * (δ.natAbs : ℝ) / (32 * (N : ℝ)^2) / (M : ℝ) =
        (δ.natAbs : ℝ) / (4 * B) := by
      unfold B
      field_simp
      ring
    rw [scale] at weaker
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * (M : ℝ))
      (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt weaker)).trans_eq ?_
    rw [sqrt_div dr.le, sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    have root_four : sqrt 4 = 2 := by norm_num
    rw [root_four, div_div_eq_mul_div]
    unfold DeterminantCorrelation.inverseCost
    unfold B
    ring

/-- Actual non-equal-frequency bound on any long-axis interval inside the
odd physical box. The two short-dependent cutoffs may be intersected
before applying this bound. Any normalized monotone long multiplier,
including the two squared sinc factors, leaves both constants unchanged. -/
theorem shifted_weighted_correlation {P U T N : ℕ} {X r K t s₁ s₂ : ℝ}
    {k₁ k₂ d₁ d₂ : ℤ}
    (pp : 0 < P) (hU : P ≤ U) (hT : T ≤ 2 * P) (np : 0 < N) (xp : 0 < X)
    (r0 : 0 ≤ r) (rx : r ≤ X) (K0 : 0 ≤ K)
    (tl : X / 4 ≤ t) (tu : t ≤ X / 2) (hs₁ : |s₁| ≤ r / 2) (hs₂ : |s₂| ≤ r / 2)
    (hk₁ : |(k₁ : ℝ)| ≤ K) (hk₂ : |(k₂ : ℝ)| ≤ K)
    (d₁l : (N : ℝ) ≤ (d₁ : ℝ)) (d₂l : (N : ℝ) ≤ (d₂ : ℝ))
    (d₁u : (d₁ : ℝ) ≤ 2 * (N : ℝ)) (d₂u : (d₂ : ℝ) ≤ 2 * (N : ℝ))
    (hcap : 2 * r * K * (N : ℝ) ≤ X / 8) (hdet : k₁ * d₂ - k₂ * d₁ ≠ 0)
    (w : ℕ → ℝ) (w0 : ∀ j, 0 ≤ w j) (inc : Monotone w) (cap : w (T-1) ≤ 1) :
    ‖∑ j ∈ Ico U T, w j • phase (shiftedPhase t s₁ s₂ k₁ k₂ d₁ d₂ / (2*(j : ℝ)+1))‖ ≤
      32 * sqrt (X * ((k₁.natAbs : ℝ) + (k₂.natAbs : ℝ)) / ((2*(P : ℝ)) * N)) +
      DeterminantCorrelation.inverseCost (2*P) N X / sqrt ((k₁*d₂-k₂*d₁).natAbs : ℝ) := by
  obtain ⟨lo, hi⟩ := shiftedPhase_bounds np xp r0 rx K0 tl tu hs₁ hs₂ hk₁ hk₂
    d₁l d₂l d₁u d₂u hcap hdet
  obtain ⟨cp, cost⟩ := shifted_odd_cost (M := 2*P) (by omega) np xp hdet lo hi
  have raw := OddReciprocalPhase.weighted_reciprocal_interval pp hU hT (abs_pos.mp cp)
    w w0 inc cap
  exact raw.trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using cost)

end

end OppermannP2.CompleteKernelCorrelation
