import OppermannP2.Analytic.BrunRectangle

/-! The symmetric lag estimate retains the squared coefficient sum in the
truncated D7 differencing argument. -/

namespace OppermannP2.WeightedBrunLags

open Finset Real BrunLag BrunRectangle

noncomputable section

def backwardLags (B : Finset ℕ) (R u : ℕ) : Finset ℕ :=
  (Ico 1 R).filter (fun d => d ≤ u ∧ u-d ∈ B)

private theorem reverse_edges (B : Finset ℕ) (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ B, ∑ d ∈ forwardLags B R u, f d u (u+d)) =
      ∑ v ∈ B, ∑ d ∈ backwardLags B R v, f d (v-d) v := by
  simp only [forwardLags,backwardLags,sum_filter]
  rw [sum_comm (f := fun u d => if u+d ∈ B then f d u (u+d) else 0),
    sum_comm (f := fun v d => if d≤v ∧ v-d ∈ B then f d (v-d) v else 0)]
  apply sum_congr rfl
  intro d hd
  simp only [← sum_filter]
  apply sum_bij (fun u _ => u+d)
  · intro u hu
    obtain ⟨uB, vB⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨vB,by omega,by simpa using uB⟩
  · intro u hu v hv eq
    omega
  · intro v hv
    obtain ⟨vB, dv, uB⟩ := mem_filter.mp hv
    refine ⟨v-d, mem_filter.mpr ⟨uB,?_⟩,Nat.sub_add_cancel dv⟩
    rwa [Nat.sub_add_cancel dv]
  · intro u hu
    simp

/-- Each endpoint absorbs half of a pair's coefficient product. A bound
on the sum of both unweighted lag directions is sufficient. -/
theorem norm_lags_combined (B : Finset ℕ) (R : ℕ) (a K : ℕ → ℝ) {C : ℝ}
    (nonneg : ∀ d ∈ Ico 1 R, 0 ≤ K d)
    (both : ∀ u ∈ B,
      (∑ d ∈ forwardLags B R u, K d) + (∑ d ∈ backwardLags B R u, K d) ≤ C) :
    2*(∑ u ∈ B, ∑ d ∈ forwardLags B R u, a u * a (u+d) * K d) ≤
      C*(∑ u ∈ B, (a u)^2) := by
  calc
    _ = ∑ u ∈ B, ∑ d ∈ forwardLags B R u, 2*(a u * a (u+d) * K d) := by
      simp only [mul_sum]
    _ ≤ ∑ u ∈ B, ∑ d ∈ forwardLags B R u, ((a u)^2+(a (u+d))^2)*K d := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro d hd
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (nonneg d (mem_filter.mp hd).1)
      nlinarith only [sq_nonneg (a u-a (u+d))]
    _ = (∑ u ∈ B, (a u)^2 * ∑ d ∈ forwardLags B R u, K d) +
        (∑ v ∈ B, (a v)^2 * ∑ d ∈ backwardLags B R v, K d) := by
      simp only [add_mul,sum_add_distrib, ← mul_sum]
      congr 1
      rw [reverse_edges B R (fun d _ v => (a v)^2 * K d)]
      apply sum_congr rfl
      intro v hv
      rw [mul_sum]
    _ ≤ C*(∑ u ∈ B, (a u)^2) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro u hu
      rw [←mul_add,mul_comm C]
      exact mul_le_mul_of_nonneg_left (both u hu) (sq_nonneg _)

/-- Separate forward and backward estimates with a common cap. -/
theorem norm_lags (B : Finset ℕ) (R : ℕ) (a K : ℕ → ℝ) {C : ℝ}
    (nonneg : ∀ d ∈ Ico 1 R, 0 ≤ K d)
    (front : ∀ u ∈ B, ∑ d ∈ forwardLags B R u, K d ≤ C)
    (back : ∀ u ∈ B, ∑ d ∈ backwardLags B R u, K d ≤ C) :
    2*(∑ u ∈ B, ∑ d ∈ forwardLags B R u, a u * a (u+d) * K d) ≤
      2*C*(∑ u ∈ B, (a u)^2) :=
  norm_lags_combined B R a K nonneg (fun u hu =>
    (add_le_add (front u hu) (back u hu)).trans_eq (by ring))

/-- Ordinary backward lags obey the same triangle-weight bounds. -/
theorem ordinary_backward {B : Finset ℕ} {R u : ℕ} (hR : 0 < R) :
    (∑ d ∈ backwardLags B R u, positiveWeight R d) ≤ (4/15:ℝ)*R ∧
    (∑ d ∈ backwardLags B R u, negativeWeight R d) ≤ (4/3:ℝ)*sqrt R := by
  have rp : (0:ℝ)<R := Nat.cast_pos.mpr hR
  have num {d : ℕ} (hd : d ≤ R) : 0 ≤ 1 - (d:ℝ)/R :=
    sub_nonneg.mpr ((div_le_one rp).mpr (Nat.cast_le.mpr hd))
  constructor
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun d hd _ ↦ mul_nonneg (num (mem_Ico.mp hd).2.le) (sqrt_nonneg _))).trans ?_
    exact sum_positive_weight_le hR
  · have sub : backwardLags B R u ⊆ Icc 1 R := fun _ hd =>
      let h := mem_Ico.mp (mem_filter.mp hd).1
      mem_Icc.mpr ⟨h.1,h.2.le⟩
    refine (sum_le_sum_of_subset_of_nonneg sub
      (fun d hd _ ↦ div_nonneg (num (mem_Icc.mp hd).2) (sqrt_nonneg _))).trans ?_
    exact sum_negative_weight_le (Nat.zero_le R) hR

/-- Backward prime lags use the reflected Selberg interval count. -/
theorem prime_backward {B : Finset ℕ} {p j u : ℕ}
    (hp : 2 ≤ p) (hj : 1 ≤ j) (hjp : j ≤ p) (hmax : j ≤ 4096)
    (box : B ⊆ Ico (2^p) (2*2^p)) (prime : ∀ q ∈ B, q.Prime) (hu : u ∈ B) :
    (∑ d ∈ backwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d) ≤
      (originalPositive j:ℝ) * ((2^j:ℕ):ℝ) ∧
    (∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d) ≤
      min (4/3) ((2:ℝ)^(-(j:ℝ)/8) + 1600/(207*(j:ℝ))) * sqrt ((2^j:ℕ):ℝ) := by
  have large {q : ℕ} (hq : q ∈ B) : (2:ℕ)^j < q :=
    prime_above_shift_of_dyadic_box hp hjp (prime q hq) (mem_Ico.mp (box hq)).1
  have htwo : 2 ≤ (2:ℕ)^j := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  have inside : backwardLags B (2^j) u ⊆ Icc 1 (2^j) := fun _ hd =>
    let h := mem_Ico.mp (mem_filter.mp hd).1
    mem_Icc.mpr ⟨h.1,h.2.le⟩
  exact dyadic_prime_lags_original_factors hj hmax (prime u hu) (ne_of_gt (htwo.trans_lt (large hu)))
    inside (Or.inr ⟨large hu, fun d hd ↦
      let hv := (mem_filter.mp hd).2.2
      ⟨prime (u-d) hv, large hv⟩⟩)

end
end OppermannP2.WeightedBrunLags
