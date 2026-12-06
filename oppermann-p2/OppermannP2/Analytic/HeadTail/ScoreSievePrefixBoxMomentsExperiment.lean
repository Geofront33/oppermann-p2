import OppermannP2.Analytic.ScoreSieveShellEnvelope
import Mathlib.Analysis.SpecificLimits.Normed

/-! Geometric moments for occupied dyadic boxes with an honest coupled
product cap. The short-axis density needs just one affine moment. -/

namespace OppermannP2.ScoreSievePrefixBoxMomentsExperiment

open Finset Real
open ScoreSieveShellEnvelope (geometric_tail)
open scoped BigOperators

noncomputable section

private theorem affine_finite (S : Finset ℕ) {r a b : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    (∑ k ∈ S, (a*(k:ℝ)+b)*r^k) ≤ a*r/(1-r)^2+b/(1-r) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg r0]
  have ha := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left a
  have hb := (hasSum_geometric_of_lt_one r0 r1).mul_left b
  have hc : HasSum (fun k : ℕ => (a*(k:ℝ)+b)*r^k) (a*r/(1-r)^2+b/(1-r)) := by
    simpa only [add_mul,mul_assoc,div_eq_mul_inv,one_div,mul_one] using ha.add hb
  apply hc.summable.sum_le_tsum S
    (fun k _ => mul_nonneg (add_nonneg (mul_nonneg a0 (Nat.cast_nonneg _)) b0) (pow_nonneg r0 _)) |>.trans_eq
  exact hc.tsum_eq

/-- A single affine upper bound on the density in the ending atom
suffices over any occupied subset of the grid. -/
theorem affine_geometric_tail (T : Finset (ℕ × ℕ)) {r s a b : ℝ}
    (r0 : 0 ≤ r) (r1 : r < 1) (s0 : 0 ≤ s) (s1 : s < 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    (∑ k ∈ T, r^k.1 * ((a*(k.2:ℝ)+b)*s^k.2)) ≤
      (a*s/(1-s)^2+b/(1-s))/(1-r) := by
  let I := range (T.sup Prod.fst+1)
  let J := range (T.sup Prod.snd+1)
  have sup : T ⊆ I ×ˢ J := fun k hk => mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hk)),mem_range.mpr (Nat.lt_succ_of_le (le_sup hk))⟩
  have sn : 0 ≤ ∑ j ∈ J,(a*(j:ℝ)+b)*s^j := sum_nonneg fun j _ => by positivity
  have ss : (∑ i ∈ I, r^i) ≤ 1/(1-r) := by
    have q := geom_sum_Ico_le_of_lt_one (m:=0) (n:=T.sup Prod.fst+1) r0 r1
    simpa only [Nat.Ico_zero_eq_range,pow_zero] using q
  calc
    _ ≤ ∑ k ∈ I ×ˢ J, r^k.1*((a*(k.2:ℝ)+b)*s^k.2) :=
      sum_le_sum_of_subset_of_nonneg sup (fun _ _ _ => by positivity)
    _ = (∑ i ∈ I,r^i)*(∑ j ∈ J,(a*(j:ℝ)+b)*s^j) := by
      rw [sum_product]
      simp_rw [←mul_sum]
      rw [sum_mul]
    _ ≤ (1/(1-r))*(a*s/(1-s)^2+b/(1-s)) :=
      mul_le_mul ss (affine_finite J s0 s1 a0 b0) sn (by positivity)
    _ = _ := by ring

/-- The long-axis moment remains geometric when the degree cap couples
both coordinates. -/
theorem diagonal_moment (T : Finset (ℕ × ℕ)) {D A : ℕ} {q : ℝ} (qp : 1 < q)
    (degree : ∀ k ∈ T, k.1+k.2 ≤ D) (low : ∀ k ∈ T, A ≤ k.2) :
    (∑ k ∈ T,q^k.1) ≤ q^(D-A)/((1-q⁻¹)*(1-q⁻¹)) := by
  let ix (k : ℕ × ℕ) := (D-(k.1+k.2),k.2-A)
  have qn : 0 ≤ q := by linarith only [qp]
  have qne : q ≠ 0 := by linarith only [qp]
  have r0 : 0 ≤ q⁻¹ := by positivity
  have r1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ qp
  have index_inj (k : ℕ × ℕ) (hk : k∈T) (l : ℕ × ℕ) (hl : l∈T)
      (same : ix k = ix l) : k=l := by
    have h1 := congrArg Prod.fst same
    have h2 := congrArg Prod.snd same
    change D-(k.1+k.2)=D-(l.1+l.2) at h1
    change k.2-A=l.2-A at h2
    exact Prod.ext (by have := degree k hk; have := degree l hl; have := low k hk; have := low l hl; omega)
      (by have := low k hk; have := low l hl; omega)
  have point (k : ℕ × ℕ) (hk : k∈T) : q^k.1 = q^(D-A) * ((q⁻¹)^(ix k).1*(q⁻¹)^(ix k).2) := by
    have sum : k.1+(ix k).1+(ix k).2=D-A := by
      change k.1+(D-(k.1+k.2))+(k.2-A)=D-A
      have := degree k hk
      have := low k hk
      omega
    rw [←sum,pow_add,pow_add,inv_pow,inv_pow]
    field_simp
  calc
    _ = q^(D-A) * ∑ k ∈ T.image ix,(q⁻¹)^k.1*(q⁻¹)^k.2 := by
      rw [sum_image index_inj,mul_sum]
      exact sum_congr rfl point
    _ ≤ _ := by
      have cap := geometric_tail (T.image ix) r0 r1 r0 r1 0 (fun _ _ => Nat.zero_le _)
      have h := mul_le_mul_of_nonneg_left cap (show 0 ≤ q^(D-A) by positivity)
      simpa only [pow_zero,div_eq_mul_inv,one_mul] using h

/-- The upper short-axis packet pays an affine function of its
integer distance from the top. The exponent on the short axis is
exactly what remains after the long dimension sums against the degree cap. -/
theorem weighted_positive_moment (T : Finset (ℕ × ℕ)) (rho : (ℕ × ℕ) → ℝ)
    {D U : ℕ} {q a b : ℝ} (qp : 1 < q) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (degree : ∀ k ∈ T, k.1+k.2 ≤ D) (upper : ∀ k ∈ T, k.2 ≤ U)
    (density : ∀ k ∈ T, rho k ≤ a*((U-k.2:ℕ):ℝ)+b) :
    let r := q⁻¹
    (∑ k ∈ T,rho k*q^(k.1+2*k.2)) ≤
      q^(D+U)*((a*r/(1-r)^2+b/(1-r))/(1-r)) := by
  intro r
  let ix (k : ℕ × ℕ) := (D-(k.1+k.2),U-k.2)
  have qn : 0 ≤ q := by linarith only [qp]
  have qne : q ≠ 0 := by linarith only [qp]
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ qp
  have index_inj (k : ℕ × ℕ) (hk : k∈T) (l : ℕ × ℕ) (hl : l∈T)
      (same : ix k = ix l) : k=l := by
    have h1 := congrArg Prod.fst same
    have h2 := congrArg Prod.snd same
    change D-(k.1+k.2)=D-(l.1+l.2) at h1
    change U-k.2=U-l.2 at h2
    exact Prod.ext (by have := degree k hk; have := degree l hl; have := upper k hk; have := upper l hl; omega)
      (by have := upper k hk; have := upper l hl; omega)
  have point (k : ℕ × ℕ) (hk : k∈T) :
      q^(k.1+2*k.2) = q^(D+U)*(r^(ix k).1*r^(ix k).2) := by
    have sum : (k.1+2*k.2)+(ix k).1+(ix k).2=D+U := by
      change (k.1+2*k.2)+(D-(k.1+k.2))+(U-k.2)=D+U
      have := degree k hk
      have := upper k hk
      omega
    rw [←sum,pow_add,pow_add]
    dsimp only [r]
    rw [inv_pow,inv_pow]
    field_simp
    simp only [←pow_add]
  calc
    _ ≤ ∑ k ∈ T,(a*((ix k).2:ℝ)+b)*q^(k.1+2*k.2) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (density k hk) (pow_nonneg qn _)
    _ = q^(D+U)*∑ k ∈ T.image ix,r^k.1*((a*(k.2:ℝ)+b)*r^k.2) := by
      rw [sum_image index_inj,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [point k hk]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (affine_geometric_tail (T.image ix) r0 r1 r0 r1 a0 b0)
      (pow_nonneg qn _)

/-- The largest growth paid by the new scalar is at most four powers
of height. An exponential rate of .0125 already controls all of them. -/
theorem anchored_decay {h rate : ℝ} (height : 1821 ≤ h) (decay : rate ≤ -0.0125)
    (power : ℕ) (bound : power ≤ 4) :
    (h/1821)^power*(2:ℝ)^(rate*h) ≤ (2:ℝ)^(rate*1821) := by
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have h1 : 0 ≤ h/1821 := div_nonneg (by linarith only [height]) (by norm_num)
  have step : h/1821 ≤ exp ((h-1821)/1821) := by
    calc
      h/1821 = (h-1821)/1821+1 := by ring
      _ ≤ _ := add_one_le_exp _
  have pow := pow_le_pow_left₀ h1 step power
  rw [←exp_nat_mul] at pow
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_right pow (exp_pos _).le).trans ?_
  rw [←exp_add]
  apply exp_le_exp.mpr
  have p4 : (power:ℝ) ≤ 4 := by exact_mod_cast bound
  have rapidly : (power:ℝ)/1821+log (2:ℝ)*rate ≤ 0 := by
    have d := mul_le_mul_of_nonneg_left decay l2.le
    linarith only [p4,d,log_two_gt_d9]
  have faster := mul_nonpos_of_nonpos_of_nonneg rapidly (sub_nonneg.mpr height)
  nlinarith only [faster]

#print axioms affine_geometric_tail
#print axioms diagonal_moment
#print axioms weighted_positive_moment
#print axioms anchored_decay

end
end OppermannP2.ScoreSievePrefixBoxMomentsExperiment
