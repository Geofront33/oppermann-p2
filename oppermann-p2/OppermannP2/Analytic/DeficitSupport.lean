import OppermannP2.SievePointwise
import LegendreP2.CompletePrimes

/-! The divisor-score correction used to bound the unsigned supports in
`dyadic_deficit_model.hpp`. -/

namespace OppermannP2.DeficitSupport

open Finset LegendreP2 Real

def divisorScore (d : ℕ) : ℕ := ∑ p ∈ d.primeFactors, CompletePrimes.score p

noncomputable def primeDeficit (p : ℕ) : ℝ :=
  (CompletePrimes.score p : ℝ) - SievePointwise.score p

noncomputable def divisorDeficit (d : ℕ) : ℝ := (divisorScore d : ℝ) - SievePointwise.score d

private theorem score_le_ceiling {p : ℕ} (hp : 0 < p) :
    SievePointwise.score p ≤ CompletePrimes.score p := by
  apply (SievePointwise.score_le_iff_pow_le hp).mpr
  have h := Nat.lt_size_self (p^4-1)
  have pos : 0 < p^4 := by positivity
  unfold CompletePrimes.score
  omega

private theorem score_eq_sum {d : ℕ} (hd : Squarefree d) :
    SievePointwise.score d = ∑ p ∈ d.primeFactors, SievePointwise.score p := by
  have nz (p : ℕ) (hp : p ∈ d.primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  calc
    SievePointwise.score d = 4*logb 2 (∏ p ∈ d.primeFactors, (p:ℝ)) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
      rfl
    _ = _ := by
      rw [logb_prod _ _ nz, mul_sum]
      rfl

theorem divisorDeficit_eq_sum {d : ℕ} (hd : Squarefree d) :
    divisorDeficit d = ∑ p ∈ d.primeFactors, primeDeficit p := by
  rw [divisorDeficit, score_eq_sum hd, divisorScore, Nat.cast_sum, ← sum_sub_distrib]
  rfl

theorem divisorDeficit_nonneg {d : ℕ} (hd : Squarefree d) : 0 ≤ divisorDeficit d := by
  rw [divisorDeficit_eq_sum hd]
  exact sum_nonneg (fun _ hp => sub_nonneg.mpr (score_le_ceiling (Nat.prime_of_mem_primeFactors hp).pos))

/-- Unlike the box factor, this weight is multiplicative in the distinct
prime factors of a sieve divisor. -/
noncomputable def divisorWeight (μ : ℝ) (d : ℕ) : ℝ := (d:ℝ)⁻¹ * (2:ℝ)^(-μ*divisorDeficit d)

theorem divisorWeight_eq_prod {d : ℕ} (hd : Squarefree d) (μ : ℝ) :
    divisorWeight μ d = ∏ p ∈ d.primeFactors, (p:ℝ)⁻¹ * (2:ℝ)^(-μ*primeDeficit p) := by
  have invProd : (d:ℝ)⁻¹ = ∏ p ∈ d.primeFactors, (p:ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib (s := d.primeFactors) (fun p : ℕ => (p:ℝ)),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [divisorWeight, invProd, divisorDeficit_eq_sum hd, mul_sum,
    rpow_sum_of_pos (by norm_num : (0:ℝ) < 2), Finset.prod_mul_distrib]

/-- The per-prime factor used in the row with exponent `m = 4 * μ`. -/
theorem primeWeight_eq_power {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) :
    (p:ℝ)⁻¹ * (2:ℝ)^(-(m:ℝ)/4*primeDeficit p) =
      (p:ℝ)^(m-1 : ℕ)/(2:ℝ)^((m:ℝ)*CompletePrimes.score p/4) := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have htwo : 0 < (2:ℝ) := by norm_num
  have expEq : -(m:ℝ)/4*primeDeficit p =
      -((m:ℝ)*CompletePrimes.score p/4) + logb 2 (p:ℝ)*m := by
    unfold primeDeficit SievePointwise.score
    ring
  have pEq : (2:ℝ)^(logb 2 (p:ℝ)*m) = (p:ℝ)^m := by
    rw [rpow_mul htwo.le, rpow_logb htwo (by norm_num) pp, rpow_natCast]
  have product : (p:ℝ)⁻¹*(p:ℝ)^m = (p:ℝ)^(m-1 : ℕ) := by
    conv_lhs => rw [← rpow_natCast]
    rw [← rpow_natCast]
    rw [Nat.cast_sub hm, Nat.cast_one, rpow_sub pp, rpow_one, div_eq_mul_inv, mul_comm]
  rw [expEq, rpow_add htwo, pEq, rpow_neg htwo.le, div_eq_mul_inv, ← product]
  ring

/-- The number of supported moduli in a binary interval, divided by its
length, is bounded by the weighted sums for the residual score levels. -/
theorem density_le_profile {j B k : ℕ} {μ : ℝ} (hk : k ≤ B) (level : j ≤ 4*B) (hμ : 0 ≤ μ)
    (D : Finset ℕ) (weight : ℕ → ℝ)
    (supported : ∀ d ∈ D, Squarefree d ∧ divisorScore d ≤ j ∧
      2^(B-k) ≤ d ∧ d < 2^(B-k+1))
    (profile : ∀ u ∈ range (4*k+1),
      (∑ d ∈ D with j-divisorScore d=u, divisorWeight μ d) ≤ weight u) :
    (D.card : ℝ)/(2:ℝ)^(B-k : ℕ) ≤
      (2:ℝ)^(4*μ*k) * ∑ u ∈ range (4*k+1),
        weight u * ((2:ℝ)^(-μ*u) * min 2 ((2:ℝ)^((k:ℝ)-u/4))) := by
  let u (d : ℕ) := j-divisorScore d
  let price (i : ℕ) := (2:ℝ)^(-μ*i)* min 2 ((2:ℝ)^((k:ℝ)-i/4))
  have point (d : ℕ) (hm : d ∈ D) : u d ∈ range (4*k+1) ∧
      ((2:ℝ)^(B-k:ℕ))⁻¹ ≤ (2:ℝ)^(4*μ*k)* (divisorWeight μ d * price (u d)) := by
    obtain ⟨sq,cut,lo,hi⟩ := supported d hm
    have dpos : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero sq.ne_zero)
    have loR : (B:ℝ)-k ≤ logb 2 (d:ℝ) := by
      apply (le_logb_iff_rpow_le (by norm_num) dpos).mpr
      rw [← Nat.cast_sub hk, rpow_natCast]
      exact_mod_cast lo
    have hiR : logb 2 (d:ℝ) < (B:ℝ)-k+1 := by
      apply (logb_lt_iff_lt_rpow (by norm_num) dpos).mpr
      rw [← Nat.cast_sub hk, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, rpow_natCast]
      exact_mod_cast hi
    have levelR : (j:ℝ) ≤ 4*(B:ℝ) := by exact_mod_cast level
    have deficit := divisorDeficit_nonneg sq
    have eq : (u d : ℝ)+divisorDeficit d = (j:ℝ)-4*logb 2 (d:ℝ) := by
      dsimp only [u, divisorDeficit, SievePointwise.score]
      rw [Nat.cast_sub cut]
      ring
    have ub : (u d:ℝ) ≤ 4*(k:ℝ) := by linarith only [loR,levelR,deficit,eq]
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast ub)), ?_⟩
    have bound := divisorDeficitSummand levelR loR hiR eq deficit hμ
    rw [← Nat.cast_sub hk, rpow_natCast, rpow_logb (by norm_num) (by norm_num) dpos] at bound
    simpa only [price, divisorWeight, mul_assoc, mul_left_comm, mul_comm] using bound
  have nonnegative (i : ℕ) : 0 ≤ price i :=
    mul_nonneg (rpow_nonneg (by norm_num) _) (le_min (by norm_num) (rpow_nonneg (by norm_num) _))
  calc
    _ = ∑ _d ∈ D, ((2:ℝ)^(B-k:ℕ))⁻¹ := by simp [div_eq_mul_inv]
    _ ≤ ∑ d ∈ D, (2:ℝ)^(4*μ*k)*(divisorWeight μ d * price (u d)) :=
      sum_le_sum (fun d hd => (point d hd).2)
    _ = (2:ℝ)^(4*μ*k)*∑ i ∈ range (4*k+1),
        (∑ d ∈ D with u d=i, divisorWeight μ d)*price i := by
      rw [← mul_sum, ← sum_fiberwise_of_maps_to (fun d hd => (point d hd).1)]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
      apply sum_congr rfl
      intro d hd
      rw [(mem_filter.mp hd).2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (profile i hi) (nonnegative i))) (rpow_nonneg (by norm_num) _)

/-- The initial profile prices the residual score of the empty modulus. -/
noncomputable def slackPrice (μ : ℝ) (k u : ℕ) : ℝ :=
  if u ≤ 4*k then (2:ℝ)^(-μ*u) * min 2 ((2:ℝ)^((k:ℝ)-u/4)) else 0

theorem slackPrice_nonneg (μ : ℝ) (k u : ℕ) : 0 ≤ slackPrice μ k u := by
  unfold slackPrice
  split_ifs
  · exact mul_nonneg (rpow_nonneg (by norm_num) _) (le_min (by norm_num) (rpow_nonneg (by norm_num) _))
  · exact le_rfl

/-- The density bound in the form computed by the adaptive profile table. -/
theorem density_le_priced_sum {j B k : ℕ} {μ : ℝ} (hk : k ≤ B) (level : j ≤ 4*B) (hμ : 0 ≤ μ)
    (D : Finset ℕ)
    (supported : ∀ d ∈ D, Squarefree d ∧ divisorScore d ≤ j ∧
      2^(B-k) ≤ d ∧ d < 2^(B-k+1)) :
    (D.card : ℝ)/(2:ℝ)^(B-k : ℕ) ≤ (2:ℝ)^(4*μ*k) *
      ∑ d ∈ D, divisorWeight μ d * slackPrice μ k (j-divisorScore d) := by
  let residual (d : ℕ) := j-divisorScore d
  let rows (u : ℕ) := ∑ d ∈ D with residual d=u, divisorWeight μ d
  let f (d : ℕ) := divisorWeight μ d * slackPrice μ k (residual d)
  have group : (∑ u ∈ range (4*k+1), rows u * ((2:ℝ)^(-μ*u) * min 2 ((2:ℝ)^((k:ℝ)-u/4)))) =
      ∑ d ∈ D, f d := by
    calc
      _ = ∑ u ∈ range (4*k+1), ∑ d ∈ D with residual d=u, f d := by
        apply sum_congr rfl
        intro u hu
        rw [show rows u = ∑ d ∈ D with residual d=u, divisorWeight μ d by rfl, sum_mul]
        apply sum_congr rfl
        intro d hd
        simp only [f, (mem_filter.mp hd).2, slackPrice, ite_eq_left (show u ≤ 4*k from
          Nat.lt_succ_iff.mp (mem_range.mp hu))]
      _ = ∑ d ∈ D with residual d ∈ range (4*k+1), f d := sum_fiberwise_eq_sum_filter _ _ _ _
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases mem : residual d ∈ range (4*k+1)
        · rw [ite_eq_left mem]
        · have no : ¬residual d ≤ 4*k := fun le => mem (mem_range.mpr (Nat.lt_succ_of_le le))
          simp only [ite_eq_right mem, f, slackPrice, ite_eq_right no, mul_zero]
  rw [← show (∑ d ∈ D, divisorWeight μ d * slackPrice μ k (j-divisorScore d)) = ∑ d ∈ D, f d by rfl, ←group]
  exact density_le_profile hk level hμ D rows supported (fun _ _ => le_rfl)

end OppermannP2.DeficitSupport
