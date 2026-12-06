import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Finite inverse-power sums for the shared-modulus fold. -/

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real
open scoped Interval

noncomputable section

/-- An integral upper bound for any finite selected part of a decreasing
inverse-power tail. The first possible term is `a + 1`. -/
theorem inversePower_tail (K : Finset ℕ) {a : ℕ} {s : ℝ}
    (ha : 0 < a) (hs : 1 < s) (hK : ∀ e ∈ K, a < e) :
    (∑ e ∈ K, (e : ℝ) ^ (-s)) ≤ (a : ℝ) ^ (1 - s) / (s - 1) := by
  let N := max a (K.sup id)
  let g (x : ℝ) := x ^ (-s)
  have hN : a ≤ N := le_max_left ..
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hB : (0 : ℝ) < N := hA.trans_le (by exact_mod_cast hN)
  have hnon (e : ℕ) : 0 ≤ g e := rpow_nonneg (Nat.cast_nonneg _) _
  have anti : AntitoneOn g (Set.Icc (a : ℝ) (N : ℝ)) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (hA.trans_le hx.1) hxy (by linarith)
  let S := K.image (fun e => e - 1)
  have hS : S ⊆ Ico a N := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    have helo := hK e he
    have hehi : e ≤ N := (le_sup (f := id) he).trans (le_max_right ..)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hshift : (∑ e ∈ K, g e) = ∑ i ∈ S, g ((i + 1 : ℕ) : ℝ) := by
    rw [show S = K.image (fun e => e - 1) from rfl, sum_image]
    · apply sum_congr rfl
      intro e he
      rw [show e - 1 + 1 = e by have := hK e he; omega]
    · intro x hx y hy he
      change x - 1 = y - 1 at he
      have := hK x hx
      have := hK y hy
      omega
  change (∑ e ∈ K, g e) ≤ _
  rw [hshift]
  apply (sum_le_sum_of_subset_of_nonneg hS (fun e _ _ => hnon (e + 1))).trans
  apply (AntitoneOn.sum_le_integral_Ico hN anti).trans
  unfold g
  rw [integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hA hB⟩)]
  have hp : 0 ≤ (N : ℝ) ^ (-s + 1) := rpow_nonneg hB.le _
  have hh : (0 : ℝ) < s - 1 := by linarith
  rw [show -s + 1 = 1 - s by ring, show 1 - s = -(s - 1) by ring] at hp ⊢
  rw [div_neg, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith only [hp]) hh.le

private def residues : Finset ℕ := (range 210).filter (Nat.Coprime 210)

private theorem residue_card : residues.card = 48 := by decide +kernel

/-- Group by residue modulo 210. The quotient can start at 19 for every
class, allowing a single integral starting at 18 for all 48 classes. -/
theorem wheel_inversePower_le (K : Finset ℕ) {s : ℝ} (hs : 1 < s)
    (hK : ∀ e ∈ K, 3998 ≤ e ∧ Nat.Coprime e 210) :
    (∑ e ∈ K, (e : ℝ) ^ (-s)) ≤
      48 * (210 : ℝ) ^ (-s) * ((18 : ℝ) ^ (1 - s) / (s - 1)) := by
  classical
  have hm (e : ℕ) (he : e ∈ K) : e % 210 ∈ residues := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd 210 (e % 210) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact (hK e he).2.symm
  rw [← sum_fiberwise_of_maps_to hm (fun e => (e : ℝ) ^ (-s))]
  have hbin (r : ℕ) (_hr : r ∈ residues) :
      (∑ e ∈ K.filter (fun e => e % 210 = r), (e : ℝ) ^ (-s)) ≤
        (210 : ℝ) ^ (-s) * ((18 : ℝ) ^ (1 - s) / (s - 1)) := by
    let E := K.filter (fun e => e % 210 = r)
    let Q := E.image (fun e => e / 210)
    have hq (e : ℕ) (he : e ∈ E) : 18 < e / 210 := by
      have h := (hK e (mem_filter.mp he).1).1
      omega
    have hQ : ∀ q ∈ Q, 18 < q := by
      intro q hqQ
      obtain ⟨e, he, rfl⟩ := mem_image.mp hqQ
      exact hq e he
    have hinj : Set.InjOn (fun e : ℕ => e / 210) E := by
      intro x hx y hy hxy
      change x / 210 = y / 210 at hxy
      have h₁ := (mem_filter.mp (show x ∈ E from hx)).2
      have h₂ := (mem_filter.mp (show y ∈ E from hy)).2
      omega
    have hquot (e : ℕ) (he : e ∈ E) :
        (e : ℝ) ^ (-s) ≤ (210 : ℝ) ^ (-s) * ((e / 210 : ℕ) : ℝ) ^ (-s) := by
      rw [← mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      apply rpow_le_rpow_of_nonpos (by have := hq e he; positivity) _ (by linarith)
      exact_mod_cast (show 210 * (e / 210) ≤ e by
        simpa only [Nat.mul_comm] using Nat.div_mul_le_self e 210)
    calc
      _ ≤ ∑ e ∈ E, (210 : ℝ) ^ (-s) * ((e / 210 : ℕ) : ℝ) ^ (-s) := sum_le_sum hquot
      _ = (210 : ℝ) ^ (-s) * ∑ q ∈ Q, (q : ℝ) ^ (-s) := by
        rw [mul_sum, show Q = E.image (fun e => e / 210) from rfl, sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inversePower_tail Q (by decide) hs hQ) (by positivity)
  exact (sum_le_sum hbin).trans_eq (by
    simp only [sum_const, nsmul_eq_mul, residue_card, Nat.cast_ofNat]
    ring)

theorem wheel_three_halves (K : Finset ℕ)
    (hK : ∀ e ∈ K, 3998 ≤ e ∧ Nat.Coprime e 210) :
    (∑ e ∈ K, (e : ℝ) ^ (-(3 / 2) : ℝ)) ≤ 0.00744 := by
  refine (wheel_inversePower_le K (s := 3 / 2) (by norm_num) hK).trans ?_
  rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, rpow_neg (by norm_num : (0 : ℝ) ≤ 18),
    rpow_neg (by norm_num : (0 : ℝ) ≤ 210),
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num : (0 : ℝ) < 210),
    rpow_one, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have hprod : sqrt (210 : ℝ) * sqrt 18 = sqrt 3780 := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 210)]
    norm_num
  have hr : (96 / 210 : ℝ) ≤ 0.00744 * sqrt 3780 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num)
    rw [mul_pow, sq_sqrt (by norm_num)]
    norm_num
  have heq : (48 * (210 * sqrt 210)⁻¹ * ((sqrt 18)⁻¹ / (1 + 1/2 - 1)) : ℝ) =
      (96 / 210) / (sqrt 210 * sqrt 18) := by ring
  rw [heq, hprod]
  exact (div_le_iff₀ (by positivity)).mpr hr

theorem wheel_two (K : Finset ℕ)
    (hK : ∀ e ∈ K, 3998 ≤ e ∧ Nat.Coprime e 210) :
    (∑ e ∈ K, (e : ℝ) ^ (-(2 : ℝ))) ≤ 0.000061 := by
  refine (wheel_inversePower_le K (s := 2) (by norm_num) hK).trans ?_
  rw [show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num,
    rpow_neg (by norm_num : (0 : ℝ) ≤ 210), rpow_neg (by norm_num : (0 : ℝ) ≤ 18), rpow_one]
  norm_num

/-- For a dyadic short axis (P) at least (X^{.02}), the larger folds
have total inverse-three-halves weight at most (8X^{-.01}). -/
theorem large_fold_mass {P : ℕ} {X : ℝ} (xp : 0 < X) (hP : X ^ (0.02 : ℝ) ≤ P)
    (hdiv : 16 ∣ P) (K : Finset ℕ) (hK : ∀ e ∈ K, P / 16 < e) :
    (∑ e ∈ K, (e : ℝ) ^ (-(3 / 2) : ℝ)) ≤ 8 * X ^ (-(0.01 : ℝ)) := by
  have eqP : ((P / 16 : ℕ) : ℝ) * 16 = P := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  have Ppos : 0 < P := by
    exact_mod_cast (rpow_pos_of_pos xp (0.02 : ℝ)).trans_le hP
  have qpos : 0 < P / 16 := by
    have h := Nat.div_mul_cancel hdiv
    omega
  refine (inversePower_tail K qpos (by norm_num : (1 : ℝ) < 3 / 2) hK).trans ?_
  have goal : (X ^ (0.02 : ℝ) / 16) ≤ ((P / 16 : ℕ) : ℝ) :=
    (div_le_iff₀ (by norm_num)).mpr (hP.trans_eq eqP.symm)
  have hpow := rpow_le_rpow_of_nonpos (show 0 < X ^ (0.02 : ℝ) / 16 by positivity)
    goal (show (1 : ℝ) - 3 / 2 ≤ 0 by norm_num)
  refine (div_le_div_of_nonneg_right hpow (by norm_num)).trans_eq ?_
  rw [div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 16), ← rpow_mul xp.le,
    show (0.02 : ℝ) * (1 - 3 / 2) = -(0.01 : ℝ) by norm_num,
    show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
    ← sqrt_eq_rpow, show sqrt 16 = 4 by norm_num]
  ring

/-- Ceiling inflation is paid using the same denominator on both axes. -/
theorem folded_ceil_le {m e c : ℝ} (he : 0 < e) (hm : 0 ≤ m)
    (hscale : e ≤ c * m) : (⌈m / e⌉₊ : ℝ) ≤ (1 + c) * (m / e) := by
  have h := (Nat.ceil_lt_add_one (div_nonneg hm he.le)).le
  have h₁ : 1 ≤ c * (m / e) := by
    rw [← mul_div_assoc]
    exact (one_le_div he).mpr hscale
  calc
    _ ≤ m / e + 1 := h
    _ ≤ m / e + c * (m / e) := add_le_add_right h₁ _
    _ = _ := by ring

private theorem height_exp_lower {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) :
    X ^ (-(0.01 : ℝ)) ≤ 1 / 250000 := by
  have h : (500 : ℝ) ≤ exp 7.15 := by
    apply le_trans _ (sum_le_exp_of_nonneg (x := 7.15) (by norm_num) 8)
    norm_num [sum_range_succ, Nat.factorial_succ]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 500) h 2
  rw [← exp_nat_mul, show (2 : ℕ) * (7.15 : ℝ) = 14.30 by norm_num] at hs
  have he : (250000 : ℝ) ≤ exp (0.01 * log X) := by
    apply (show (250000 : ℝ) ≤ 500 ^ 2 by norm_num).trans (hs.trans (exp_le_exp.mpr ?_))
    linarith only [hL]
  rw [rpow_neg xp.le, rpow_def_of_pos xp, mul_comm, one_div]
  exact inv_anti₀ (by norm_num) he

/-- The inflation-weighted principal fold mass is at most .0083. The
cutoff can be applied pointwise in the short axis of each actual box. -/
theorem folded_principal_mass {P : ℕ} {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hP : X ^ (0.02 : ℝ) ≤ P) (hdiv : 16 ∣ P) (K : Finset ℕ)
    (hK : ∀ e ∈ K, 3998 ≤ e ∧ Nat.Coprime e 210) :
    (∑ e ∈ K, (if e ≤ P / 16 then (1.1 : ℝ) else 2.83) * (e : ℝ) ^ (-(3 / 2) : ℝ)) ≤
      0.0083 := by
  classical
  let S := K.filter (fun e => e ≤ P / 16)
  let T := K.filter (fun e => ¬e ≤ P / 16)
  have hS := wheel_three_halves S (fun e he => hK e (mem_filter.mp he).1)
  have hT := large_fold_mass xp hP hdiv T (fun e he => lt_of_not_ge (mem_filter.mp he).2)
  have h := sum_filter_add_sum_filter_not K (fun e => e ≤ P / 16)
    (fun e : ℕ => (if e ≤ P / 16 then (1.1 : ℝ) else 2.83) * (e : ℝ) ^ (-(3 / 2) : ℝ))
  change (∑ e ∈ S, _) + (∑ e ∈ T, _) = _ at h
  rw [← h]
  have hs : (∑ e ∈ S, (if e ≤ P / 16 then (1.1 : ℝ) else 2.83) * (e : ℝ) ^ (-(3 / 2) : ℝ)) =
      1.1 * ∑ e ∈ S, (e : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => by rw [if_pos (mem_filter.mp he).2]
  have ht : (∑ e ∈ T, (if e ≤ P / 16 then (1.1 : ℝ) else 2.83) * (e : ℝ) ^ (-(3 / 2) : ℝ)) =
      2.83 * ∑ e ∈ T, (e : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => by rw [if_neg (mem_filter.mp he).2]
  rw [hs, ht]
  linarith only [hS, hT, height_exp_lower xp hL]

end

end OppermannP2.ScoreSieveDyadicBudget
