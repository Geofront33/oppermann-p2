module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace LegendreP2.PrimeSquareDensity

private theorem neg_two (t : ℝ) : t ^ (-2 : ℝ) = 1/t^2 := by
  calc
    _ = t ^ ((-2 : ℤ) : ℝ) := by norm_num
    _ = _ := by rw [Real.rpow_intCast]; norm_num [zpow_neg, one_div]

private theorem neg_three (t : ℝ) : t ^ (-3 : ℝ) = 1/t^3 := by
  calc
    _ = t ^ ((-3 : ℤ) : ℝ) := by norm_num
    _ = _ := by rw [Real.rpow_intCast]; norm_num [zpow_neg, one_div]

private theorem int_two {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1/t^2) (Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [neg_two] using integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha

private theorem int_three {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1/t^3) (Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [neg_three] using integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) ha

private theorem eval_two {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ici a, 1/t^2) = 1/a := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha
  rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one] at h
  simpa only [neg_two, div_neg, div_one, neg_neg, one_div] using h

private theorem eval_three {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ici a, 1/t^3) = 1 / (2*a^2) := by
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_rpow_of_lt (a := -3) (by norm_num) ha
  rw [show (-3:ℝ)+1 = -2 by norm_num, neg_two] at h
  simp_rw [neg_three] at h
  rw [h]
  field_simp

/-- Integrating the counting function against the derivative of the weight gives
a bound uniform over every finite selection of points above the real cutoff. -/
theorem finite_bound (S : Finset ℕ) {z : ℝ} (hz : 0 < z)
    (hS : ∀ p ∈ S, z ≤ (p : ℝ))
    (hcount : ∀ t : ℝ, z ≤ t →
      ((S.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) ≤ 192/1001 * (t-z) + 64) :
    ∑ p ∈ S, 1 / (p : ℝ)^2 ≤ (192/1001)/z + 64/z^2 := by
  classical
  let A : ℝ := 192/1001
  let kernel := fun t : ℝ => 2 * (1/t^3)
  let f := fun (p : ℕ) => (Ici (p : ℝ)).indicator kernel
  have ik : IntegrableOn kernel (Ici z) := (int_three hz).const_mul 2
  have integrable_point (p : ℕ) : IntegrableOn (f p) (Ici z) := ik.indicator measurableSet_Ici
  have val (p : ℕ) (hp : p ∈ S) :
      (∫ t in Ici z, f p t) = 1 / (p : ℝ)^2 := by
    dsimp [f]
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr (hS p hp))]
    rw [show kernel = (fun t : ℝ => 2 * (1/t^3)) by rfl, integral_const_mul,
      eval_three (hz.trans_le (hS p hp))]
    ring
  let g := fun t : ℝ => (2*A)*(1/t^2) + (64-A*z)*2*(1/t^3)
  have ig : IntegrableOn g (Ici z) :=
    ((int_two hz).const_mul _).add ((int_three hz).const_mul _)
  calc
    _ = ∫ t in Ici z, ∑ p ∈ S, f p t := by
      rw [integral_finsetSum _ (fun p _ => integrable_point p)]
      exact Finset.sum_congr rfl fun p hp => (val p hp).symm
    _ ≤ ∫ t in Ici z, g t := by
      apply setIntegral_mono_on (integrable_finsetSum _ (fun p _ => integrable_point p)) ig measurableSet_Ici
      intro t ht
      have ht₀ := hz.trans_le ht
      have eq : ∑ p ∈ S, f p t = ((S.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) * kernel t := by
        simp [f, Set.indicator_apply, ← Finset.sum_filter]
      rw [eq]
      calc
        _ ≤ (A*(t-z)+64)*kernel t := mul_le_mul_of_nonneg_right (hcount t ht) (by dsimp [kernel]; positivity)
        _ = g t := by dsimp [g,kernel]; field_simp; ring
    _ = _ := by
      dsimp [g]
      rw [integral_add ((int_two hz).const_mul _) ((int_three hz).const_mul _),
        integral_const_mul, integral_const_mul, eval_two hz, eval_three hz]
      dsimp [A]
      field_simp
      ring

/-- Every finite selection obeying the same density estimate gives a
summable series on the selected arithmetic set and the same bound for its sum. -/
theorem tsum_bound (P : ℕ → Prop) {z : ℝ} (hz : 0 < z)
    (hcount : ∀ S : Finset ℕ, (∀ p ∈ S, P p ∧ z ≤ (p : ℝ)) →
      ∀ t : ℝ, z ≤ t →
        ((S.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) ≤ 192/1001 * (t-z) + 64) :
    (Summable fun p : {n : ℕ // P n ∧ z ≤ (n : ℝ)} => 1 / (p.val : ℝ)^2) ∧
    (∑' p : {n : ℕ // P n ∧ z ≤ (n : ℝ)}, 1 / (p.val : ℝ)^2) ≤ (192/1001)/z + 64/z^2 := by
  let e := Function.Embedding.subtype (fun n : ℕ => P n ∧ z ≤ (n : ℝ))
  have bound (s : Finset {n : ℕ // P n ∧ z ≤ (n : ℝ)}) :
      ∑ p ∈ s, 1 / (p.val : ℝ)^2 ≤ (192/1001)/z + 64/z^2 := by
    have good : ∀ p ∈ s.map e, P p ∧ z ≤ (p : ℝ) := by
      intro p hp
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp
      exact v.property
    simpa [e] using finite_bound (s.map e) hz (fun p hp => (good p hp).2) (hcount _ good)
  have nn : 0 ≤ fun p : {n : ℕ // P n ∧ z ≤ (n : ℝ)} => 1 / (p.val : ℝ)^2 :=
    fun _ => by positivity
  exact ⟨summable_of_sum_le nn bound, Real.tsum_le_of_sum_le nn bound⟩

theorem budget_lt {z : ℝ} (hz : 8192 ≤ z) : (192/1001)/z + 64/z^2 < 1/(5*z) := by
  have hzpos : 0 < z := by linarith
  field_simp
  nlinarith

end LegendreP2.PrimeSquareDensity
