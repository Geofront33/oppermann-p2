module

public import LegendreP2.PreSieve
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace LegendreP2.PreSieve
open Finset

noncomputable def cutOrder (L : ℝ) := 2 * ⌈Real.log L+12⌉₊

private theorem log_endpoint : 18 < Real.log 100000000 ∧ Real.log 100000000 < 19 := by
  have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by simp
  have h19 : Real.exp 19 = Real.exp 1 ^ 19 := by simp
  constructor
  · apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    rw [h18]
    calc
      _ ≤ (2.7182818286 : ℝ)^18 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
      _ < _ := by norm_num
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [h19]
    calc
      _ < (2.7182818283 : ℝ)^19 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _

theorem cut_bounds {L : ℝ} (hL : 100000000 ≤ L) :
    Even (cutOrder L) ∧ 62 ≤ cutOrder L ∧
    2 * (Real.log L+12) ≤ cutOrder L ∧ 100*(cutOrder L:ℝ) ≤ 0.000065*L := by
  have hp : 0 < L := by linarith
  have hlog : 18 < Real.log L :=
    log_endpoint.1.trans_le (Real.log_le_log (by norm_num) hL)
  have hceil : 31 ≤ ⌈Real.log L+12⌉₊ := Nat.add_one_le_ceil_iff.mpr (by push_cast; linarith)
  refine ⟨even_two_mul _, Nat.mul_le_mul_left 2 hceil, ?_, ?_⟩
  · unfold cutOrder
    push_cast
    linarith only [Nat.le_ceil (Real.log L+12)]
  · have upper := Real.log_le_sub_one_of_pos (show 0 < L/100000000 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at upper
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.log L+12 by linarith)
    unfold cutOrder
    push_cast
    linarith only [upper,h,log_endpoint.2,hL]

theorem support_bound {B T : Finset ℕ} {J : ℕ} (hT : T ⊆ B) (hJ : T.card ≤ J)
    (hB : ∀ p ∈ B, (p:ℝ) ≤ Real.exp 100) :
    (∏ p ∈ T, (p:ℝ)) ≤ Real.exp (100*J) := by
  calc
    _ ≤ ∏ _p ∈ T, Real.exp 100 := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => hB p (hT hp))
    _ = Real.exp ((T.card:ℝ)*100) := by simp [Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast (by omega : T.card*100 ≤ 100*J))

theorem cut_support_scale {L : ℝ} (hL : 100000000 ≤ L) :
    Real.exp (100*cutOrder L) ≤ (Real.exp L)^(0.000065:ℝ) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  exact Real.exp_le_exp.mpr (by linarith only [(cut_bounds hL).2.2.2])

private theorem six_bound : 6 * Real.exp 1 < 62 * Real.exp (-1.25) := by
  have he := Real.exp_bound_div_one_sub_of_interval (x:=1/4) (by norm_num) (by norm_num)
  have hj : Real.exp (1/4) ≤ 4/3 := by norm_num at he ⊢; linarith
  have h1 : Real.exp 1 ≤ 11/4 := by linarith only [Real.exp_one_lt_d9]
  have h2 := mul_le_mul h1 h1 (Real.exp_pos _).le (by norm_num)
  have h3 := mul_le_mul h2 hj (Real.exp_pos _).le (by norm_num)
  rw [Real.exp_neg]
  apply (lt_mul_inv_iff₀ (Real.exp_pos _)).mpr
  have h4 : Real.exp 1 * Real.exp 1.25 = (Real.exp 1 * Real.exp 1) * Real.exp (1/4) := by
    rw [←Real.exp_add, ←Real.exp_add, ←Real.exp_add]
    norm_num
  linarith only [h3,h4]

/-- The tail in the independent model after truncating at order J.
The only prime-distribution input here is the reciprocal mass bound. -/
theorem exp_error {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {L : ℝ} (hL : 100000000 ≤ L)
    (hsum : (∑ p ∈ B, (p:ℝ)⁻¹) ≤ 6) :
    let J := cutOrder L
    BlockSieve.coeff B J < Real.exp (-1.25*J) ∧
    Real.exp (-1.25*J) ≤ Real.exp (-30) * L^(-5/2:ℝ) := by
  dsimp only
  let J := cutOrder L
  obtain ⟨hev, h62, hsize, _⟩ := cut_bounds hL
  change Even J at hev
  change 62 ≤ J at h62
  change 2 * (Real.log L+12) ≤ (J:ℝ) at hsize
  have hJ : 0 < J := by omega
  have hJr : 0 < (J:ℝ) := by exact_mod_cast hJ
  have h6r : (62:ℝ) ≤ J := by exact_mod_cast h62
  have facpos : 0 < (J.factorial:ℝ) := by exact_mod_cast J.factorial_pos
  have hjexp := Real.pow_div_factorial_le_exp J (Nat.cast_nonneg J : 0 ≤ (J:ℝ)) J
  have hbase : (6:ℝ)/J * Real.exp 1 < Real.exp (-1.25) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hJr]
    calc
      _ < 62 * Real.exp (-1.25) := six_bound
      _ ≤ _ := by rw [mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right h6r (Real.exp_pos _).le
  constructor
  · have hz := (model_bounds B hB J hev).2.2
    calc
      BlockSieve.coeff B J ≤ (∑ p ∈ B, (p:ℝ)⁻¹)^J / J.factorial := hz.1 ▸ hz.2
      _ ≤ (6:ℝ)^J / J.factorial := by gcongr
      _ = (6/(J:ℝ))^J * ((J:ℝ)^J/J.factorial) := by
        rw [←mul_div_assoc, ←mul_pow, div_mul_cancel₀ _ hJr.ne']
      _ ≤ (6/(J:ℝ))^J * Real.exp J := mul_le_mul_of_nonneg_left hjexp (by positivity)
      _ = (6/(J:ℝ) * Real.exp 1)^J := by rw [mul_pow,←Real.exp_nat_mul, mul_one]
      _ < (Real.exp (-1.25))^J := pow_lt_pow_left₀ hbase (by positivity) hJ.ne'
      _ = Real.exp (-1.25*(J:ℝ)) := by rw [←Real.exp_nat_mul,mul_comm]
  · rw [Real.rpow_def_of_pos (by linarith : 0 < L), ←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

/-- The two ordinary model means can have either sign. -/
theorem base_model_loss {U V Z low high M : ℝ} (hu : 0 ≤ U-V) (hz : U-V ≤ Z)
    (hM : 0 ≤ M) (hl : |low| ≤ M) (hh : |high| ≤ M) :
    V*low-2*Z*M ≤ U*low-Z*high ∧ U*high ≤ V*high+Z*M := by
  obtain ⟨hl1, _⟩ := abs_le.mp hl
  obtain ⟨_, hh2⟩ := abs_le.mp hh
  have hzm := mul_le_mul_of_nonneg_right hz hM
  have hzl := mul_le_mul_of_nonneg_left hl1 hu
  have hzh := mul_le_mul_of_nonneg_left hh2 (hu.trans hz)
  have hph := mul_le_mul_of_nonneg_left hh2 hu
  constructor <;> nlinarith only [hzm,hzl,hzh,hph]

end LegendreP2.PreSieve
