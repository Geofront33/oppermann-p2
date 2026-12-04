module

public import LegendreP2.NestedModel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

namespace LegendreP2.NestedModel

private def summand (i : ℕ) : ℤ := (10^12 : ℕ) / (i+1)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem harmonic_floor :
    sumBins summand 0 14 = 10281306702051 := by decide +kernel

private theorem rounded_sum : (∑ i ∈ Finset.range 16384,summand i) = 10281306702051 := by
  have e := harmonic_floor
  rw [binary_sum] at e
  change (∑ i ∈ Finset.range 16384,summand (0+i)) = _ at e
  simpa only [zero_add] using e

/-- The coefficient 2 exp(γ) in the linear-sieve model exceeds the lower
    endpoint used in the computed margin. -/
theorem gamma_lower : (3.562:ℝ) ≤ 2*Real.exp Real.eulerMascheroniConstant := by
  have bound (i : ℕ) : (summand i:ℚ) / 10^12 ≤ ((i+1:ℕ):ℚ)⁻¹ := by
    have z : (0:ℚ) < (i+1:ℕ) := by exact_mod_cast (Nat.succ_pos i)
    rw [← one_div, div_le_div_iff₀ (by norm_num) z, one_mul]
    have h : 10^12/(i+1)*(i+1) ≤ 10^12 := Nat.div_mul_le_self .. 
    dsimp [summand]
    exact_mod_cast h
  have total := Finset.sum_le_sum (s:=Finset.range 16384) (fun i _ => bound i)
  rw [← Finset.sum_div, ← Int.cast_sum, rounded_sum] at total
  change (10281306702051:ℚ) / 10^12 ≤ harmonic 16384 at total
  have prev : harmonic 16384 = harmonic 16383 + (16384:ℚ)⁻¹ := harmonic_succ _
  rw [prev] at total
  have hh : (10.28124566:ℚ) ≤ harmonic 16383 := by linarith
  have g := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 16383
  rw [Real.eulerMascheroniSeq] at g
  have logid : Real.log ((16383:ℕ)+1:ℝ) = 14 * Real.log 2 := by
    rw [show ((16383:ℕ)+1:ℝ)=(2:ℝ)^14 by norm_num,Real.log_pow]; norm_num
  rw [logid] at g
  have two := (MainTerm.log_bounds 2 0 0.693147181 15 (by norm_num)
    (by decide +kernel) (by decide +kernel)).2
  have hh' : (10.28124566:ℝ) ≤ (harmonic 16383:ℝ) := (by norm_num : (10.28124566:ℝ) ≤ ((10.28124566:ℚ):ℝ)).trans (Rat.cast_le.mpr hh)
  have g' : (0.57718:ℝ) ≤ Real.eulerMascheroniConstant := by
    norm_num at two
    linarith only [hh',g,two]
  have ex := Real.sum_le_exp_of_nonneg (x:=(0.57718:ℝ)) (by norm_num) 9
  have le := Real.exp_le_exp.mpr g'
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at ex
  linarith only [le,ex]

/-- Upper endpoint for the same coefficient in the two presieve losses. -/
theorem gamma_upper : 2*Real.exp Real.eulerMascheroniConstant < (3.563:ℝ) := by
  have bound (i : ℕ) : ((i+1:ℕ):ℚ)⁻¹ ≤ ((summand i:ℚ)+1)/10^12 := by
    have z : (0:ℚ) < (i+1:ℕ) := by exact_mod_cast Nat.succ_pos i
    rw [← one_div,div_le_div_iff₀ z (by norm_num),one_mul]
    have h := (Nat.lt_mul_div_succ (10^12) (Nat.succ_pos i)).le
    dsimp [summand]; push_cast
    rw [mul_comm] at h
    exact_mod_cast h
  have total := Finset.sum_le_sum (s:=Finset.range 16384) (fun i _ => bound i)
  rw [← Finset.sum_div,Finset.sum_add_distrib,←Int.cast_sum,rounded_sum] at total
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at total
  change harmonic 16384 ≤ ((10281306702051:ℚ) + 16384)/10^12 at total
  have hl := (MainTerm.log_bounds 2 0.693147180 1 15 (by norm_num)
    (by decide +kernel) (by decide +kernel)).1
  have hu := (MainTerm.log_bounds (3563/2000) 0.5773 1 15 (by norm_num)
    (by decide +kernel) (by decide +kernel)).1
  have g := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16384
  simp only [Real.eulerMascheroniSeq',show (16384:ℕ) ≠ 0 by decide,if_false] at g
  have ht : Real.log (16384:ℕ) = 14*Real.log 2 := by
    rw [show ((16384:ℕ):ℝ)=(2:ℝ)^14 by norm_num,Real.log_pow]; norm_num
  rw [ht] at g
  have lim : (harmonic 16384:ℝ) ≤ (((10281306702051:ℚ)+16384)/10^12:ℚ) := Rat.cast_le.mpr total
  have lim' : (harmonic 16384:ℝ) ≤ 10.281307 := lim.trans (by norm_num)
  norm_num at hl hu
  have hh : Real.eulerMascheroniConstant < Real.log (3563/2000:ℝ) := by linarith only [g,lim',hl,hu]
  have ex := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<3563/2000)).mp hh
  linarith only [ex]

end LegendreP2.NestedModel
