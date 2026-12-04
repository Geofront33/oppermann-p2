import OppermannP2.Analytic.SchoenfeldUpstream
import OppermannP2.Analytic.ButheSegmentPsiStage22A
import Batteries.Tactic.OpenPrivate

/-! Use checked small prime-power arguments to sharpen the compact Schoenfeld transfer. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev
open ButheTransfer (psiBand_direct_4195328)
open private le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer
open private power_div_exp_le theta4_of_sqrt_log_sq_at from OppermannP2.Analytic.ExplicitChebyshevTail

private theorem smallPsi {x : ℝ} (lo : 100 ≤ x) (hi : x ≤ 4195328) : psi x ≤ (11/10)*x := by
  obtain ⟨lower, _⟩ := abs_le.mp (psiBand_direct_4195328 x lo hi)
  have s : 10 ≤ sqrt x := by
    simpa only [show sqrt (100:ℝ)=10 by norm_num] using sqrt_le_sqrt lo
  have w : 10*sqrt x ≤ x := by
    simpa only [← pow_two, sq_sqrt (by positivity : 0 ≤ x)] using
      mul_le_mul_of_nonneg_right s (sqrt_nonneg x)
  linarith only [lower,w,s]

/-- At the two largest prime-power arguments, the directly checked ψ band
prices the correction. The remaining fifth-root term uses Mathlib's global bound. -/
theorem psi_sub_theta_compact {x : ℝ} (lo : (2:ℝ)^28 ≤ x) (hi : x ≤ (2:ℝ)^32) :
    psi x-theta x ≤ 2*sqrt x := by
  have xo : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 2^28).trans lo
  have xp := zero_lt_one.trans_le xo
  have sLo : 100 ≤ sqrt x := by
    simpa only [show sqrt (100^2:ℝ)=100 by norm_num] using
      sqrt_le_sqrt ((by norm_num : (100^2:ℝ) ≤ 2^28).trans lo)
  have sHi : sqrt x ≤ 4195328 := (sqrt_le_sqrt hi).trans (by
    rw [show (2:ℝ)^32 = (65536:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]
    norm_num)
  let u := x^(3:ℝ)⁻¹
  let v := x^(5:ℝ)⁻¹
  have uLo : 100 ≤ u := le_root_of_pow_le (d:=3) (by norm_num) (by decide)
    ((by norm_num : (100^3:ℝ) ≤ 2^28).trans lo)
  have sixth : 16 ≤ x^(6:ℝ)⁻¹ := le_root_of_pow_le (d:=6) (by norm_num) (by decide)
    ((by norm_num : (16^6:ℝ) ≤ 2^28).trans lo)
  have uBound : 16*u ≤ sqrt x := by
    calc
      _ ≤ x^(6:ℝ)⁻¹*u := mul_le_mul_of_nonneg_right sixth (by dsimp [u]; positivity)
      _ = _ := by
        dsimp [u]
        rw [← rpow_add xp, sqrt_eq_rpow]
        congr 1
        norm_num
  have sPos := sqrt_nonneg x
  have uHi : u ≤ 4195328 := by linarith only [uBound,sHi]
  have tenth : 256 ≤ x^(3/10:ℝ) := by
    have low : (256:ℝ)^10 ≤ x^3 := (by norm_num : (256:ℝ)^10 ≤ ((2:ℝ)^28)^3).trans
      (pow_le_pow_left₀ (by positivity) lo 3)
    have bound := le_root_of_pow_le (d:=10) (by norm_num : (0:ℝ) ≤ 256) (by decide) low
    rw [← rpow_natCast, ← rpow_mul xp.le] at bound
    norm_num at bound
    exact bound
  have vBound : 256*v ≤ sqrt x := by
    calc
      _ ≤ x^(3/10:ℝ)*v := mul_le_mul_of_nonneg_right tenth (by dsimp [v]; positivity)
      _ = _ := by
        dsimp [v]
        rw [← rpow_add xp, sqrt_eq_rpow]
        congr 1
        norm_num
  have vPsi : psi v ≤ 6*v := by
    have nonneg : 0 ≤ v := by dsimp [v]; positivity
    have budget : log 4+4 ≤ 6 := by
      rw [show (4:ℝ)=2^2 by norm_num, log_pow]
      norm_num at *
      linarith only [log_two_lt_d9]
    exact (psi_le_const_mul_self nonneg).trans (mul_le_mul_of_nonneg_right budget nonneg)
  have add := psi_sub_theta_le_psi_add_psi_add_psi x
  change psi x-theta x ≤ psi (x^(2:ℝ)⁻¹)+psi u+psi v at add
  rw [show (2:ℝ)⁻¹=1/2 by norm_num, ← sqrt_eq_rpow] at add
  linarith only [add,smallPsi sLo sHi,smallPsi uLo uHi,vPsi,uBound,vBound,sPos]

private theorem compact_transfer {x : ℝ} (lo : (2:ℝ)^28 ≤ x) (hi : x ≤ (2:ℝ)^32)
    (psiBound : |psi x-x| ≤ sqrt x*(log x)^2/(8*π)) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  have xp := (by positivity : (0:ℝ) < 2^28).trans_le lo
  let L := log x
  let L₀ : ℝ := 97/5
  let C : ℝ := 25/628+2/L₀^2
  have l₀ : 0 < L₀ := by norm_num [L₀]
  have above : L₀ ≤ L := by
    have lg := log_le_log (by positivity : (0:ℝ) < 2^28) lo
    rw [log_pow] at lg
    norm_num [L₀] at lg ⊢
    linarith only [lg,log_two_gt_d9]
  have lp := l₀.trans_le above
  have piBound : (628/25:ℝ) ≤ 8*π := by linarith only [pi_gt_d2]
  have lead : |psi x-x| ≤ (25/628:ℝ)*sqrt x*L^2 := by
    refine psiBound.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num) piBound).trans_eq ?_)
    dsimp [L]
    ring
  have correction : 2*sqrt x ≤ (2/L₀^2)*sqrt x*L^2 := by
    have product := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l₀.le above 2)
      (by positivity : 0 ≤ (2/L₀^2)*sqrt x)
    calc
      _ = L₀^2*((2/L₀^2)*sqrt x) := by field_simp [l₀.ne']
      _ ≤ L^2*((2/L₀^2)*sqrt x) := product
      _ = _ := by ring
  have triangle : |theta x-x| ≤ |psi x-x| + (psi x-theta x) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))]
    convert abs_sub (psi x-x) (psi x-theta x) using 2
    ring
  have bound : |theta x-x| ≤ C*sqrt x*L^2 := by
    dsimp only [C]
    linarith only [triangle,lead,psi_sub_theta_compact lo hi,correction]
  have e9 : (2.7182818283:ℝ)^9 ≤ exp 9 := calc
    _ ≤ (exp 1)^9 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  have eSmall : (2:ℝ) ≤ exp (7/10) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=7/10) (by norm_num) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have e : (2.7182818283:ℝ)^9*2 ≤ exp ((1/2:ℝ)*L₀) := by
    rw [show (1/2:ℝ)*L₀=9+7/10 by norm_num [L₀],exp_add]
    exact mul_le_mul e9 eSmall (by norm_num) (exp_pos _).le
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have base : C*(L₀^6/exp ((1/2:ℝ)*L₀)) ≤ 151.3 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by norm_num) e) c0).trans ?_
    norm_num [L₀,C]
  have decrease := power_div_exp_le (n:=6) (rate:=(1/2:ℝ)) l₀ above (by norm_num [L₀])
  have envelope := (mul_le_mul_of_nonneg_left decrease c0).trans base
  rw [← mul_div_assoc, div_le_iff₀ (exp_pos _)] at envelope
  have root : exp ((1/2:ℝ)*L) = sqrt x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp]
    congr 1
    dsimp [L]
    ring
  rw [root] at envelope
  exact theta4_of_sqrt_log_sq_at xp.le lp bound envelope

theorem theta4_tail_of_rh28 (rh : RiemannHypothesis) {x : ℝ} (lo : (2:ℝ)^28 ≤ x) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  by_cases hi : (2:ℝ)^32 ≤ x
  · exact theta4_tail_of_rh32 rh hi
  · exact compact_transfer lo (lt_of_not_ge hi).le
      (SchoenfeldRH.schoenfeld_large_of_RH rh x ((by norm_num : (30000:ℝ) ≤ 2^28).trans lo)).le

#print axioms psi_sub_theta_compact
#print axioms theta4_tail_of_rh28

end OppermannP2.SchoenfeldUpstream
