import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the complete equal-frequency moment with the old dyadic
majorant on the diagonal. No non-equal-frequency term is compared here. -/

namespace OppermannP2.SincDiagonalComparison

open Real

theorem ratio {Q N S : ℝ} (q0 : 0 < Q) (N1 : 1 ≤ N) (s0 : 0 ≤ S)
    (cube : S ≤ 2.8*Q^3) (logMoment : S ≤ 0.55+0.061*max 0 (log Q))
    (middle : 5/11 < Q → 1.58 ≤ min (log N) (log (1+5*Q)+0.4))
    (large : 1 ≤ Q → log Q+2 ≤ min (log N) (log (1+5*Q)+0.4)) :
    sqrt S / 2 ≤ 0.161*(6.27/(4*sqrt 2))*
      sqrt (3.8+0.481*min (log N) (log (1+5*Q)+0.4))*sqrt (min 1 ((2.2*Q)^3)) := by
  let ℓ := min (log N) (log (1+5*Q)+0.4)
  let A := 3.8+0.481*ℓ
  let clip := min 1 ((2.2*Q)^3)
  have ℓ0 : 0 ≤ ℓ := le_min (log_nonneg N1)
    (add_nonneg (log_nonneg (by linarith only [q0])) (by norm_num))
  have A0 : 0 ≤ A := by unfold A; positivity
  have clip0 : 0 ≤ clip := le_min zero_le_one (by positivity)
  have sqBound : 8/6.27^2*S ≤ 0.161^2*A*clip := by
    by_cases small : Q ≤ 5/11
    · have clipEq : clip = (2.2*Q)^3 := by
        have cap : (2.2:ℝ)*Q ≤ 1 := by linarith only [small]
        have power := pow_le_pow_left₀ (by positivity : 0 ≤ 2.2*Q) cap 3
        exact min_eq_right (by simpa only [one_pow] using power)
      have lower : (3.8:ℝ) ≤ A := by unfold A; linarith only [ℓ0]
      calc
        _ ≤ (8/6.27^2)*(2.8*Q^3) := mul_le_mul_of_nonneg_left cube (by norm_num)
        _ ≤ 0.161^2*3.8*((2.2*Q)^3) := by
          nlinarith only [pow_nonneg q0.le 3]
        _ ≤ _ := by
          rw [clipEq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower (by norm_num)) (by positivity)
    · have clipEq : clip = 1 := min_eq_left (by
        simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
          (show (1:ℝ) ≤ 2.2*Q by linarith only [lt_of_not_ge small]) 3)
      rw [clipEq,mul_one]
      by_cases top : 1 ≤ Q
      · have logQ := log_nonneg top
        have depth : log Q+2 ≤ ℓ := large top
        rw [max_eq_right logQ] at logMoment
        unfold A
        nlinarith only [logQ,depth,logMoment]
      · have logQ := log_nonpos q0.le (le_of_not_ge top)
        have depth : 1.58 ≤ ℓ := middle (lt_of_not_ge small)
        rw [max_eq_left logQ] at logMoment
        unfold A
        nlinarith only [depth,logMoment]
  let old := 0.161*(6.27/(4*sqrt 2))*sqrt A*sqrt clip
  have old0 : 0 ≤ old := by unfold old; positivity
  have rightSquare : old^2 = 0.161^2*6.27^2*A*clip/32 := by
    unfold old
    rw [mul_pow,mul_pow,mul_pow,div_pow,mul_pow, sq_sqrt A0,sq_sqrt clip0,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have compare : (sqrt S/2)^2 ≤ old^2 := by
    rw [rightSquare,div_pow,sq_sqrt s0]
    nlinarith only [sqBound]
  exact le_of_sq_le_sq compare old0

#print axioms ratio

end OppermannP2.SincDiagonalComparison
