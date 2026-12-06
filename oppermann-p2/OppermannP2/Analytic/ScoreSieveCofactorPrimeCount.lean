import OppermannP2.Analytic.CompactThetaCount
import LegendreP2.DyadicPrimeMass

/-! A cofactor shifts the prime interval away from the fixed dyadic
grid. The quartic Chebyshev bound gives the same density on every such
interval, including its left endpoint. -/

namespace OppermannP2.ScoreSieveCofactorPrimeCount

open Real Finset Chebyshev CompactThetaCount
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

theorem dyadic_prime_count (theta4 : Theta4) {x : ℝ} (xp : 0 < x) (height : 14 ≤ log x)
    (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime ∧ x ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*x) :
    (P.card:ℝ) ≤ 1.02*x/log x := by
  let B := blockPrimes ⌊x⌋₊ ⌊2*x⌋₊
  have logPos : 0 < log x := by linarith only [height]
  have xTwo : (2:ℝ) ≤ x := by
    apply (log_le_log_iff (by norm_num) xp).mp
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [height, h]
  have xDoubled : x ≤ 2*x := by linarith only [xp]
  have upper (t : ℝ) (ht : x ≤ t) : 151.3*t/log t^4 ≤ 0.004*t := by
    have ltLog := height.trans (log_le_log xp ht)
    have fourth := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14) ltLog 4
    have tp := xp.trans_le ht
    rw [mul_comm (151.3:ℝ), mul_div_assoc, mul_comm (0.004:ℝ)]
    apply mul_le_mul_of_nonneg_left _ tp.le
    have powPos : 0 < (log t)^4 := pow_pos (by linarith only [ltLog]) _
    apply (div_le_iff₀ powPos).mpr
    norm_num at fourth
    linarith only [fourth]
  have leftErr := abs_le.mp (theta4 x xTwo)
  have rightErr := abs_le.mp (theta4 (2*x) (xTwo.trans xDoubled))
  have thetaBound : theta (2*x)-theta x ≤ 1.012*x := by
    linarith only [leftErr.1, rightErr.2, upper x le_rfl, upper (2*x) xDoubled]
  have leftUnit : log x ≤ 0.005*x := by
    have series := pow_div_factorial_le_exp (log x) logPos.le 5
    rw [exp_log xp] at series
    have fourth := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14) height 4
    have mul := mul_le_mul_of_nonneg_left fourth logPos.le
    norm_num [Nat.factorial] at series mul
    nlinarith only [series, mul, logPos]
  have subset : P ⊆ insert ⌊x⌋₊ B := by
    intro p hp
    obtain ⟨prime, lo, hi⟩ := primes p hp
    rcases eq_or_lt_of_le lo with eq | lt
    · apply mem_insert.mpr
      exact Or.inl (by rw [eq, Nat.floor_natCast])
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt xp.le).mpr lt,
        Nat.le_floor hi⟩, prime⟩
  have density : (B.card:ℝ)*log x ≤ theta (2*x)-theta x := by
    have each (p : ℕ) (hp : p ∈ B) : log x ≤ log (p:ℝ) :=
      log_le_log xp ((Nat.floor_lt xp.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1).le
    have total := sum_le_sum (s:=B) each
    simp only [sum_const, nsmul_eq_mul] at total
    rw [theta_eq_theta_coe_floor (2*x), theta_eq_theta_coe_floor x, theta_increase (Nat.floor_mono xDoubled)]
    exact total
  have count : (P.card:ℝ) ≤ B.card+1 := by
    exact_mod_cast (card_le_card subset).trans (card_insert_le _ _)
  apply (le_div_iff₀ logPos).mpr
  have result := mul_le_mul_of_nonneg_right count logPos.le
  linarith only [result, density, thetaBound, leftUnit, xp]

#print axioms dyadic_prime_count

end
end OppermannP2.ScoreSieveCofactorPrimeCount
