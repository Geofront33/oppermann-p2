module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LegendreP2.Tail

/-- Rational Taylor lower certificate for the exponential at the first
    height of the manuscript's unbounded tail. -/
private theorem endpoint :
    (0.688 : ℝ) * 8901 ^ 9 * Real.exp (65.2 - 8900 / 58) < 0.00115 := by
  let r : ℝ := (8900 / 58 - 65.2) / 256
  have hr : (1.41159 : ℝ) ≤ Real.exp r := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := r) (by norm_num [r]) 6)
    norm_num [r, Finset.sum_range_succ, Nat.factorial_succ]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.41159) hr 256
  rw [← Real.exp_nat_mul] at hp
  have hid : 65.2 - 8900 / 58 = -((256 : ℕ) * r) := by norm_num [r]
  rw [hid, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  calc
    _ < (0.00115 : ℝ) * 1.41159 ^ 256 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

/-- The manuscript's numerical remainder envelope is uniformly small for
    every real L ≥ 8900. -/
theorem error_envelope (L : ℝ) (hL : 8900 ≤ L) :
    0.688 * (1 + L) ^ 9 * Real.exp (65.2 - L / 58) < 0.00115 := by
  let t := L - 8900
  have ht : 0 ≤ t := sub_nonneg.mpr hL
  have hg : 1 + L ≤ 8901 * Real.exp (t / 8901) := by
    have h := Real.add_one_le_exp (t / 8901)
    dsimp [t] at *
    linarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L) hg 9
  rw [mul_pow, ← Real.exp_nat_mul] at hp
  have he : 9 * (t / 8901) + (65.2 - L / 58) ≤ 65.2 - 8900 / 58 := by
    dsimp [t]; linarith
  calc
    _ ≤ 0.688 * (8901 ^ 9 * Real.exp (9 * (t / 8901))) * Real.exp (65.2 - L / 58) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (Real.exp_pos _).le
    _ = 0.688 * 8901 ^ 9 * Real.exp (9 * (t / 8901) + (65.2 - L / 58)) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ < _ := endpoint

/-- Absorb the polynomial factor from the rectangular block count into
    the uniform envelope. -/
theorem rectangle_error (L : ℝ) (hL : 8900 ≤ L) :
    L / 4 * Real.exp (65.2 - L / 58) *
      (12 + 72 * 100 * (1+L) * (0.38*L) * (0.70*L) * (0.27*L)^5) < 0.00115 := by
  have h0 : 0 ≤ L := by linarith
  have h1 : L ≤ 1 + L := by linarith
  have p1 : 3*L ≤ 0.00097 * (1+L)^9 := by
    have hh : 8901 ≤ 1+L := by linarith
    have hbig : 8901 ≤ (1+L)^8 :=
      hh.trans (le_self_pow₀ (by linarith : 1 ≤ 1+L) (by decide : 8 ≠ 0))
    calc
      _ ≤ (0.00097*8901) * (1+L) := by linarith
      _ ≤ (0.00097*(1+L)^8) * (1+L) := by gcongr
      _ = _ := by ring
  have p8 : L^8 ≤ (1+L)^8 := pow_le_pow_left₀ h0 h1 8
  have p2 : 0.68702566716 * (1+L) * L^8 ≤ 0.68702566716 * (1+L)^9 := by
    calc
      _ ≤ 0.68702566716 * (1+L) * (1+L)^8 := by gcongr
      _ = _ := by ring
  have hp : L/4 * (12 + 72 * 100 * (1+L) * (0.38*L) * (0.70*L) * (0.27*L)^5)
      ≤ 0.688 * (1+L)^9 := by
    linarith only [p1, p2, pow_nonneg (show 0 ≤ 1+L by linarith) 9]
  calc
    _ = (L/4 * (12 + 72 * 100 * (1+L) * (0.38*L) * (0.70*L) * (0.27*L)^5)) *
        Real.exp (65.2-L/58) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ < _ := error_envelope L hL

end LegendreP2.Tail
