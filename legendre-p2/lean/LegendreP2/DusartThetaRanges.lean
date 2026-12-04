module

public import LegendreP2.DusartReduction
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LegendreP2.DusartReduction
open Real Finset
noncomputable section

/-- The two unconditional θ estimates in Büthe (2016), Theorem 2. -/
def ButheTheta2 : Prop :=
  (∀ x : ℝ, 1423 ≤ x → x ≤ 10^19 → x - Chebyshev.theta x ≤ 1.95 * √x) ∧
  (∀ x : ℝ, 1 ≤ x → x ≤ 10^19 → 0.05 * √x < x - Chebyshev.theta x)

/-- The θ estimate in Johnston (2022), Corollary 3.3. -/
def JohnstonTheta33 : Prop := ∀ x : ℝ, 599 ≤ x → x ≤ 1.101 * 10^26 →
  |E x| < √x * log x ^ 2 / (8 * π)

/-- Propagation of a power-of-log bound once the base point exceeds exp(2k). -/
private theorem propagate {a x A : ℝ} (k : ℕ) (hk : 0 < k) (ha : 1 < a)
    (hl : 2*(k:ℝ) ≤ log a) (hA : 0 ≤ A)
    (hf : A * log a ^ k ≤ √a) (hx : a ≤ x) : A * log x ^ k ≤ √x := by
  have ak := log_pos ha
  have ax := log_le_log (by linarith : 0 < a) hx
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let t := (log x-log a)/(2*(k:ℝ))
  have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr ax) (by positivity)
  have tid : log x-log a = (2*(k:ℝ))*t := by dsimp [t]; field_simp
  have gain := mul_le_mul_of_nonneg_right hl tp
  have eg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) ak.le
  have stretch : log x ≤ log a*exp t := by linarith only [tid, gain, eg]
  have pw := pow_le_pow_left₀ (ak.le.trans ax) stretch k
  rw [mul_pow] at pw
  have sqrt_exp (z : ℝ) (hz : 0 < z) : √z = exp (log z / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hz]
    congr 1
    ring
  calc
    A * log x ^ k ≤ A*(log a ^ k * exp t ^ k) := mul_le_mul_of_nonneg_left pw hA
    _ = (A * log a ^ k)*exp ((k:ℝ)*t) := by rw [Real.exp_nat_mul]; ring
    _ ≤ √a * exp ((k:ℝ)*t) := mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = √x := by
      rw [sqrt_exp a (by linarith), sqrt_exp x (by linarith), ← Real.exp_add]
      congr 1
      linarith only [tid]

private theorem base_log : log (1300000000:ℝ) ≤ 20.986 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  rw [show (20.986:ℝ) = 20*1+0.986 by norm_num, exp_add,
    show exp (20*1:ℝ) = exp 1 ^ (20:ℕ) by simp]
  calc
    (1300000000 : ℝ) ≤ (2.7182818283:ℝ)^20 *
        (∑ i ∈ range 10, (0.986:ℝ)^i / (Nat.factorial i:ℝ)) := by
      norm_num [sum_range_succ, Nat.factorial_succ]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 20)
      (Real.sum_le_exp_of_nonneg (by norm_num) 10)
      (sum_nonneg fun _ _ => by positivity) (by positivity)

theorem buthe_envelope {x : ℝ} (hx : 1300000000 ≤ x) :
    1.95 * √x ≤ x / (2*log x^3) := by
  have ha : 6 ≤ log (1300000000:ℝ) := by
    have g := log_le_log (show 0 < (2:ℝ)^10 by positivity)
      (show (2:ℝ)^10 ≤ 1300000000 by norm_num)
    rw [log_pow] at g
    norm_num at g
    linarith [log_two_gt_d9]
  have hb : 3.9 * log (1300000000:ℝ)^3 ≤ √(1300000000:ℝ) := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ log (1300000000:ℝ)) base_log 3
    have hs : (36055:ℝ) ≤ √(1300000000:ℝ) := le_sqrt_of_sq_le (by norm_num)
    linarith only [h, hs]
  have hh := propagate (x:=x) 3 (by decide) (by norm_num) (by norm_num; exact ha)
    (by norm_num : 0 ≤ (3.9:ℝ)) hb hx
  have hx' : 0 ≤ x := by linarith
  have lx : 0 < log x := Real.log_pos (by linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  have hh' := mul_le_mul_of_nonneg_right hh (sqrt_nonneg x)
  rw [← sq, sq_sqrt hx'] at hh'
  linarith only [hh']

theorem johnston_envelope {x : ℝ} (hx : (2:ℝ)^41 ≤ x) :
    √x * log x ^ 2 / (8*π) ≤ x / (2*log x^3) := by
  have hab : log ((2:ℝ)^41) = 41*log 2 := by rw [log_pow]; norm_num
  have hl : log ((2:ℝ)^41) ≤ 28.42 := by rw [hab]; linarith [log_two_lt_d9]
  have hi : 10 ≤ log ((2:ℝ)^41) := by rw [hab]; linarith [log_two_gt_d9]
  have hs : (1482900:ℝ) ≤ √((2:ℝ)^41) := le_sqrt_of_sq_le (by norm_num)
  have hh : (4*π)⁻¹ * log ((2:ℝ)^41)^5 ≤ √((2:ℝ)^41) := by
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have pw := pow_le_pow_left₀ (by linarith : 0 ≤ log ((2:ℝ)^41)) hl 5
    have mul := mul_le_mul hs (show 4*(3.14:ℝ) ≤ 4*π by linarith [Real.pi_gt_d2])
      (by norm_num) (sqrt_nonneg _)
    exact pw.trans ((by norm_num : (28.42:ℝ)^5 ≤ 1482900*(4*3.14)).trans mul)
  have bound := propagate (x:=x) 5 (by decide) (by norm_num) (by convert hi using 1; norm_num)
    (by positivity : 0 ≤ (4*π)⁻¹) hh hx
  rw [inv_mul_eq_div] at bound
  have he := (div_le_iff₀ (by positivity)).mp bound
  have he' := mul_le_mul_of_nonneg_left he (sqrt_nonneg x)
  rw [← mul_assoc, ← sq, sq_sqrt (by linarith : 0 ≤ x)] at he'
  have lx := Real.log_pos (by linarith : 1 < x)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [he']

/-- At Dusart's original lower endpoint both comparison envelopes exceed its target. -/
theorem lower_endpoint_envelopes :
    let x : ℝ := 767135587
    x / (2*log x^3) < 1.95*√x ∧ 1.95*√x < √x*log x^2/(8*π) := by
  dsimp only
  let x : ℝ := 767135587
  change x / (2*log x^3) < 1.95*√x ∧ 1.95*√x < √x*log x^2/(8*π)
  have xp : 0 < x := by norm_num [x]
  have lx : 20 < log x := by
    have h := log_le_log (show 0 < (2:ℝ)^29 by positivity) (show (2:ℝ)^29 ≤ x by norm_num [x])
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have sx : √x < 27700 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [x])
  have sp := Real.sqrt_pos.mpr xp
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    have hc := pow_le_pow_left₀ (by norm_num : 0 ≤ (20:ℝ)) lx.le 3
    have hh : √x < 3.9*log x^3 := by linarith only [sx, hc]
    have ap := mul_lt_mul_of_pos_left hh sp
    rw [←sq, sq_sqrt xp.le] at ap
    linarith only [ap]
  · apply (lt_div_iff₀ (by positivity)).mpr
    have hc := pow_le_pow_left₀ (by norm_num : 0 ≤ (20:ℝ)) lx.le 2
    have gh : 1.95*(8*π) < log x^2 := by linarith [pi_lt_four]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_lt_mul_of_pos_left gh sp

/-- The two finite literature estimates cover this subinterval of Dusart's range. -/
theorem from_buthe_and_johnston (b : ButheTheta2) (j : JohnstonTheta33)
    {x : ℝ} (hx : 1300000000 ≤ x) (hu : x ≤ 1.101 * 10^26) :
    |E x| ≤ x/(2*log x^3) := by
  by_cases ht : x ≤ (2:ℝ)^41
  · have hu' : x ≤ (10:ℝ)^19 := ht.trans (by norm_num)
    have bu := b.1 x (by linarith) hu'
    have bl := b.2 x (by linarith) hu'
    have nn := sqrt_nonneg x
    rw [E, abs_of_nonpos (by linarith), neg_sub]
    exact bu.trans (buthe_envelope hx)
  · exact (j x (by linarith) hu).le.trans (johnston_envelope (le_of_not_ge ht))

/-- The remaining two ends are explicit; neither literature input asserts either end. -/
theorem thetaBound_of_split (b : ButheTheta2) (j : JohnstonTheta33)
    (early : ∀ x : ℝ, 767135587 ≤ x → x < 1300000000 → |E x| ≤ x/(2*log x^3))
    (tail : ∀ x : ℝ, 1.101 * 10^26 < x → |E x| ≤ x/(2*log x^3)) : ThetaBound := by
  intro x hx
  by_cases h : x < 1300000000
  · exact early x hx h
  · by_cases h' : x ≤ 1.101 * 10^26
    · exact from_buthe_and_johnston b j (le_of_not_gt h) h'
    · exact tail x (lt_of_not_ge h')

end
end LegendreP2.DusartReduction
