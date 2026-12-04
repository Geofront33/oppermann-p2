module

public import LegendreP2.Cutpoints

@[expose] public section

namespace LegendreP2.PrimeMass
open Cutpoints
noncomputable section

/-- Discrete summation by parts with a one-sided bound on the running error.
    The final term covers a nonzero last weight, including a single bin. -/
theorem abel_upper (K : ℕ) (w E : ℕ → ℝ) (D : ℝ)
    (hw : ∀ k < K, w (k+1) ≤ w k) (hb : ∀ k ≤ K, E k ≤ D) :
    (∑ k ∈ Finset.range K, w k*(E (k+1)-E k)) + w K*(D-E K) ≤ w 0*(D-E 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := ih (fun k hk => hw k (by omega)) (fun k hk => hb k (by omega))
    have last := mul_le_mul_of_nonneg_right (hw K (by omega)) (sub_nonneg.mpr (hb (K+1) le_rfl))
    rw [Finset.sum_range_succ]
    linear_combination h + last

/-- Increments of the integer cumulative function are exactly prime-mass bins. -/
theorem bin_eq {l r : ℕ} (h : l ≤ r) :
    (∑ p ∈ (Finset.Ioc l r).filter Nat.Prime, (1:ℝ)/p) = cumulative r-cumulative l := by
  have hi : Finset.Ioc l r = Finset.Ico (l+1) (r+1) := by ext i; simp
  rw [Finset.sum_filter, hi]
  change ∑ p ∈ Finset.Ico (l+1) (r+1), term p = _
  exact Finset.sum_Ico_eq_sub _ (by omega)

/-- The log error at the origin and the current endpoint. -/
theorem uniform_error {C a v : ℝ} (hd : Dusart56 C) (ha : 0 < a) (hv : a ≤ v)
    (hbase : 2278383 ≤ edge a) :
    |cumulative ⌊edge v⌋₊ - cumulative ⌊edge a⌋₊ - (Real.log v-Real.log a)| ≤
      (2/5:ℝ)/(Real.log (edge a))^3 := by
  have he : edge a ≤ edge v := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right hv (by norm_num))
  have hx : 0 < Real.log (edge a) := Real.log_pos (by linarith)
  have hy : 0 < v := ha.trans_le hv
  have hle := Real.log_le_log (by linarith : 0 < edge a) he
  have bd := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1/5:ℝ)) (pow_pos hx 3)
    (pow_le_pow_left₀ hx.le hle 3)
  have h1 := abs_le.mp ((hd (edge v) (hbase.trans he)).trans bd)
  have h2 := abs_le.mp (hd (edge a) hbase)
  have rewriteLog (y : ℝ) (hp : 0 < y) :
      Real.log (Real.log (edge y)) = Real.log y - Real.log 128 + Real.log (Real.log 2) := by
    rw [edge, Real.log_rpow (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_div hp.ne' (by norm_num)]
  rw [rewriteLog v hy] at h1
  rw [rewriteLog a ha] at h2
  apply abs_le.mpr
  constructor
  · linear_combination h1.1 + h2.2
  · linear_combination h1.2 + h2.1

/-- The prime buckets in the paper use half-open intervals. No dyadic score
    endpoint in this range is itself a prime, including integral powers of two. -/
theorem no_endpoint_prime {p k : ℕ} (hp : p.Prime) (hk : 128 < k) : (p:ℝ) ≠ edge k := by
  intro eqn
  have he : (p:ℝ)^128 = (2:ℝ)^k := by
    rw [eqn, edge, ←Real.rpow_mul_natCast (by norm_num)]
    have e : ((k:ℝ)/128)*((128:ℕ):ℝ) = k := by norm_num
    rw [e, Real.rpow_natCast]
  have hnat : p^128 = 2^k := by exact_mod_cast he
  have hpd : p ∣ 2^k := hnat ▸ dvd_pow_self p (by decide)
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd) |>.resolve_left hp.ne_one
  rw [hp2] at hnat
  have : (2:ℕ)^128 < 2^k := Nat.pow_lt_pow_right (by decide) hk
  omega

/-- Weighted reciprocal-prime sums in all the first-volume mark bins. Only
    the stated Dusart estimate is external. The partial summation, endpoints,
    logarithmic comparison and error coefficient are proved here. -/
theorem mark_upper {C : ℝ} (hd : Dusart56 C) (a K : ℕ) (w : ℕ → ℝ)
    (ha : 128 < a) (hbase : 2278383 ≤ edge a)
    (hpos : ∀ k ≤ K, 0 ≤ w k) (hmono : ∀ k < K, w (k+1) ≤ w k) :
    (∑ k ∈ Finset.range K, w k *
      (∑ p ∈ (Finset.Ioc ⌊edge (a+k : ℕ)⌋₊ ⌊edge (a+(k+1) : ℕ)⌋₊).filter Nat.Prime,
        (1:ℝ)/p)) ≤
      (∑ k ∈ Finset.range K, w k/(a+k : ℕ)) + w 0*((2/5:ℝ)/(Real.log (edge a))^3) := by
  let A (k : ℕ) := cumulative ⌊edge (a+k : ℕ)⌋₊
  let L (k : ℕ) := Real.log (a+k : ℕ)
  let E (k : ℕ) := A k-A 0-(L k-L 0)
  let D := (2/5:ℝ)/(Real.log (edge a))^3
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have err (k : ℕ) : E k ≤ D := by
    have h := uniform_error (v := ((a+k:ℕ):ℝ)) hd ha' (by exact_mod_cast Nat.le_add_right a k) hbase
    simpa [A,L,E,D] using (abs_le.mp h).2
  have hab := abel_upper K w E D hmono (fun k _ => err k)
  have e0 : E 0 = 0 := by simp [E]
  rw [e0, sub_zero] at hab
  have tail := mul_nonneg (hpos K le_rfl) (sub_nonneg.mpr (err K))
  have each (k : ℕ) (hk : k < K) : w k*(L (k+1)-L k) ≤ w k/(a+k : ℕ) := by
    have pos : 0 < ((a+k:ℕ):ℝ) := by positivity
    have ps : 0 < ((a+(k+1):ℕ):ℝ) := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos ps pos)
    rw [Real.log_div ps.ne' pos.ne'] at hl
    have hdiff : ((a+(k+1):ℕ):ℝ)/(a+k : ℕ) - 1 = 1/(a+k : ℕ) := by
      field_simp; push_cast; ring
    rw [hdiff] at hl
    simpa [L,div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl (hpos k hk.le)
  have hs := Finset.sum_le_sum (s := Finset.range K) (fun k h => each k (Finset.mem_range.mp h))
  have unfoldBin (k : ℕ) :
      (∑ p ∈ (Finset.Ioc ⌊edge (a+k : ℕ)⌋₊ ⌊edge (a+(k+1) : ℕ)⌋₊).filter Nat.Prime,
        (1:ℝ)/p) = A (k+1)-A k := by
    apply bin_eq
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (by omega : a+k ≤ a+(k+1))
  simp_rw [unfoldBin]
  have splitSum : (∑ k ∈ Finset.range K, w k*(A (k+1)-A k)) =
      (∑ k ∈ Finset.range K, w k*(E (k+1)-E k))+(∑ k ∈ Finset.range K, w k*(L (k+1)-L k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; dsimp [E]; ring
  rw [splitSum]
  linear_combination hab + hs + tail

end
end LegendreP2.PrimeMass
