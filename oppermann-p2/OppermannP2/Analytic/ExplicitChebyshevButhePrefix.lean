import OppermannP2.Analytic.ExplicitChebyshevButhe
import LegendreP2.CompletePrimes

namespace OppermannP2.ExplicitChebyshevButhe

open Real Chebyshev LegendreP2.CompletePrimes
open private q lnLo lnHi lo_ln hi_ln log_dyadic_lower log_dyadic_upper
  difference_le_nat_sub bump primorial_step from OppermannP2.Analytic.ExplicitChebyshevSmall

private abbrev scale : ℕ := 512 * q
private abbrev cutoff : ℕ := 65537

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Lean Elab Term in
elab "buthePrefixBits%" : term =>
  pure (LegendreP2.ProofNumeral.encode (bits % 2 ^ (cutoff + 1)) 4096)

private def flags : ℕ := buthePrefixBits%

private theorem flags_checked : bits % 2 ^ (cutoff + 1) = flags := by decide +kernel

private theorem flag_prime {p : ℕ} (bound : p ≤ cutoff) : flags.testBit p = true ↔ p.Prime := by
  have hi : p < cutoff + 1 := Nat.lt_succ_of_le bound
  have tp : p < limit := bound.trans_lt (by decide)
  rw [← flags_checked]
  simpa only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] using bits_spec tp

private theorem no_prime {m p t : ℕ} (bound : p ≤ cutoff)
    (gap : (flags >>> (m + 1)) % 2 ^ (p - (m + 1)) = 0)
    (lo : m < t) (hi : t < p) : ¬ t.Prime := by
  intro pr
  have hit := (flag_prime (hi.le.trans bound)).mpr pr
  have ht := congrArg (fun z : ℕ => z.testBit (t - (m + 1))) gap
  have index : t - (m + 1) < p - (m + 1) := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show m + 1 + (t - (m + 1)) = t by omega, hit] at ht
  simp [index] at ht

private theorem flat_primorial {m n p : ℕ} (lo : m ≤ n) (hi : n < p)
    (gap : ∀ t, m < t → t < p → ¬ t.Prime) : primorial n = primorial m := by
  have eq := primorial_add m (n - m)
  rw [Nat.add_sub_of_le lo] at eq
  have none : (Finset.Ico (m + 1) (n + 1)).filter Nat.Prime = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨htI, prime⟩ := Finset.mem_filter.mp ht
    have bounds := Finset.mem_Ico.mp htI
    exact gap t (by omega) (by omega) prime
  rw [eq, none, Finset.prod_empty, mul_one]

private theorem flat_theta {m p : ℕ} {x : ℝ} (hx : 0 ≤ x) (lo : (m : ℝ) ≤ x) (hi : x < p)
    (gap : ∀ t, m < t → t < p → ¬ t.Prime) : theta x = log (primorial m) := by
  rw [theta_eq_log_primorial, flat_primorial ((Nat.le_floor_iff hx).mpr lo) ((Nat.floor_lt hx).mpr hi) gap]

/-- At coefficients at most two, subtracting a square-root term preserves monotonicity above one. -/
theorem sub_sqrt_mono {C x y : ℝ} (c2 : C ≤ 2) (hx : 1 ≤ x) (hxy : x ≤ y) :
    x - C * sqrt x ≤ y - C * sqrt y := by
  have rx : 1 ≤ sqrt x := by simpa only [sqrt_one] using sqrt_le_sqrt hx
  have rxy := sqrt_le_sqrt hxy
  have r0 := sub_nonneg.mpr rxy
  have product := mul_le_mul_of_nonneg_right (show C ≤ sqrt x + sqrt y by linarith) r0
  have difference : (sqrt x + sqrt y) * (sqrt y - sqrt x) = y - x := by
    calc
      _ = (sqrt y) ^ 2 - (sqrt x) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]
  rw [difference] at product
  linarith only [product]

private abbrev Bounds (p lo hi : ℕ) : Prop :=
  (lo : ℝ) / scale ≤ log (primorial p) ∧ log (primorial p) ≤ (hi : ℝ) / scale

private theorem step_log {p k m lo hi : ℕ} (prime : p.Prime) (before : m < p)
    (gap : ∀ t, m < t → t < p → ¬ t.Prime) (old : Bounds m lo hi)
    (powers : 2 ^ k ≤ p ^ 512 ∧ p ^ 512 < 2 ^ (k + 1)) :
    Bounds p (lo + lnLo * k) (hi + lnHi * (k + 1)) := by
  have eq : primorial p = primorial m * p := by
    have same : primorial (p - 1) = primorial m :=
      flat_primorial (by omega) (Nat.sub_lt prime.pos (by decide)) gap
    have step := (primorial_step (p - 1)).symm
    rw [Nat.sub_add_cancel prime.one_lt.le, same] at step
    simpa only [bump, (smallPrime_spec p).mpr prime, ite_true] using step
  have add : log (primorial p : ℝ) = log (primorial m : ℝ) + log (p : ℝ) := by
    rw [eq, Nat.cast_mul, log_mul (by exact_mod_cast primorial_ne_zero m) (by exact_mod_cast prime.ne_zero)]
  have low := log_dyadic_lower prime.pos powers.1
  have high := log_dyadic_upper prime.pos powers.2.le
  have dl := mul_le_mul_of_nonneg_left lo_ln (Nat.cast_nonneg (α := ℝ) k)
  have dh := mul_le_mul_of_nonneg_left hi_ln (Nat.cast_nonneg (α := ℝ) (k + 1))
  have stepLo : ((lnLo * k : ℕ) : ℝ) / scale ≤ log p := by
    norm_num [scale, lnLo, q] at low dl ⊢
    linarith only [low, dl]
  have stepHi : log p ≤ ((lnHi * (k + 1) : ℕ) : ℝ) / scale := by
    norm_num [scale, lnHi, q] at high dh ⊢
    linarith only [high, dh]
  change ((↑(lo + lnLo * k) : ℝ) / scale ≤ _ ∧ _ ≤ (↑(hi + lnHi * (k + 1)) : ℝ) / scale)
  rw [add, Nat.cast_add, Nat.cast_add, add_div, add_div]
  exact ⟨add_le_add old.1 stepLo, add_le_add old.2 stepHi⟩

abbrev UpperBudget (den p lo : ℕ) : Prop :=
  400 * (den * p - lo) ^ 2 ≤ 1521 * p * den ^ 2

theorem upper_at_endpoint {den p lo : ℕ} {T : ℝ}
    (den_pos : 0 < den) (thetaLo : (lo : ℝ) / den ≤ T) (h : UpperBudget den p lo) :
    (p : ℝ) - T ≤ 1.95 * sqrt p := by
  let w := den * p - lo
  have A : (0 : ℝ) < den := by exact_mod_cast den_pos
  have scaled : 400 * (w : ℝ) ^ 2 ≤ 1521 * (p : ℝ) * (den : ℝ) ^ 2 := by exact_mod_cast h
  have root : (20 : ℝ) * w ≤ 39 * (sqrt p * den) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    calc
      _ = 400 * (w : ℝ) ^ 2 := by ring
      _ ≤ 1521 * (p : ℝ) * (den : ℝ) ^ 2 := scaled
      _ = _ := by rw [mul_pow (39 : ℝ), mul_pow (sqrt p), sq_sqrt (by positivity)]; ring
  calc
    _ ≤ (p : ℝ) - (lo : ℝ) / den := sub_le_sub_left thetaLo _
    _ = ((↑(den * p : ℕ) : ℝ) - (lo : ℝ)) / den := by push_cast; field_simp
    _ ≤ (w : ℝ) / den := div_le_div_of_nonneg_right (difference_le_nat_sub _ _) A.le
    _ ≤ _ := by
      apply (div_le_iff₀ A).mpr
      apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 20)).mp
      calc
        _ ≤ _ := root
        _ = _ := by ring

/-- A prime step verifies the full open-ended real interval before the next prime. -/
private abbrev Step (m lo hi p k : ℕ) : Prop :=
  m < p ∧ p ≤ cutoff ∧ flags.testBit p = true ∧
  (flags >>> (m + 1)) % 2 ^ (p - (m + 1)) = 0 ∧
  (2 ^ k ≤ p ^ 512 ∧ p ^ 512 < 2 ^ (k + 1)) ∧
  LowerBudget scale m hi ∧ (1427 ≤ m → UpperBudget scale p lo)

private def Verified (x : ℝ) : Prop :=
  0.05 * sqrt x < x - theta x ∧ (1427 ≤ x → x - theta x ≤ 1.95 * sqrt x)

private theorem interval_sound {m lo hi p k : ℕ} {x : ℝ} (m0 : 1 ≤ m)
    (state : Bounds m lo hi) (good : Step m lo hi p k) (xl : (m : ℝ) ≤ x) (xu : x < p) : Verified x := by
  rcases good with ⟨_, bound, _, hgap, _, low, high⟩
  have hx : (1 : ℝ) ≤ x := (by exact_mod_cast m0 : (1 : ℝ) ≤ m).trans xl
  have gap (t : ℕ) (ht : m < t) (hu : t < p) := no_prime bound hgap ht hu
  have atX := flat_theta (by linarith only [hx]) xl xu gap
  have atM : theta (m : ℝ) = log (primorial m) := by rw [theta_eq_log_primorial, Nat.floor_natCast]
  have start := lower_sign_of_budget (by decide : 0 < scale) (x := (m : ℝ)) le_rfl
    (by exact_mod_cast Nat.le_succ m) (by simpa only [atM] using state.2) low
  rw [atM] at start
  refine ⟨?_, ?_⟩
  · have mono := sub_sqrt_mono (by norm_num : (0.05 : ℝ) ≤ 2)
      (by exact_mod_cast m0 : (1 : ℝ) ≤ m) xl
    rw [atX]
    linarith only [start, mono]
  · intro xBig
    have mBig : 1427 ≤ m := by
      by_contra! mSmall
      have pBig : 1427 < p := by exact_mod_cast xBig.trans_lt xu
      exact gap 1427 mSmall pBig (by decide +kernel)
    have stop := upper_at_endpoint (by decide : 0 < scale)
      (by simpa only [atX] using state.1 : (lo : ℝ) / scale ≤ theta x) (high mBig)
    have mono := sub_sqrt_mono (by norm_num : (1.95 : ℝ) ≤ 2) hx xu.le
    linarith only [stop, mono]

private def check (m lo hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, k) :: rest => decide (Step m lo hi p k) &&
      check p (lo + lnLo * k) (hi + lnHi * (k + 1)) rest

private def endpoint (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => m
  | (p, _) :: rest => endpoint p rest

private def carried (lo hi : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (lo, hi)
  | (_, k) :: rest => carried (lo + lnLo * k) (hi + lnHi * (k + 1)) rest

private theorem check_sound {data : List (ℕ × ℕ)} {m lo hi : ℕ} {x : ℝ}
    (m0 : 1 ≤ m) (state : Bounds m lo hi) (ok : check m lo hi data = true)
    (xl : (m : ℝ) ≤ x) (xu : x < (endpoint m data : ℝ)) : Verified x := by
  induction data generalizing m lo hi with
  | nil => exact False.elim (not_lt_of_ge xl xu)
  | cons row rest ih =>
    obtain ⟨p, k⟩ := row
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    have good := of_decide_eq_true head
    by_cases inside : x < (p : ℝ)
    · exact interval_sound m0 state good xl inside
    have hp := (flag_prime good.2.1).mp good.2.2.1
    have gap (t : ℕ) (ht : m < t) (hu : t < p) := no_prime good.2.1 good.2.2.2.1 ht hu
    exact ih hp.one_lt.le (step_log hp good.1 gap state good.2.2.2.2.1) tail
      (le_of_not_gt inside) xu

private theorem carried_sound {data : List (ℕ × ℕ)} {m lo hi : ℕ}
    (state : Bounds m lo hi) (ok : check m lo hi data = true) :
    Bounds (endpoint m data) (carried lo hi data).1 (carried lo hi data).2 := by
  induction data generalizing m lo hi with
  | nil => exact state
  | cons row rest ih =>
    obtain ⟨p, k⟩ := row
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    have good := of_decide_eq_true head
    have hp := (flag_prime good.2.1).mp good.2.2.1
    have gap (t : ℕ) (ht : m < t) (hu : t < p) := no_prime good.2.1 good.2.2.2.1 ht hu
    exact ih (step_log hp good.1 gap state good.2.2.2.2.1) tail

open Lean Elab Term in
elab "buthePrefixRows%" : term => do
  let mut entries : Array (ℕ × ℕ) := #[]
  for p in [2:cutoff + 1] do
    if flags.testBit p then
      entries := entries.push (p, (p ^ 512).log2)
  return toExpr entries.toList

private noncomputable def entries : List (ℕ × ℕ) := buthePrefixRows%

private theorem all_checked : check 1 0 0 entries = true := by decide +kernel

private theorem limit_checked : endpoint 1 entries = cutoff := by decide +kernel

private theorem carry_checked :
    carried 0 0 entries = (333726273518462772, 333771626379235136) := by decide +kernel

theorem prefix_seed_bounds :
    (333726273518462772 : ℝ) / 5120000000000 ≤ log (primorial 65537) ∧
    log (primorial 65537) ≤ (333771626379235136 : ℝ) / 5120000000000 := by
  have state := carried_sound (by norm_num [Bounds] : Bounds 1 0 0) all_checked
  rw [limit_checked, carry_checked] at state
  change ((333726273518462772 : ℕ) : ℝ) / (↑(5120000000000 : ℕ) : ℝ) ≤ log (primorial 65537) ∧
    log (primorial 65537) ≤ ((333771626379235136 : ℕ) : ℝ) / (↑(5120000000000 : ℕ) : ℝ) at state
  simpa only [Nat.cast_ofNat] using state

private theorem verified_prefix {x : ℝ} (hx : 1 ≤ x) (hu : x < 65537) : Verified x := by
  have init : Bounds 1 0 0 := by norm_num [Bounds]
  apply check_sound (data := entries) (by decide) init all_checked (by simpa using hx)
  rw [limit_checked]
  norm_num [cutoff]
  exact hu

/-- The strict lower sign through the verified prime prefix. -/
theorem lower_sign_prefix {x : ℝ} (hx : 1 ≤ x) (hu : x < 65537) :
    0.05 * sqrt x < x - theta x := (verified_prefix hx hu).1

/-- The upper Büthe constant on the real interval starting at 1427. -/
theorem upper_sqrt_prefix {x : ℝ} (hx : 1427 ≤ x) (hu : x < 65537) :
    x - theta x ≤ 1.95 * sqrt x := (verified_prefix (by linarith only [hx]) hu).2 hx

/-- The root-error bound needed in the quartic bridge, including the short endpoint. -/
theorem sqrt_error_prefix {x : ℝ} (hx : 1423 ≤ x) (hu : x < 65537) :
    |theta x - x| ≤ 2 * sqrt x := by
  have below := lower_sign_prefix (by linarith only [hx]) hu
  have sign : theta x - x ≤ 0 := by linarith only [below, sqrt_nonneg x]
  rw [abs_of_nonpos sign, neg_sub]
  rcases lt_or_ge x 1427 with short | large
  · exact short_sqrt_upper hx short
  · exact (upper_sqrt_prefix large hu).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg x))

#print axioms lower_sign_prefix
#print axioms upper_sqrt_prefix
#print axioms sqrt_error_prefix

end OppermannP2.ExplicitChebyshevButhe
