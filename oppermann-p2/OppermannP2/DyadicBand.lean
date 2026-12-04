import OppermannP2.Basic

namespace OppermannP2

def halfRadius (n : ℕ) : ℕ := n / 2

noncomputable def halfTent (n a m : ℕ) : ℝ :=
  max 0 (1 - |(m : ℝ) - (a + halfRadius n : ℕ)| / (halfRadius n : ℝ))

theorem halfTent_pos_iff {n a m : ℕ} (hn : 2 ≤ n) :
    0 < halfTent n a m ↔ a < m ∧ m < a + 2 * halfRadius n := by
  have hr : 0 < halfRadius n := by unfold halfRadius; omega
  have hr' : 0 < (halfRadius n : ℝ) := by exact_mod_cast hr
  unfold halfTent
  rw [lt_max_iff, or_iff_right (lt_irrefl _), sub_pos,
    div_lt_iff₀ hr', one_mul, abs_lt]
  push_cast
  constructor
  · intro ⟨left, right⟩
    constructor
    · exact_mod_cast (show (a : ℝ) < m by linarith)
    · exact_mod_cast (show (m : ℝ) < (a : ℝ) + 2 * (halfRadius n : ℝ) by linarith)
  · intro ⟨left, right⟩
    have left' : (a : ℝ) < m := by exact_mod_cast left
    have right' : (m : ℝ) < (a : ℝ) + 2 * (halfRadius n : ℝ) := by exact_mod_cast right
    constructor <;> linarith

theorem lower_halfTent_support {n m : ℕ} (hn : 2 ≤ n)
    (positive : 0 < halfTent n (n ^ 2) m) : n ^ 2 < m ∧ m < n * (n + 1) := by
  obtain ⟨left, right⟩ := (halfTent_pos_iff hn).mp positive
  have width : 2 * halfRadius n ≤ n := by unfold halfRadius; omega
  exact ⟨left, right.trans_le (by rw [Nat.mul_add, Nat.mul_one, pow_two]; omega)⟩

theorem upper_halfTent_support {n m : ℕ} (hn : 2 ≤ n)
    (positive : 0 < halfTent n (n * (n + 1)) m) :
    n * (n + 1) < m ∧ m < (n + 1) ^ 2 := by
  obtain ⟨left, right⟩ := (halfTent_pos_iff hn).mp positive
  have width : 2 * halfRadius n ≤ n := by unfold halfRadius; omega
  exact ⟨left, right.trans_le (by nlinarith)⟩

theorem halfRadius_lower {n : ℕ} (hn : 1999 ≤ n) :
    2000 * halfRadius n ≥ 999 * (n + 1) := by
  unfold halfRadius
  omega

def dyadicStart : ℕ := Nat.sqrt (2 ^ 3591)

theorem binary_height_start_iff (n height : ℕ) :
    2 ^ height ≤ (n + 1) ^ 2 - 1 ↔ Nat.sqrt (2 ^ height) ≤ n := by
  have positive : 0 < (n + 1) ^ 2 := by positivity
  have lower : (2 : ℕ) ^ height ≤ (n + 1) ^ 2 - 1 ↔ 2 ^ height < (n + 1) ^ 2 := by omega
  rw [lower, ← Nat.sqrt_lt']
  omega

theorem binary_height_iff (n lowerHeight upperHeight : ℕ) :
    (2 ^ lowerHeight ≤ (n + 1) ^ 2 - 1 ∧ (n + 1) ^ 2 - 1 < 2 ^ upperHeight) ↔
      Nat.sqrt (2 ^ lowerHeight) ≤ n ∧ n < Nat.sqrt (2 ^ upperHeight) := by
  have positive : 0 < (n + 1) ^ 2 := by positivity
  have upper : (n + 1) ^ 2 - 1 < (2 : ℕ) ^ upperHeight ↔
      (n + 1) ^ 2 ≤ 2 ^ upperHeight := by omega
  rw [binary_height_start_iff, upper, ← Nat.le_sqrt']
  omega

theorem dyadic_height_iff (n : ℕ) :
    (2 ^ 3591 ≤ (n + 1) ^ 2 - 1 ∧ (n + 1) ^ 2 - 1 < 2 ^ 3593) ↔
      dyadicStart ≤ n ∧ n < Nat.sqrt (2 ^ 3593) :=
  binary_height_iff n 3591 3593

set_option exponentiation.threshold 3600 in
theorem dyadic_overlaps_tail : dyadicStart < 5 * 10 ^ 540 ∧
    5 * 10 ^ 540 < Nat.sqrt (2 ^ 3593) := by
  constructor
  · rw [dyadicStart, Nat.sqrt_lt']
    norm_num
  · apply Nat.succ_le_iff.mp
    rw [Nat.le_sqrt']
    norm_num

-- The cofactor and marked-prime replay supplies these fixed-point numerators.
private def dyadicMargin (score decay : ℤ) : ℤ :=
  let Q := 2 ^ 43
  let Y := 7062
  let gross := 8781111239809 * (Q * (3 * Y - score) / Y) / Q
  let error := (4 * 15659188412 * decay + Q - 1) / Q
  let credit := 81142685212 + (score - 14364) * 21216735
  gross - 8425924859677 - error - 15677464930 - 1 + credit

theorem dyadic_first_margin : dyadicMargin 14368 759250125 = 117333844309 ∧
    0 < dyadicMargin 14368 759250125 := by
  norm_num [dyadicMargin]

theorem dyadic_last_margin : dyadicMargin 14372 585461881 = 112446223930 ∧
    0 < dyadicMargin 14372 585461881 := by
  norm_num [dyadicMargin]

theorem dyadic_decay_enclosures :
    (2 : ℕ) ^ (3 * 36) * 759250125 ^ 8 ≥ (2 ^ 43) ^ 8 ∧
    (2 : ℕ) ^ (3 * 37) * 585461881 ^ 8 ≥ (2 ^ 43) ^ 8 := by
  norm_num

/-- Combine the dyadic proof and the previous tail once their analytic inputs are supplied. -/
theorem dyadic_extend_tail
    (dyadic : ∀ n : ℕ, 2 ^ 3591 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 3593 → HoldsAt n)
    (tail : ∀ n : ℕ, 5 * 10 ^ 540 ≤ n → HoldsAt n)
    {n : ℕ} (hn : dyadicStart ≤ n) : HoldsAt n := by
  by_cases h : 5 * 10 ^ 540 ≤ n
  · exact tail n h
  · have height := (dyadic_height_iff n).2 ⟨hn,
      (lt_of_not_ge h).trans dyadic_overlaps_tail.2⟩
    exact dyadic n height.1 height.2

/-- Combine the terminal dyadic interval with the original large-parameter tail. -/
theorem dyadic_terminal_extend_tail
    (dyadic : ∀ n : ℕ, 2 ^ 1837 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 3608 → HoldsAt n)
    (tail : ∀ n : ℕ, 5 * 10 ^ 540 ≤ n → HoldsAt n)
    {n : ℕ} (hn : Nat.sqrt (2 ^ 1837) ≤ n) : HoldsAt n := by
  by_cases h : 5 * 10 ^ 540 ≤ n
  · exact tail n h
  · have upper : Nat.sqrt (2 ^ 3593) ≤ Nat.sqrt (2 ^ 3608) :=
      Nat.sqrt_le_sqrt (pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) (by decide))
    have covered : n < Nat.sqrt (2 ^ 3608) :=
      ((lt_of_not_ge h).trans dyadic_overlaps_tail.2).trans_le upper
    have height := (binary_height_iff n 1837 3608).2 ⟨hn, covered⟩
    exact dyadic n height.1 height.2

theorem binary_height_extend_lower {lower existing : ℕ}
    (dyadic : ∀ n : ℕ, 2 ^ lower ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ existing → HoldsAt n)
    (tail : ∀ n : ℕ, Nat.sqrt (2 ^ existing) ≤ n → HoldsAt n)
    {n : ℕ} (hn : Nat.sqrt (2 ^ lower) ≤ n) : HoldsAt n := by
  by_cases h : Nat.sqrt (2 ^ existing) ≤ n
  · exact tail n h
  · have height := (binary_height_iff n lower existing).2 ⟨hn, lt_of_not_ge h⟩
    exact dyadic n height.1 height.2

theorem dyadic_join_terminal {lower : ℕ}
    (coarse : ∀ n : ℕ, 2 ^ lower ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 1837 → HoldsAt n)
    (terminal : ∀ n : ℕ, 2 ^ 1837 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 3608 → HoldsAt n)
    (tail : ∀ n : ℕ, 5 * 10 ^ 540 ≤ n → HoldsAt n)
    {n : ℕ} (hn : Nat.sqrt (2 ^ lower) ≤ n) : HoldsAt n :=
  binary_height_extend_lower coarse (fun _ hn' => dyadic_terminal_extend_tail terminal tail hn') hn

theorem dyadic_lower_extend_tail
    (lower : ∀ n : ℕ, 2 ^ 627 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 651 → HoldsAt n)
    (coarse : ∀ n : ℕ, 2 ^ 651 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 1837 → HoldsAt n)
    (terminal : ∀ n : ℕ, 2 ^ 1837 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 3608 → HoldsAt n)
    (tail : ∀ n : ℕ, 5 * 10 ^ 540 ≤ n → HoldsAt n)
    {n : ℕ} (hn : Nat.sqrt (2 ^ 627) ≤ n) : HoldsAt n :=
  binary_height_extend_lower lower (fun _ hn' => dyadic_join_terminal coarse terminal tail hn') hn

theorem quarter_score_le_iff (x height : ℕ) :
    2 ^ (4 * height) ≤ x ^ 4 ↔ 2 ^ height ≤ x := by
  rw [Nat.mul_comm 4 height, pow_mul, Nat.pow_le_pow_iff_left (by decide : (4 : ℕ) ≠ 0)]

theorem quarter_score_extend_lower {lower middle : ℕ}
    (lowerBand : ∀ n : ℕ, 2 ^ lower ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      ((n + 1) ^ 2 - 1) ^ 4 < 2 ^ middle → HoldsAt n)
    (tail : ∀ n : ℕ, 2 ^ middle ≤ ((n + 1) ^ 2 - 1) ^ 4 → HoldsAt n)
    {n : ℕ} (hn : 2 ^ lower ≤ ((n + 1) ^ 2 - 1) ^ 4) : HoldsAt n := by
  by_cases h : 2 ^ middle ≤ ((n + 1) ^ 2 - 1) ^ 4
  · exact tail n h
  · exact lowerBand n hn (lt_of_not_ge h)

theorem dyadic_pair_extend_tail
    (pair : ∀ n : ℕ, 2 ^ 2301 ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      ((n + 1) ^ 2 - 1) ^ 4 < 2 ^ 2364 → HoldsAt n)
    (weighted : ∀ n : ℕ, 2 ^ 591 ≤ (n + 1) ^ 2 - 1 → (n + 1) ^ 2 - 1 < 2 ^ 627 → HoldsAt n)
    (tail : ∀ n : ℕ, Nat.sqrt (2 ^ 627) ≤ n → HoldsAt n)
    {n : ℕ} (hn : 2 ^ 2301 ≤ ((n + 1) ^ 2 - 1) ^ 4) : HoldsAt n := by
  apply quarter_score_extend_lower pair _ hn
  intro m hm
  rw [show (2364 : ℕ) = 4 * 591 by rfl] at hm
  have height : 2 ^ 591 ≤ (m + 1) ^ 2 - 1 := (quarter_score_le_iff _ 591).mp hm
  exact binary_height_extend_lower weighted tail ((binary_height_start_iff m 591).mp height)

theorem dyadic_adaptive_extend_tail
    (adaptive : ∀ n : ℕ, 2 ^ 2283 ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      ((n + 1) ^ 2 - 1) ^ 4 < 2 ^ 2301 → HoldsAt n)
    (tail : ∀ n : ℕ, 2 ^ 2301 ≤ ((n + 1) ^ 2 - 1) ^ 4 → HoldsAt n)
    {n : ℕ} (hn : 2 ^ 2283 ≤ ((n + 1) ^ 2 - 1) ^ 4) : HoldsAt n :=
  quarter_score_extend_lower adaptive tail hn

theorem dyadic_pair_first_margin :
    (8322088184821 : ℤ) - 8451911534240 - 1 + 119317695200 + 10516045353 = 10391133 := by
  norm_num

theorem dyadic_profile_extend_tail
    (profile : ∀ n : ℕ, 2 ^ 1982 ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      ((n + 1) ^ 2 - 1) ^ 4 < 2 ^ 2210 → HoldsAt n)
    (double : ∀ n : ℕ, 2 ^ 2210 ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      ((n + 1) ^ 2 - 1) ^ 4 < 2 ^ 2283 → HoldsAt n)
    (tail : ∀ n : ℕ, 2 ^ 2283 ≤ ((n + 1) ^ 2 - 1) ^ 4 → HoldsAt n)
    {n : ℕ} (hn : 2 ^ 1982 ≤ ((n + 1) ^ 2 - 1) ^ 4) : HoldsAt n :=
  quarter_score_extend_lower profile (fun _ hm => quarter_score_extend_lower double tail hm) hn

theorem finite_and_binary_tail {height : ℕ}
    (finite : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ 128 ≤ (2 : ℕ) ^ (height * 64) → HoldsAt n)
    (tail : ∀ n : ℕ, (2 : ℕ) ^ height ≤ (n + 1) ^ 2 - 1 → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) : HoldsAt n := by
  by_cases h : (2 : ℕ) ^ height ≤ (n + 1) ^ 2 - 1
  · exact tail n h
  · have square_le : (n + 1) ^ 2 ≤ (2 : ℕ) ^ height := by omega
    have power_le := Nat.pow_le_pow_left square_le 64
    rw [← pow_mul, ← pow_mul, show (2 : ℕ) * 64 = 128 by rfl] at power_le
    exact finite n hn power_le

/-- A dyadic divisor's contribution is bounded by its reciprocal times the
    deficit-weighted upper envelope of the divisor's relative position. -/
theorem divisorDeficitSummand {j B k logd u δ μ : ℝ}
    (hlevel : j ≤ 4 * B) (hbitLo : B - k ≤ logd) (hbitHi : logd < B - k + 1)
    (hscore : u + δ = j - 4 * logd) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) :
    ((2 : ℝ) ^ (B - k))⁻¹ ≤
      (2 : ℝ) ^ (4 * μ * k) * ((2 : ℝ) ^ logd)⁻¹ *
      (2 : ℝ) ^ (-μ * u) * (2 : ℝ) ^ (-μ * δ) *
      min 2 ((2 : ℝ) ^ (k - u / 4)) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hmono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hterm : (2 : ℝ) ^ (logd - (B - k)) ≤ min 2 ((2 : ℝ) ^ (k - u / 4)) := by
    apply le_min
    · simpa using hmono (show logd - (B - k) ≤ 1 by linarith)
    · exact hmono (by linarith)
  have hinflate : 1 ≤ (2 : ℝ) ^ (4 * μ * k - μ * u - μ * δ) := by
    have hdebit : 0 ≤ 4 * k - u - δ := by linarith
    have hexp : 0 ≤ 4 * μ * k - μ * u - μ * δ := by
      rw [show 4 * μ * k - μ * u - μ * δ = μ * (4 * k - u - δ) by ring]
      exact mul_nonneg hμ hdebit
    simpa using hmono hexp
  let envelope : ℝ := min 2 ((2 : ℝ) ^ (k - u / 4))
  have henvelope : 0 ≤ envelope := le_min (by norm_num) (Real.rpow_nonneg htwo.le _)
  have hrpow : (0 : ℝ) < (2 : ℝ) ^ logd := Real.rpow_pos_of_pos htwo _
  calc
    ((2 : ℝ) ^ (B - k))⁻¹ =
      ((2 : ℝ) ^ logd)⁻¹ * ((2 : ℝ) ^ (logd - (B - k))) := by
        rw [Real.rpow_sub htwo logd (B - k)]
        field_simp
    _ ≤ ((2 : ℝ) ^ logd)⁻¹ * envelope :=
      mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hrpow.le)
    _ ≤ ((2 : ℝ) ^ logd)⁻¹ * (envelope * (2 : ℝ) ^ (4 * μ * k - μ * u - μ * δ)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrpow.le)
      simpa using mul_le_mul_of_nonneg_left hinflate henvelope
    _ = _ := by
      have hexp1 : 4 * μ * k - μ * u - μ * δ = (4 * μ * k + (-μ * u)) + (-μ * δ) := by ring
      rw [hexp1, Real.rpow_add htwo, Real.rpow_add htwo]
      dsimp [envelope]
      ring

theorem dyadic_terminal_minimum_arithmetic :
    (2 : ℕ) ^ (3 * 22) * 28892980823 ^ 8 ≥ (2 ^ 43) ^ 8 ∧
    (8781938677219 : ℤ) * (2 ^ 43 * (3 * 3626 - 7440) / 3626) / 2 ^ 43 -
      8413058488845 - (4 * 27250362037 * 28892980823 + 2 ^ 43 - 1) / 2 ^ 43 -
      36157758807 - 1 + 154574364758 = 31614848904 := by
  norm_num

end OppermannP2
