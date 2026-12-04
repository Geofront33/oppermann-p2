import OppermannP2.Basic

namespace OppermannP2

/-- Every integer starting point in the specified range has a prime within `gap`. -/
def HasPrimeGapBound (cutoff gap : ℕ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → x < cutoff → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + gap

/-- Rescale both half-intervals by a common prime so the prime-gap bound applies. -/
theorem holdsAt_of_prime_gap {cutoff gap n : ℕ}
    (primeGap : HasPrimeGapBound cutoff gap) (gapTwo : 2 ≤ gap)
    (nTwo : 2 ≤ n) (startTwo : 2 ≤ (n + 1) ^ 2 / cutoff)
    (startBelow : (n + 1) ^ 2 / cutoff < cutoff)
    (width : ((n + 1) ^ 2 / cutoff + gap) * gap < n) : HoldsAt n := by
  obtain ⟨p, pPrime, pLower, pUpper⟩ :=
    primeGap ((n + 1) ^ 2 / cutoff) startTwo startBelow
  have cutoffPositive : 0 < cutoff := by omega
  have squareUpper : (n + 1) ^ 2 < p * cutoff :=
    (Nat.div_lt_iff_lt_mul cutoffPositive).mp pLower
  have pGap : p * gap < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right gap pUpper) width
  have twoP : 2 * p ≤ n := by
    have gapP : 2 * p ≤ gap * p := Nat.mul_le_mul_right p gapTwo
    rw [Nat.mul_comm gap p] at gapP
    exact le_trans gapP (Nat.le_of_lt pGap)
  have nLeSquare : n ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  have witness (left : ℕ) (leftBound : n ^ 2 ≤ left)
      (rightBound : left + n ≤ (n + 1) ^ 2) :
      ∃ m : ℕ, left < m ∧ m < left + n ∧ IsP2 m := by
    have leftQuotientTwo : 2 ≤ left / p :=
      (Nat.le_div_iff_mul_le pPrime.pos).mpr (twoP.trans (nLeSquare.trans leftBound))
    have leftQuotientBelow : left / p < cutoff := by
      apply (Nat.div_lt_iff_lt_mul pPrime.pos).mpr
      rw [Nat.mul_comm cutoff p]
      exact lt_of_le_of_lt (le_trans (Nat.le_add_right left n) rightBound) squareUpper
    obtain ⟨q, qPrime, qLower, qUpper⟩ := primeGap (left / p) leftQuotientTwo leftQuotientBelow
    have productLower : left < p * q := by
      rw [Nat.mul_comm p q]
      exact (Nat.div_lt_iff_lt_mul pPrime.pos).mp qLower
    have productUpper : p * q < left + n := calc
      p * q ≤ p * (left / p + gap) := Nat.mul_le_mul_left p qUpper
      _ = p * (left / p) + p * gap := Nat.mul_add p (left / p) gap
      _ ≤ left + p * gap := Nat.add_le_add_right (Nat.mul_div_le left p) _
      _ < left + n := Nat.add_lt_add_left pGap left
    have factorsNe : p ≠ q := factors_ne_of_between_squares
      (lt_of_le_of_lt leftBound productLower) (lt_of_lt_of_le productUpper rightBound)
    exact ⟨p * q, productLower, productUpper, Or.inr ⟨p, q, pPrime, qPrime, factorsNe, rfl⟩⟩
  have middle : n ^ 2 + n = n * (n + 1) := by ring
  have right : n * (n + 1) + n + 1 = (n + 1) ^ 2 := by ring
  constructor
  · rw [← middle]
    exact witness (n ^ 2) le_rfl (by rw [middle]; exact (nested_endpoints n).2.le)
  · obtain ⟨m, mLower, mUpper, mP2⟩ :=
      witness (n * (n + 1)) (nested_endpoints n).1 (by rw [← right]; omega)
    exact ⟨m, mLower, by rw [← right]; omega, mP2⟩

/-- Campbell's reported prime-gap bound gives two witnesses above the
Sorenson–Webster range and through `3.9 × 10^16`. -/
theorem holdsAt_after_sorenson_webster
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    {n : ℕ} (nMin : 70500000000000 < n) (nMax : n ≤ 39000000000000000) : HoldsAt n := by
  have squareLower : 2 * 68000000000000000000 ≤ (n + 1) ^ 2 := by
    have nLower : 100000000000 ≤ n + 1 := by omega
    have productLower := Nat.mul_le_mul nLower nLower
    rw [pow_two]
    omega
  have squareUpper : (n + 1) ^ 2 ≤ 39000000000000003 * n := by
    calc
      (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
      _ ≤ 39000000000000003 * n := by
        have largeProduct := Nat.mul_le_mul_right n nMax
        omega
  have quotientUpper :
      (n + 1) ^ 2 / 68000000000000000000 * 68000000000000000000 ≤
        39000000000000003 * n := by
    exact le_trans (Nat.div_mul_le_self _ _) squareUpper
  apply holdsAt_of_prime_gap primeGap (by decide) (by omega)
  · exact (Nat.le_div_iff_mul_le (by decide)).mpr squareLower
  · omega
  · have scaledWidth :
        ((n + 1) ^ 2 / 68000000000000000000 + 1724) * 1724 * 68000000000000000000 <
          n * 68000000000000000000 := by
      calc
        _ = ((n + 1) ^ 2 / 68000000000000000000 * 68000000000000000000) * 1724
            + 1724 * 1724 * 68000000000000000000 := by ring
        _ ≤ (39000000000000003 * n) * 1724 + 1724 * 1724 * 68000000000000000000 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right 1724 quotientUpper) _
        _ < n * 68000000000000000000 := by
          clear quotientUpper squareUpper squareLower
          omega
    exact (Nat.mul_lt_mul_right (by decide)).mp scaledWidth

/-- Combine the prime-gap transfer with the separate small-range input. -/
theorem holdsAt_through_finite_range
    (primeGap : HasPrimeGapBound 68000000000000000000 1724)
    (smallRange : ∀ n : ℕ, 2 ≤ n → n ≤ 70500000000000 → HoldsAt n)
    {n : ℕ} (nTwo : 2 ≤ n) (nMax : n ≤ 39000000000000000) : HoldsAt n := by
  by_cases small : n ≤ 70500000000000
  · exact smallRange n nTwo small
  · exact holdsAt_after_sorenson_webster primeGap (by omega) nMax

/-- Integer form of a closed interval for the score `128 log₂(n + 1)`. -/
def InFiniteScore (lower upper n : ℕ) : Prop :=
  2 ^ lower ≤ (n + 1) ^ 128 ∧ (n + 1) ^ 128 ≤ 2 ^ upper

/-- The half-interval length has score at least one below that of `n+1`. -/
theorem half_length_score {n score : ℕ} (hn : 511 ≤ n) (hs : 1 ≤ score)
    (height : 2 ^ score ≤ (n + 1) ^ 128) : 2 ^ (score - 1) ≤ (2 * (n / 2)) ^ 128 := by
  let N : ℝ := (n : ℝ) + 1
  let H : ℝ := ((2 * (n / 2) : ℕ) : ℝ)
  have positive : 0 < N := by dsimp [N]; positivity
  have large : (512 : ℝ) ≤ N := by
    dsimp [N]
    have lower : (511 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have small : 256 / N ≤ 1 / 2 := by
    rw [div_le_iff₀ positive]
    linarith
  have two : 2 / N ≤ 1 := by
    rw [div_le_iff₀ positive]
    linarith
  have bernoulli := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - 2 / N by linarith) 128
  have factor : (1 / 2 : ℝ) ≤ (1 - 2 / N) ^ 128 := calc
    (1 / 2 : ℝ) ≤ 1 - 256 / N := by linarith
    _ = 1 + 128 * ((1 - 2 / N) - 1) := by ring
    _ ≤ (1 - 2 / N) ^ 128 := bernoulli
  have width : N - 2 ≤ H := by
    have naturalWidth : n ≤ 2 * (n / 2) + 1 := by omega
    have realWidth : (n : ℝ) ≤ H + 1 := by dsimp [H]; exact_mod_cast naturalWidth
    dsimp [N]
    linarith
  have compare : 1 - 2 / N ≤ H / N := by
    rw [← div_self positive.ne', ← sub_div]
    exact (div_le_div_iff_of_pos_right positive).2 width
  have ratio := factor.trans (pow_le_pow_left₀ (sub_nonneg.mpr two) compare 128)
  rw [div_pow, le_div_iff₀ (pow_pos positive _)] at ratio
  have result : N ^ 128 ≤ 2 * H ^ 128 := by linarith
  dsimp [N, H] at result
  have powerBound : (n + 1) ^ 128 ≤ 2 * (2 * (n / 2)) ^ 128 := by exact_mod_cast result
  have bound := height.trans powerBound
  have scoreEq : score = score - 1 + 1 := by omega
  rw [scoreEq, pow_succ] at bound
  omega

theorem finite_score_in_power_range {lower upper n : ℕ}
    (left : 2 ^ lower ≤ n + 1) (right : n + 1 ≤ 2 ^ upper) :
    InFiniteScore (128 * lower) (128 * upper) n := by
  unfold InFiniteScore
  rw [Nat.mul_comm 128 lower, Nat.mul_comm 128 upper, pow_mul, pow_mul]
  exact ⟨Nat.pow_le_pow_left left 128, Nat.pow_le_pow_left right 128⟩

theorem greaves_extend_finite_range
    (base : ∀ n : ℕ, 2 ≤ n → n ≤ 39000000000000000 → HoldsAt n)
    (greaves : ∀ n, InFiniteScore 7040 13056 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : n < 2 ^ 102) : HoldsAt n := by
  by_cases h : n ≤ 39000000000000000
  · exact base n hn h
  · have left : (2 : ℕ) ^ 55 ≤ n + 1 := by
      have below : (2 : ℕ) ^ 55 ≤ 39000000000000000 := by norm_num
      exact below.trans (by omega)
    have right : n + 1 ≤ 2 ^ 102 := Nat.succ_le_iff.mpr upper
    have score := finite_score_in_power_range left right
    change InFiniteScore 7040 13056 n at score
    exact greaves n score

theorem joint_extend_finite_range
    (base : ∀ n : ℕ, 2 ≤ n → n ≤ 39000000000000000 → HoldsAt n)
    (greaves : ∀ n, InFiniteScore 7040 13056 n → HoldsAt n)
    (joint : ∀ n, InFiniteScore 13000 26108 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : (n + 1) ^ 128 ≤ 2 ^ 26108) : HoldsAt n := by
  by_cases h : n < 2 ^ 102
  · exact greaves_extend_finite_range base greaves hn h
  · have lower : (2 : ℕ) ^ 102 ≤ n + 1 := (le_of_not_gt h).trans (Nat.le_succ n)
    have powerLower := Nat.pow_le_pow_left lower 128
    rw [← pow_mul, show (102 : ℕ) * 128 = 13056 by rfl] at powerLower
    have overlap : (2 : ℕ) ^ 13000 ≤ 2 ^ 13056 :=
      pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) (by decide)
    exact joint n ⟨overlap.trans powerLower, upper⟩

theorem terminal_score_upper_iff (n : ℕ) :
    (n + 1) ^ 128 ≤ (2 : ℕ) ^ 29504 ↔ n < Nat.sqrt (2 ^ 461) := by
  rw [show (128 : ℕ) = 2 * 64 by rfl, show (29504 : ℕ) = 461 * 64 by rfl,
    pow_mul, pow_mul, Nat.pow_le_pow_iff_left (by decide : (64 : ℕ) ≠ 0), ← Nat.le_sqrt']
  exact Nat.succ_le_iff

theorem terminal_extend_finite_range
    (base : ∀ n : ℕ, 2 ≤ n → n ≤ 39000000000000000 → HoldsAt n)
    (greaves : ∀ n, InFiniteScore 7040 13056 n → HoldsAt n)
    (joint : ∀ n, InFiniteScore 13000 26108 n → HoldsAt n)
    (terminal : ∀ n, InFiniteScore 25984 29504 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : n < Nat.sqrt (2 ^ 461)) : HoldsAt n := by
  by_cases h : (n + 1) ^ 128 ≤ (2 : ℕ) ^ 26108
  · exact joint_extend_finite_range base greaves joint hn h
  · have overlap : (2 : ℕ) ^ 25984 ≤ 2 ^ 26108 :=
      pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) (by decide)
    exact terminal n ⟨overlap.trans (le_of_lt (lt_of_not_ge h)), (terminal_score_upper_iff n).mpr upper⟩

theorem edge_extend_finite_range
    (base : ∀ n : ℕ, 2 ≤ n → n ≤ 39000000000000000 → HoldsAt n)
    (greaves : ∀ n, InFiniteScore 7040 13056 n → HoldsAt n)
    (joint : ∀ n, InFiniteScore 13000 26108 n → HoldsAt n)
    (terminal : ∀ n, InFiniteScore 25984 29504 n → HoldsAt n)
    (edge : ∀ n, InFiniteScore 29504 29952 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : n < 2 ^ 234) : HoldsAt n := by
  by_cases h : n < Nat.sqrt (2 ^ 461)
  · exact terminal_extend_finite_range base greaves joint terminal hn h
  · have lower := le_of_lt (lt_of_not_ge (fun h' => h ((terminal_score_upper_iff n).mp h')))
    have upperPower := Nat.pow_le_pow_left (Nat.succ_le_iff.mpr upper) 128
    rw [← pow_mul, show (234 : ℕ) * 128 = 29952 by rfl] at upperPower
    exact edge n ⟨lower, upperPower⟩

theorem residual_extend_finite_range
    (beforeEdge : ∀ n : ℕ, 2 ≤ n → n < 2 ^ 234 → HoldsAt n)
    (residual : ∀ n, InFiniteScore 29952 30116 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7529) : HoldsAt n := by
  by_cases h : n < 2 ^ 234
  · exact beforeEdge n hn h
  · have lower : (2 : ℕ) ^ 234 ≤ n + 1 := (le_of_not_gt h).trans (Nat.le_succ n)
    have lowerPower := Nat.pow_le_pow_left lower 128
    rw [← pow_mul, show (234 : ℕ) * 128 = 29952 by rfl] at lowerPower
    have upperPower := Nat.pow_le_pow_left upper 4
    rw [← pow_mul, ← pow_mul, show (32 : ℕ) * 4 = 128 by rfl,
      show (7529 : ℕ) * 4 = 30116 by rfl] at upperPower
    exact residual n ⟨lowerPower, upperPower⟩

theorem batch_extend_finite_range
    (beforeBatch : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7529 → HoldsAt n)
    (batch : ∀ n, InFiniteScore 30116 30616 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : (n + 1) ^ 16 ≤ (2 : ℕ) ^ 3827) : HoldsAt n := by
  by_cases h : (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7529
  · exact beforeBatch n hn h
  · have lower : (2 : ℕ) ^ 7529 ≤ (n + 1) ^ 32 := le_of_not_ge h
    have lowerPower := Nat.pow_le_pow_left lower 4
    rw [← pow_mul, ← pow_mul, show (7529 : ℕ) * 4 = 30116 by rfl,
      show (32 : ℕ) * 4 = 128 by rfl] at lowerPower
    have upperPower := Nat.pow_le_pow_left upper 8
    rw [← pow_mul, ← pow_mul, show (16 : ℕ) * 8 = 128 by rfl,
      show (3827 : ℕ) * 8 = 30616 by rfl] at upperPower
    exact batch n ⟨lowerPower, upperPower⟩

theorem prime_mass_extend_finite_range
    (beforePrimeMass : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ 16 ≤ (2 : ℕ) ^ 3827 → HoldsAt n)
    (primeMass : ∀ n, InFiniteScore 30616 30812 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7703) : HoldsAt n := by
  by_cases h : (n + 1) ^ 16 ≤ (2 : ℕ) ^ 3827
  · exact beforePrimeMass n hn h
  · have lower : (2 : ℕ) ^ 3827 ≤ (n + 1) ^ 16 := le_of_not_ge h
    have lowerPower := Nat.pow_le_pow_left lower 8
    rw [← pow_mul, ← pow_mul, show (3827 : ℕ) * 8 = 30616 by rfl,
      show (16 : ℕ) * 8 = 128 by rfl] at lowerPower
    have upperPower := Nat.pow_le_pow_left upper 4
    rw [← pow_mul, ← pow_mul, show (32 : ℕ) * 4 = 128 by rfl,
      show (7703 : ℕ) * 4 = 30812 by rfl] at upperPower
    exact primeMass n ⟨lowerPower, upperPower⟩

theorem quadratic_block_upper (hits root : ℕ) :
    (if hits = 0 then (root : ℤ) * ((root : ℤ) + 1) else 0) ≤
      ((hits : ℤ) - (root : ℤ)) * ((hits : ℤ) - (root : ℤ) - 1) := by
  by_cases zero : hits = 0
  · subst hits
    simp only [Nat.cast_zero]
    ring_nf
    rfl
  · rw [ite_eq_right zero]
    by_cases le : hits ≤ root
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)

theorem quadratic_extend_finite_range
    (beforeQuadratic : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7703 → HoldsAt n)
    (quadratic : ∀ n, InFiniteScore 30812 31552 n → HoldsAt n)
    {n : ℕ} (hn : 2 ≤ n) (upper : (n + 1) ^ 128 ≤ (2 : ℕ) ^ 31552) : HoldsAt n := by
  by_cases h : (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7703
  · exact beforeQuadratic n hn h
  · have lower : (2 : ℕ) ^ 7703 ≤ (n + 1) ^ 32 := le_of_not_ge h
    have lowerPower := Nat.pow_le_pow_left lower 4
    rw [← pow_mul, ← pow_mul, show (7703 : ℕ) * 4 = 30812 by rfl,
      show (32 : ℕ) * 4 = 128 by rfl] at lowerPower
    exact quadratic n ⟨lowerPower, upper⟩

end OppermannP2
