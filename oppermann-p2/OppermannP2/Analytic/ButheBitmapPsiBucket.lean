import OppermannP2.Analytic.ButheBitmapStats
import OppermannP2.Analytic.ButheWideLogBuckets
import OppermannP2.Analytic.ButheWidePsiReplay

/-! ψ carry updates from bitmap counts and first moments. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real ArithmeticFunction OppermannP2.ExplicitChebyshevButhe
open private cast_div_floor cast_div_ceil from OppermannP2.Analytic.ButheWideLogWords

private abbrev primeBucketSites (a p : ℕ) : Finset ℕ :=
  (Finset.range (p - a)).filter (fun i => (a + 1 + i).Prime)

/-- On an interval containing no proper prime powers, the increment in ψ equals
exactly the logarithm sum on the offset-indexed prime slice. -/
theorem psi_increment_prime_bucket {a p : ℕ} (ap : a ≤ p)
    (ordinary : ∀ n, a < n → n ≤ p → IsPrimePow n → n.Prime) :
    psi p = psi a + ∑ i ∈ primeBucketSites a p, log ((a + 1 + i : ℕ) : ℝ) := by
  have disjoint : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a p) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hp => (Finset.mem_Ioc.mp hp).1.not_ge (Finset.mem_Ioc.mp ha).2
  have reindex : Finset.Ioc a p = Finset.Ico (a + 1) (p + 1) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have full : (∑ n ∈ Finset.Ioc a p, vonMangoldt n) =
      ∑ i ∈ primeBucketSites a p, log ((a + 1 + i : ℕ) : ℝ) := by
    rw [reindex, Finset.sum_Ico_eq_sum_range, show p + 1 - (a + 1) = p - a by omega]
    rw [primeBucketSites, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have idx := Finset.mem_range.mp hi
    by_cases prime : (a + 1 + i).Prime
    · simp [prime, vonMangoldt_apply_prime]
    · have none : ¬ IsPrimePow (a + 1 + i) := fun pw =>
        prime (ordinary _ (by omega) (by omega) pw)
      simp only [ite_eq_right prime]
      exact vonMangoldt_eq_zero_iff.mpr none
  have cover := Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) ap
  unfold psi
  simp only [Nat.floor_natCast]
  rw [← cover, Finset.sum_union disjoint, full]

/-- The one-anchor carry update uses a count and first moment, without per-prime
logarithm or factorization calls. The slice excludes its initial endpoint and
includes its final endpoint. -/
def bitmapPsiBucketNext (s : GapPsiState) (p origin mask depth : ℕ) : GapPsiState :=
  let a := s.site + 1
  let stats := bitmapSliceStats mask (a - origin) (p - s.site) depth
  let logAnchor := wideLogWords a
  ⟨p, s.low + (stats.1 * logAnchor.1 + logDen * stats.2 / p),
    s.high + (stats.1 * logAnchor.2 + logDen * stats.2 ⌈/⌉ a)⟩

/-- The multiplier in each term is certified by the bitmap; all rational
corrections are rounded outwards at the existing carry scale. -/
theorem bitmapPsiBucketNext_sound {s : GapPsiState} {p origin width mask depth : ℕ}
    (before : s.site < p) (initial : origin ≤ s.site) (edge : p ≤ origin + width)
    (degree : (s.site + 1).log2 ≤ 36) (pad : p - s.site ≤ 8 * 2^depth)
    (primeBits : ∀ i ≤ width, mask.testBit i = true ↔ (origin + i).Prime)
    (ordinary : ∀ n, s.site < n → n ≤ p → IsPrimePow n → n.Prime)
    (carry : GapPsiBounds s) : GapPsiBounds (bitmapPsiBucketNext s p origin mask depth) := by
  let a := s.site + 1
  let stats := bitmapSliceStats mask (a - origin) (p - s.site) depth
  let primes := primeBucketSites s.site p
  have aN : a ≤ p := Nat.succ_le_of_lt before
  have a0 : 0 < (a : ℝ) := by unfold a; positivity
  have p0 : 0 < p := (Nat.zero_le _).trans_lt before
  have r0 : 0 ≤ ((p : ℝ) - a) / a :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast aN)) a0.le
  have outer : (a : ℝ) * (1 + (((p : ℝ) - a) / a)) = p := by
    field_simp
    ring
  have bits := bitmapSliceStats_prime (offset := a - origin) primeBits (by
    dsimp [a]
    omega) pad
  dsimp only at bits
  rw [Nat.add_sub_of_le (initial.trans (Nat.le_succ _))] at bits
  have cards : stats.1 = primes.card := bits.1
  have moment : stats.2 = ∑ i ∈ primes, i := bits.2
  have domain : ∀ i ∈ primes, (a : ℝ) ≤ ((a + i : ℕ) : ℝ) ∧
      ((a + i : ℕ) : ℝ) ≤ (a : ℝ) * (1 + ((p : ℝ) - a) / a) := by
    intro i hi
    have idx : i < p - s.site := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [outer]
    exact_mod_cast (show a ≤ a + i ∧ a + i ≤ p from ⟨Nat.le_add_right _ _, by dsimp [a]; omega⟩)
  have bounded := logBucket_bounds primes a0 r0 domain
  dsimp only at bounded
  rw [outer] at bounded
  have offset : (∑ i ∈ primes, ((a + i : ℕ) : ℝ)) - primes.card * (a : ℝ) = stats.2 := by
    rw [moment, Nat.cast_sum]
    simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [offset, ← cards] at bounded
  have aLog := wideLogWords_sound (show 0 < a by unfold a; positivity) degree
  have D : 0 < (logDen : ℝ) := by exact_mod_cast (by decide : 0 < logDen)
  have clo := mul_le_mul_of_nonneg_left aLog.1 (Nat.cast_nonneg (α := ℝ) stats.1)
  have chi := mul_le_mul_of_nonneg_left aLog.2.1 (Nat.cast_nonneg (α := ℝ) stats.1)
  have lo : ((stats.1 * (wideLogWords a).1 + logDen * stats.2 / p : ℕ) : ℝ) / logDen ≤
      ∑ i ∈ primes, log ((a + i : ℕ) : ℝ) := by
    rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc]
    exact (add_le_add clo (cast_div_floor D)).trans bounded.1
  have hi : (∑ i ∈ primes, log ((a + i : ℕ) : ℝ)) ≤
      ((stats.1 * (wideLogWords a).2 + logDen * stats.2 ⌈/⌉ a : ℕ) : ℝ) / logDen := by
    rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc]
    exact bounded.2.1.trans (add_le_add chi (cast_div_ceil (by unfold a; positivity) D))
  change ((s.low + (stats.1 * (wideLogWords a).1 + logDen * stats.2 / p) : ℕ) : ℝ) / logDen ≤ psi p ∧
    psi p ≤ ((s.high + (stats.1 * (wideLogWords a).2 + logDen * stats.2 ⌈/⌉ a) : ℕ) : ℝ) / logDen
  have exactIncrement : psi p = psi s.site + ∑ i ∈ primes, log ((a + i : ℕ) : ℝ) :=
    psi_increment_prime_bucket before.le ordinary
  rw [exactIncrement]
  simp only [Nat.cast_add, add_div] at lo hi ⊢
  exact ⟨add_le_add carry.1 lo, add_le_add carry.2 hi⟩

/-- Equal checked prime and prime-power bits on the requested slice rule out
proper prime powers there. Other sites of the same sieve block may have them. -/
theorem ordinary_of_equal_mask_slice {power prime origin width a b : ℕ}
    (initial : origin ≤ a) (edge : b ≤ origin + width)
    (pp : CorrectPowerMask origin width power)
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin + i).Prime)
    (equal : ((power >>> (a + 1 - origin)) % 2^(b - a)) =
      ((prime >>> (a + 1 - origin)) % 2^(b - a))) :
    ∀ n, a < n → n ≤ b → IsPrimePow n → n.Prime := by
  intro n lo hi hn
  have nOrigin : origin ≤ n := initial.trans lo.le
  have hit := (pp (n - origin) (by omega)).mpr (by rwa [Nat.add_sub_of_le nOrigin])
  have bitEq := congrArg (fun z : ℕ => z.testBit (n - (a + 1))) equal
  have off : a + 1 - origin + (n - (a + 1)) = n - origin := by omega
  have idx : n - (a + 1) < b - a := by omega
  simp only [Nat.testBit_mod_two_pow, idx, decide_true, Bool.true_and, Nat.testBit_shiftRight, off]
    at bitEq
  have marked := (pr (n - origin) (by omega)).mp (bitEq ▸ hit)
  rwa [Nat.add_sub_of_le nOrigin] at marked

end OppermannP2.ButheTransfer
