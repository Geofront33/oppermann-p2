import OppermannP2.Analytic.ButhePsiGapReplay

/-! A prime-power bitmap obtained from a checked prime bitmap and its square-root basis. -/

namespace OppermannP2.ButheTransfer

/-- Encode the indices on a list as a binary mask. Repeated indices are harmless. -/
def sitesMask (sites : List ℕ) : ℕ := sites.foldr (fun i mask => (2 ^ i) ||| mask) 0

theorem sitesMask_spec (sites : List ℕ) (i : ℕ) :
    (sitesMask sites).testBit i = true ↔ i ∈ sites := by
  induction sites with
  | nil => simp [sitesMask]
  | cons j rest ih =>
    change ((2 ^ j) ||| sitesMask rest).testBit i = true ↔ i ∈ j :: rest
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

/-- Enumerate the proper prime powers in one block. Only bases at most the
square root of the right edge are examined. -/
def properPowerSites (origin width basis : ℕ) : List ℕ :=
  let top := origin + width
  ((List.range (top.sqrt + 1)).filter (fun p => basis.testBit p)).flatMap fun p =>
    (((List.range (Nat.log 2 top + 1)).map (fun k => k + 2)).map (fun k => p ^ k)).filterMap
      (fun n => if origin ≤ n ∧ n ≤ top then some (n - origin) else none)

private theorem properPowerSites_spec {origin width basis i : ℕ}
    (cert : ∀ p ≤ (origin + width).sqrt, basis.testBit p = true ↔ p.Prime) :
    i ∈ properPowerSites origin width basis ↔
      i ≤ width ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = origin + i := by
  simp only [properPowerSites, List.mem_flatMap, List.mem_filter, List.mem_range,
    List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨p, ⟨hp, hpbit⟩, n, ⟨k, ⟨j, _, rfl⟩, rfl⟩, hm⟩
    split at hm
    · rename_i hw
      obtain rfl := Option.some.inj hm
      have hprime := (cert p (Nat.lt_succ_iff.mp hp)).mp hpbit
      exact ⟨by omega, p, j + 2, hprime, by omega, (Nat.add_sub_of_le hw.1).symm⟩
    · contradiction
  · rintro ⟨hi, p, k, hp, hk, hpow⟩
    have top : p ^ k ≤ origin + width := hpow.le.trans (Nat.add_le_add_left hi _)
    have square : p ≤ (origin + width).sqrt :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hk).trans top)
    have exp : k ≤ Nat.log 2 (origin + width) := by
      have mono := Nat.log_mono_right (b := 2) ((Nat.pow_le_pow_left hp.two_le k).trans top)
      simpa only [Nat.log_pow Nat.one_lt_two] using mono
    refine ⟨p, ⟨Nat.lt_succ_of_le square, (cert p square).mpr hp⟩,
      p ^ k, ⟨k, ⟨k - 2, by omega, Nat.sub_add_cancel hk⟩, rfl⟩, ?_⟩
    rw [hpow, ite_eq_left ⟨Nat.le_add_right _ _, Nat.add_le_add_left hi _⟩]
    simp

/-- Union the ordinary prime bitmap with the positions of proper prime powers. -/
def powerMask (origin width primeMask basis : ℕ) : ℕ :=
  primeMask ||| sitesMask (properPowerSites origin width basis)

/-- Correctness requires two independently certified prime views. The local mask
covers the block, while the basis stops at its square-root bound. -/
theorem correctPowerMask_of_primeViews {origin width primeMask basis : ℕ}
    (primes : ∀ i ≤ width, primeMask.testBit i = true ↔ (origin + i).Prime)
    (small : ∀ p ≤ (origin + width).sqrt, basis.testBit p = true ↔ p.Prime) :
    CorrectPowerMask origin width (powerMask origin width primeMask basis) := by
  intro i hi
  simp only [powerMask, Nat.testBit_or, Bool.or_eq_true, primes i hi,
    sitesMask_spec, properPowerSites_spec small, hi, true_and]
  constructor
  · rintro (prime | ⟨p, k, hp, hk, eq⟩)
    · exact prime.isPrimePow
    · exact (isPrimePow_nat_iff _).mpr ⟨p, k, hp, by omega, eq⟩
  · intro h
    obtain ⟨p, k, hp, hk, eq⟩ := (isPrimePow_nat_iff _).mp h
    rcases eq_or_ne k 1 with rfl | nk
    · have eq' : p = origin + i := by simpa only [pow_one] using eq
      exact Or.inl (eq' ▸ hp)
    · exact Or.inr ⟨p, k, hp, by omega, eq⟩

end OppermannP2.ButheTransfer
