import OppermannP2.Analytic.CompactThetaPilot
import OppermannP2.Analytic.ButheWidePsiReplay

/-! Uniform ψ blocks use a population count of ordinary primes and exact
directed logarithms only at the sparse proper prime powers. -/

namespace OppermannP2.ButheTransfer

open Finset Chebyshev Real ArithmeticFunction
open OppermannP2.ExplicitChebyshevButhe (logDen)
open OppermannP2.CompactThetaCount (blockPrimes fastCountBits fastCountBits_eq)
open LegendreP2.CompletePrimes (members mem_members members_sorted)
open private slice slice_count from OppermannP2.Analytic.CompactThetaPilot
open private properPowerSites_spec from OppermannP2.Analytic.ButhePsiPowerMask
open private cast_div_ceil from OppermannP2.Analytic.ButheWideLogWords

abbrev CorrectProperPowerMask (origin width mask : ℕ) : Prop :=
  ∀ i ≤ width, mask.testBit i = true ↔ IsPrimePow (origin+i) ∧ ¬(origin+i).Prime

/-- Prime sites are contained in the power bitmap, so XOR removes them. -/
def properPowerDiff (prime power : ℕ) : ℕ := power ^^^ prime

theorem properPowerDiff_correct {origin width prime power : ℕ}
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (pp : CorrectPowerMask origin width power) :
    CorrectProperPowerMask origin width (properPowerDiff prime power) := by
  intro i hi
  by_cases hp : (origin+i).Prime
  · have primeBit := (pr i hi).mpr hp
    have powerBit := (pp i hi).mpr hp.isPrimePow
    simp [properPowerDiff, Nat.testBit_xor, primeBit, powerBit, hp]
  · have miss : prime.testBit i = false :=
      Bool.eq_false_iff.mpr (fun h => hp ((pr i hi).mp h))
    simpa only [properPowerDiff, Nat.testBit_xor, miss, Bool.xor_false, hp, not_false_eq_true, and_true]
      using pp i hi

/-- The same correction bitmap can be obtained directly from the square-root
basis. This avoids building the dense union solely to subtract its prime sites. -/
theorem properPowerSites_mask_correct {origin width basis : ℕ}
    (basisOK : ∀ p ≤ (origin+width).sqrt, basis.testBit p = true ↔ p.Prime) :
    CorrectProperPowerMask origin width (sitesMask (properPowerSites origin width basis)) := by
  intro i hi
  rw [sitesMask_spec, properPowerSites_spec basisOK]
  simp only [hi, true_and]
  constructor
  · rintro ⟨p,k,hp,hk,eq⟩
    exact ⟨(isPrimePow_nat_iff _).mpr ⟨p,k,hp,by omega,eq⟩,
      eq ▸ Nat.Prime.not_prime_pow hk⟩
  · rintro ⟨pow,hp⟩
    obtain ⟨p,k,pr,kp,eq⟩ := (isPrimePow_nat_iff _).mp pow
    have k1 : k ≠ 1 := by
      intro h
      subst k
      rw [pow_one] at eq
      exact hp (eq ▸ pr)
    exact ⟨p,k,pr,by omega,eq⟩

/-- With a checked prime view, the absolute XOR can be replaced by the
directly enumerated sparse bitmap, even outside the certified block. -/
theorem properPowerDiff_eq_sitesMask {origin width prime basis : ℕ}
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (basisOK : ∀ p ≤ (origin+width).sqrt, basis.testBit p = true ↔ p.Prime) :
    properPowerDiff prime (powerMask origin width prime basis) =
      sitesMask (properPowerSites origin width basis) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i ≤ width
  · have agree := (properPowerDiff_correct pr (correctPowerMask_of_primeViews pr basisOK) i h).trans
        (properPowerSites_mask_correct basisOK i h).symm
    cases left : (properPowerDiff prime (powerMask origin width prime basis)).testBit i <;>
      cases right : (sitesMask (properPowerSites origin width basis)).testBit i <;>
      simp_all
  · have empty : (sitesMask (properPowerSites origin width basis)).testBit i = false :=
      Bool.eq_false_iff.mpr fun marked => h ((properPowerSites_spec basisOK).mp
        ((sitesMask_spec _ _).mp marked)).1
    rw [properPowerDiff, powerMask, Nat.testBit_xor, Nat.testBit_or, empty]
    cases prime.testBit i <;> rfl

/-- Extract only the set bits of the proper-power slice, with its left
endpoint excluded and its right endpoint included. -/
def sparsePowerSites (origin a k proper : ℕ) : List ℕ :=
  members (k+3) (a+1) ((proper >>> (a+1-origin)) % 2^(8*2^k))

theorem sparsePowerSites_mem {origin width proper a k n : ℕ}
    (correct : CorrectProperPowerMask origin width proper)
    (left : origin ≤ a) (right : a+8*2^k ≤ origin+width) :
    n ∈ sparsePowerSites origin a k proper ↔
      n ∈ Ioc a (a+8*2^k) ∧ IsPrimePow n ∧ ¬ n.Prime := by
  have w : (2:ℕ)^(k+3) = 8*2^k := by rw [pow_add]; ring
  rw [sparsePowerSites, mem_members, w, mem_Ioc]
  by_cases loc : a < n ∧ n ≤ a+8*2^k
  · have l : a+1 ≤ n := by omega
    have r : n < a+1+8*2^k := by omega
    have off : a+1-origin+(n-(a+1)) = n-origin := by omega
    have fits : n-(a+1) < 8*2^k := by omega
    have global : n-origin ≤ width := by omega
    have begin : origin ≤ n := by omega
    simp only [l, r, loc, true_and, Nat.testBit_mod_two_pow, fits, decide_true, Bool.true_and,
      Nat.testBit_shiftRight, off, correct _ global, Nat.add_sub_of_le begin]
  · have other : ¬(a+1 ≤ n ∧ n < a+1+8*2^k) := by omega
    exact iff_of_false (fun h => other ⟨h.1,h.2.1⟩) (fun h => loc h.1)

theorem sparsePowerSites_nodup (origin a k proper : ℕ) :
    (sparsePowerSites origin a k proper).Nodup := by
  unfold sparsePowerSites
  exact (members_sorted ..).imp (fun h => ne_of_lt h)

/-- A block increment separates dense prime logs from exact logs of the
minimum prime divisors of its proper prime powers. -/
theorem psi_increment_sparse {origin width proper a k : ℕ}
    (correct : CorrectProperPowerMask origin width proper)
    (left : origin ≤ a) (right : a+8*2^k ≤ origin+width) :
    psi (a+8*2^k : ℕ) = psi a +
      (∑ p ∈ blockPrimes a (a+8*2^k), log (p:ℝ)) +
      ∑ n ∈ (sparsePowerSites origin a k proper).toFinset, log (n.minFac:ℝ) := by
  classical
  let b := a+8*2^k
  change psi (b:ℝ) = _
  have order : a ≤ b := Nat.le_add_right _ _
  have disjoint : Disjoint (Ioc 0 a) (Ioc a b) := by
    rw [disjoint_left]
    exact fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
  have sparse : (sparsePowerSites origin a k proper).toFinset =
      (Ioc a b).filter (fun n => IsPrimePow n ∧ ¬n.Prime) := by
    ext n
    rw [List.mem_toFinset, sparsePowerSites_mem correct left right, mem_filter]
  rw [sparse]
  unfold psi
  simp only [Nat.floor_natCast]
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) order, Finset.sum_union disjoint, add_assoc]
  congr 1
  unfold blockPrimes
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases prime : n.Prime
  · simp [prime, vonMangoldt_apply_prime prime]
  · by_cases power : IsPrimePow n <;> simp [vonMangoldt_apply, prime, power]

private def sparseLogs (sites : List ℕ) : ℕ × ℕ :=
  ((sites.map (fun n => (wideLogWords n.minFac).1)).sum,
    (sites.map (fun n => (wideLogWords n.minFac).2)).sum)

private theorem sparseLogs_sound {sites : List ℕ} (nd : sites.Nodup)
    (pos : ∀ n ∈ sites, 0 < n) (degree : ∀ n ∈ sites, n.log2 ≤ 36) :
    ((sparseLogs sites).1:ℝ)/logDen ≤ ∑ n ∈ sites.toFinset, log (n.minFac:ℝ) ∧
      (∑ n ∈ sites.toFinset, log (n.minFac:ℝ)) ≤ ((sparseLogs sites).2:ℝ)/logDen := by
  have h (n : ℕ) (hn : n ∈ sites.toFinset) :
      (((wideLogWords n.minFac).1:ℕ):ℝ)/logDen ≤ log (n.minFac:ℝ) ∧
        log (n.minFac:ℝ) ≤ (((wideLogWords n.minFac).2:ℕ):ℝ)/logDen := by
    have mem := List.mem_toFinset.mp hn
    have minLog : n.minFac.log2 ≤ 36 := by
      apply le_trans _ (degree n mem)
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (Nat.minFac_le (pos n mem))
    have checked := wideLogWords_sound (Nat.minFac_pos n) minLog
    exact ⟨checked.1,checked.2.1⟩
  unfold sparseLogs
  simp only [← List.sum_toFinset _ nd, Nat.cast_sum, Finset.sum_div]
  exact ⟨sum_le_sum (fun n hn => (h n hn).1), sum_le_sum (fun n hn => (h n hn).2)⟩

/-- The same slice computation as the compact θ certificate. -/
def uniformPrimeCount (origin a k prime : ℕ) : ℕ :=
  fastCountBits k (slice origin prime a k >>> 1)

theorem uniformPrimeCount_eq {origin width prime a k : ℕ}
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (left : origin ≤ a) (right : a+8*2^k ≤ origin+width) :
    (blockPrimes a (a+8*2^k)).card = uniformPrimeCount origin a k prime := by
  unfold uniformPrimeCount
  rw [fastCountBits_eq]
  exact slice_count pr left right

/-- One log lookup at the left anchor and one rational slope allowance
suffice for the ordinary primes. The remainder uses only the sparse bits. -/
def sparsePsiBlockNext (origin prime proper k : ℕ) (s : GapPsiState) : GapPsiState :=
  let width := 8*2^k
  let count := uniformPrimeCount origin s.site k prime
  let word := wideLogWords s.site
  let sparse := sparseLogs (sparsePowerSites origin s.site k proper)
  ⟨s.site+width, s.low+count*word.1+sparse.1,
    s.high+count*word.2+(logDen*count*width ⌈/⌉ s.site)+sparse.2⟩

/-- A fixed-point update valid for either a dense-mask difference or the
directly generated sparse correction bitmap. -/
theorem sparsePsiBlockNext_sound {origin width prime proper k : ℕ} {s : GapPsiState}
    (positive : 0 < s.site) (start : origin ≤ s.site) (stop : s.site+8*2^k ≤ origin+width)
    (degree : (s.site+8*2^k).log2 ≤ 36)
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (pw : CorrectProperPowerMask origin width proper) (state : GapPsiBounds s) :
    GapPsiBounds (sparsePsiBlockNext origin prime proper k s) := by
  let a := s.site
  let w := 8*2^k
  let b := a+w
  let c := uniformPrimeCount origin a k prime
  let A := wideLogWords a
  let S := sparsePowerSites origin a k proper
  let P := blockPrimes a b
  have ap : 0 < (a:ℝ) := by exact_mod_cast positive
  have d : 0 < (logDen:ℝ) := by exact_mod_cast (by decide : 0 < logDen)
  have time {n : ℕ} (h : n ≤ b) : n.log2 ≤ 36 := by
    refine le_trans ?_ degree
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h
  have count : P.card = c := uniformPrimeCount_eq pr start stop
  have anchor := wideLogWords_sound positive (time (Nat.le_add_right a w))
  have bounds (p : ℕ) (hp : p ∈ P) :
      (A.1:ℝ)/logDen ≤ log (p:ℝ) ∧
        log (p:ℝ) ≤ (A.2:ℝ)/logDen+(w:ℝ)/a := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have n : (a:ℝ) ≤ p := by exact_mod_cast lo.le
    have e : (p:ℝ) ≤ (a:ℝ)+(w:ℝ) := by exact_mod_cast hi
    have pp : 0 < (p:ℝ) := ap.trans_le n
    have step := log_le_sub_one_of_pos (div_pos pp ap)
    rw [log_div pp.ne' ap.ne'] at step
    have rate : (p:ℝ)/a ≤ 1+(w:ℝ)/a := by
      have h := div_le_div_of_nonneg_right e ap.le
      simpa only [add_div, div_self ap.ne'] using h
    exact ⟨anchor.1.trans (log_le_log ap n), by linarith only [anchor.2.1,step,rate]⟩
  have floor : (c:ℝ)*((A.1:ℝ)/logDen) ≤ ∑ p ∈ P, log (p:ℝ) := by
    have t := sum_le_sum (fun p hp => (bounds p hp).1)
    simpa only [sum_const, nsmul_eq_mul, count] using t
  have high : (∑ p ∈ P, log (p:ℝ)) ≤ (c:ℝ)*((A.2:ℝ)/logDen+(w:ℝ)/a) := by
    have t := sum_le_sum (fun p hp => (bounds p hp).2)
    simpa only [sum_const, nsmul_eq_mul, count] using t
  have rounded : (c:ℝ)*((w:ℝ)/a) ≤
      (((logDen*c*w ⌈/⌉ a : ℕ):ℝ)/logDen) := by
    have check := cast_div_ceil (n := c*w) positive d
    simpa only [Nat.cast_mul, mul_div_assoc, Nat.mul_assoc] using check
  have properWords := sparseLogs_sound (sparsePowerSites_nodup ..)
    (fun n hn => positive.trans ((mem_Ioc.mp ((sparsePowerSites_mem pw start stop).mp hn).1).1))
    (fun n hn => time ((mem_Ioc.mp ((sparsePowerSites_mem pw start stop).mp hn).1).2))
  have split := psi_increment_sparse pw start stop
  rcases state with ⟨stateLo,stateHi⟩
  change ↑(s.low+c*A.1+(sparseLogs S).1)/logDen ≤ psi b ∧
    psi b ≤ ↑(s.high+c*A.2+(logDen*c*w ⌈/⌉ a)+(sparseLogs S).2)/logDen
  simp only [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  change psi b = psi a + (∑ p ∈ P, log (p:ℝ)) +
    (∑ n ∈ S.toFinset, log (n.minFac:ℝ)) at split
  rw [split]
  exact ⟨by linarith only [stateLo, floor, properWords.1],
    by linarith only [stateHi, high, rounded, properWords.2, mul_add (c:ℝ) ((A.2:ℝ)/logDen) ((w:ℝ)/a)]⟩

/-- Mixed endpoint tests certify all real points of the block and update
the existing verified prefix. k = 4, 5, 6 gives 128, 256, 512 sites. -/
theorem extendVerified_sparsePsiBlock {origin width prime proper k : ℕ} {s : GapPsiState}
    (positive : 1 ≤ s.site) (start : origin ≤ s.site) (stop : s.site+8*2^k ≤ origin+width)
    (degree : (s.site+8*2^k).log2 ≤ 36)
    (pr : ∀ i ≤ width, prime.testBit i = true ↔ (origin+i).Prime)
    (pw : CorrectProperPowerMask origin width proper) (old : VerifiedGapPsi s)
    (checked : WidePsiBucketBudget s (sparsePsiBlockNext origin prime proper k s)) :
    VerifiedGapPsi (sparsePsiBlockNext origin prime proper k s) :=
  extendVerifiedWidePsi_bucket_of_bounds positive old
    (sparsePsiBlockNext_sound (Nat.zero_lt_one.trans_le positive) start stop degree pr pw old.1) checked

#print axioms properPowerDiff_correct
#print axioms properPowerSites_mask_correct
#print axioms properPowerDiff_eq_sitesMask
#print axioms psi_increment_sparse
#print axioms sparsePsiBlockNext_sound
#print axioms extendVerified_sparsePsiBlock

end OppermannP2.ButheTransfer
