import OppermannP2.Analytic.ButhePsiPowerMask

/-! A segmented sieve whose only basis primes lie below the square root of the block. -/

namespace OppermannP2.ButheTransfer

open LegendreP2.CompletePrimes
open private complement_spec from LegendreP2.CompletePrimes

/-- Mark all offsets `i` in a fixed block at which `p` divides `origin + i`. -/
def shiftedStripe (origin width p : ℕ) : ℕ :=
  ((stripe p ((width / p).log2 + 2)) >>> (origin % p)) % 2 ^ (width + 1)

/-- One shifted periodic stripe gives exactly one divisibility test across a block. -/
theorem shiftedStripe_spec {origin width p i : ℕ} (pos : 0 < p) (hi : i ≤ width) :
    (shiftedStripe origin width p).testBit i = true ↔ p ∣ origin + i := by
  let A := 2 ^ ((width / p).log2 + 1) * p
  have room : width < A := (Nat.div_lt_iff_lt_mul pos).mp Nat.lt_log2_self
  have pA : p ≤ A := by
    change p ≤ 2 ^ ((width / p).log2 + 1) * p
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have pad : origin % p + i < 2 ^ ((width / p).log2 + 2) * p := by
    rw [show (width / p).log2 + 2 = ((width / p).log2 + 1) + 1 by rfl,
      pow_succ, Nat.mul_two, Nat.add_mul]
    change origin % p + i < A + A
    have small := Nat.mod_lt origin pos
    omega
  simp only [shiftedStripe, Nat.testBit_mod_two_pow, Nat.lt_succ_of_le hi, decide_true,
    Bool.true_and, Nat.testBit_shiftRight, stripe_spec pos, pad, and_true]
  have originEq : origin + i = (origin % p + i) + p * (origin / p) := by
    rw [Nat.add_right_comm, Nat.mod_add_div]
  rw [originEq]
  exact Nat.dvd_add_iff_left (dvd_mul_right p (origin / p))

private def compositeStripe (origin width : ℕ) (bases : List ℕ) : ℕ :=
  bases.foldr (fun p mask => shiftedStripe origin width p ||| mask) 0

private theorem compositeStripe_spec {origin width i : ℕ} {bases : List ℕ}
    (hi : i ≤ width) (pos : ∀ p ∈ bases, 0 < p) :
    (compositeStripe origin width bases).testBit i = true ↔
      ∃ p ∈ bases, p ∣ origin + i := by
  induction bases with
  | nil => simp [compositeStripe]
  | cons p tail ih =>
    have pp := pos p (List.mem_cons_self ..)
    have tp : ∀ q ∈ tail, 0 < q := fun q h => pos q (List.mem_cons_of_mem _ h)
    change (shiftedStripe origin width p ||| compositeStripe origin width tail).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, shiftedStripe_spec pp hi, ih tp, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hd⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q, rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq, hd⟩

/-- Complement the union of shifted stripes for the square-root prime basis. -/
def segmentPrimeMask (origin width basis : ℕ) : ℕ :=
  let candidates := (List.range ((origin + width).sqrt + 1)).filter basis.testBit
  complement (compositeStripe origin width candidates) (width + 1)

/-- The only source of primality information is the checked basis. The block
starts above every basis prime, so no prime itself is struck out. -/
theorem segmentPrimeMask_spec {origin width basis : ℕ} (begin : 2 ≤ origin)
    (separate : (origin + width).sqrt < origin)
    (cert : ∀ p ≤ (origin + width).sqrt, basis.testBit p = true ↔ p.Prime) :
    ∀ i ≤ width, (segmentPrimeMask origin width basis).testBit i = true ↔ (origin + i).Prime := by
  intro i hi
  let candidates := (List.range ((origin + width).sqrt + 1)).filter basis.testBit
  have members (p : ℕ) : p ∈ candidates ↔ p ≤ (origin + width).sqrt ∧ p.Prime := by
    simp only [candidates, List.mem_filter, List.mem_range, Nat.lt_succ_iff]
    exact and_congr_right (fun h => cert p h)
  have pos : ∀ p ∈ candidates, 0 < p := fun p h => ((members p).mp h).2.pos
  change (complement (compositeStripe origin width candidates) (width + 1)).testBit i = true ↔ _
  rw [complement_spec _ (Nat.lt_succ_of_le hi), Bool.eq_false_iff]
  change (¬ (compositeStripe origin width candidates).testBit i = true) ↔ _
  rw [compositeStripe_spec hi pos]
  constructor
  · intro none
    by_contra notPrime
    let n := origin + i
    have n₂ : 2 ≤ n := begin.trans (Nat.le_add_right _ _)
    have basePrime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have baseSquare : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) notPrime
    have baseBound : n.minFac ≤ (origin + width).sqrt :=
      Nat.le_sqrt'.mpr (baseSquare.trans (Nat.add_le_add_left hi _))
    exact none ⟨n.minFac, (members n.minFac).mpr ⟨baseBound, basePrime⟩, Nat.minFac_dvd n⟩
  · intro prime ⟨p, hit, divis⟩
    obtain ⟨small, hprime⟩ := (members p).mp hit
    rcases prime.eq_one_or_self_of_dvd p divis with one | full
    · exact hprime.ne_one one
    · exact (small.trans_lt (separate.trans_le (Nat.le_add_right _ _))).ne full

/-- Sieve the full prime-power support of a segment from a checked basis only. -/
theorem segmentPowerMask_spec {origin width basis : ℕ} (begin : 2 ≤ origin)
    (separate : (origin + width).sqrt < origin)
    (cert : ∀ p ≤ (origin + width).sqrt, basis.testBit p = true ↔ p.Prime) :
    CorrectPowerMask origin width (powerMask origin width (segmentPrimeMask origin width basis) basis) :=
  correctPowerMask_of_primeViews (segmentPrimeMask_spec begin separate cert) cert

/-- A single checked prefix of 223,607 prime bits supplies the square-root basis
for every segment with right endpoint at most `5 * 10^10`. -/
theorem segmentPowerMask_earlyBand {origin width basis : ℕ} (begin : 2 ≤ origin)
    (separate : (origin + width).sqrt < origin) (endBound : origin + width ≤ 5 * 10^10)
    (basisChecked : bits % 2 ^ 223607 = basis) :
    CorrectPowerMask origin width (powerMask origin width (segmentPrimeMask origin width basis) basis) := by
  apply segmentPowerMask_spec begin separate
  intro p hp
  have root : (origin + width).sqrt < 223607 :=
    Nat.sqrt_lt'.mpr (endBound.trans_lt (by decide))
  have bit := hp.trans_lt root
  have full : p < limit := bit.trans (by decide)
  rw [← basisChecked]
  simpa only [Nat.testBit_mod_two_pow, bit, decide_true, Bool.true_and] using bits_spec full

end OppermannP2.ButheTransfer
