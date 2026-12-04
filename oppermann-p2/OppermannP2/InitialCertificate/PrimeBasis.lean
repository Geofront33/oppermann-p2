import OppermannP2.InitialCertificate.FrontierSegmentProduct
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.InitialCertificate.SegmentPrimes

open LegendreP2.CompletePrimes LegendreP2.FiniteCheck LegendreP2.Initial
open OppermannP2.InitialCertificate.Primorial (product product_members)
open private checkSegmentProduct from OppermannP2.InitialCertificate.FrontierSegmentProduct

/-- The bitmap for a segment of length 2^22, sifted by primes below `2 + 2^k`. -/
def basisSieve (origin k : ℕ) := complement (segment origin 2 k) limit

theorem basisSieve_prime {origin k i : ℕ} (hi : i < limit)
    (lower : 2 + 2 ^ k ≤ origin) (upper : origin + limit ≤ (2 ^ k) ^ 2) :
    (basisSieve origin k).testBit i = true ↔ (origin + i).Prime := by
  have hr : (origin + i).sqrt < 2 ^ k := Nat.sqrt_lt'.mpr ((Nat.add_lt_add_left hi _).trans_le upper)
  have comp : ¬((segment origin 2 k).testBit i = true) ↔ (origin + i).Prime := by
    rw [segment_spec _ _ _ hi]
    constructor
    · intro h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hlo hdiv
      have pr : d.minFac.Prime := Nat.minFac_prime (by omega)
      have dp : d.minFac ≤ d := Nat.minFac_le (by omega)
      have below : d.minFac < 2 ^ k := dp.trans_lt (hlo.trans_lt hr)
      exact h ⟨d.minFac, pr.two_le, by omega, pr, (Nat.minFac_dvd d).trans hdiv⟩
    · rintro h ⟨p, _, hq, pr, div⟩
      obtain eq | eq := (Nat.dvd_prime h).mp div
      · exact pr.ne_one eq
      · omega
  unfold basisSieve complement
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hi, decide_true, Bool.true_and, Bool.xor_true, Bool.not_eq_true']
  simpa only [Bool.eq_false_iff] using comp

/-- Extend a checked divisor basis by a new, adjacent segment. -/
theorem extend_basis {origin bitmap prior next : ℕ}
    (lower : ∀ p, p.Prime → p < origin → p ∣ prior)
    (flags : ∀ i < limit, bitmap.testBit i = true ↔ (origin + i).Prime)
    (computed : product 22 origin bitmap = next) {p : ℕ} (hp : p.Prime) (hlt : p < origin + limit) :
    p ∣ prior * next := by
  by_cases h : p < origin
  · exact dvd_mul_of_dvd_left (lower p hp h) _
  · apply dvd_mul_of_dvd_right _ _
    rw [← computed, product_members]
    apply List.dvd_prod
    have hlo : origin ≤ p := Nat.le_of_not_gt h
    have sub : p - origin < limit := by omega
    have bit := (flags _ sub).mpr (by simpa only [Nat.add_sub_of_le hlo, Nat.add_comm] using hp)
    exact (mem_members ..).mpr ⟨hlo, hlt, bit⟩

/-- A checked modular inverse excludes every possible small prime divisor of an anchor. -/
theorem window_from_basis (lo hi gap cutoff basis : ℕ) (tree : GapTree) (inverse : ℕ)
    (divides : ∀ p, p.Prime → p < cutoff → p ∣ basis) (hg : 2 ≤ gap)
    (lim : (hi + gap).sqrt < cutoff) (valid : tree.covers gap lo hi = true)
    (coprime : (basis * inverse) % tree.product gap lo = 1) : PrimeWindow lo hi gap := by
  intro t hlo hhi
  by_cases hzero : t = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  obtain ⟨q, hqlo, hqhi, hqdiv⟩ := tree.sound (by omega) lo hi valid t hlo hhi
  refine ⟨q, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hqlo, hqhi⟩
  intro d hd hdlim hdq
  have hdp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hds : d.minFac < cutoff := (Nat.minFac_le (by omega)).trans_lt
    (hdlim.trans_lt ((Nat.sqrt_le_sqrt (by omega : q ≤ hi + gap)).trans_lt lim))
  have hprod := divides d.minFac hdp hds
  have hanchors := (Nat.minFac_dvd d).trans (hdq.trans hqdiv)
  have hone := (Nat.dvd_mod_iff hanchors).mpr (dvd_mul_of_dvd_left hprod inverse)
  rw [coprime] at hone
  exact hdp.not_dvd_one hone

set_option compiler.relaxedMetaCheck true

open Lean Elab Term in
elab "basisBits% " origin:num k:num : term =>
  pure (LegendreP2.ProofNumeral.encode (basisSieve origin.getNat k.getNat))

open Lean Elab Command in
elab "checkBasisSegment% " origin:num k:num : command => liftTermElabM do
  let _ ← checkSegmentProduct 22 origin.getNat (basisSieve origin.getNat k.getNat)

open Lean Elab Term in
elab "basisProductValue% " origin:num : term =>
  pure (mkConst (Name.str (Name.str ``product "checkedSegment") s!"k22a{origin.getNat}" ++ `value))

open Lean Elab Term in
elab "basisProductIdentity% " origin:num : term =>
  pure (mkConst (Name.str (Name.str ``product "checkedSegment") s!"k22a{origin.getNat}"))

end OppermannP2.InitialCertificate.SegmentPrimes
