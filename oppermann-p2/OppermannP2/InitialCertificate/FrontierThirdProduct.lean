import OppermannP2.InitialCertificate.FrontierSegmentProduct
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.InitialCertificate.SegmentPrimes

open LegendreP2.CompletePrimes LegendreP2.FiniteCheck LegendreP2.Initial
open OppermannP2.InitialCertificate.Primorial (product product_members)
open private factorProduct_dvd checkSegmentProduct from OppermannP2.InitialCertificate.FrontierSegmentProduct

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 9000000
set_option compiler.relaxedMetaCheck true

private theorem shiftedPrime {origin i : ℕ} (hi : i < limit)
    (lower : 2 + 2 ^ 12 ≤ origin) (upper : origin + limit ≤ 4096 ^ 2) :
    (complement (segment origin 2 12) limit).testBit i = true ↔ (origin + i).Prime := by
  have hr : (origin + i).sqrt < 4096 := Nat.sqrt_lt'.mpr ((Nat.add_lt_add_left hi _).trans_le upper)
  have comp : ¬((segment origin 2 12).testBit i = true) ↔ (origin + i).Prime := by
    rw [segment_spec _ _ _ hi]
    constructor
    · intro h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hlo hdiv
      have pr : d.minFac.Prime := Nat.minFac_prime (by omega)
      have dp : d.minFac ≤ d := Nat.minFac_le (by omega)
      exact h ⟨d.minFac, pr.two_le, dp.trans_lt (hlo.trans_lt (hr.trans (by decide))), pr,
        (Nat.minFac_dvd d).trans hdiv⟩
    · rintro h ⟨p, _, hq, pr, div⟩
      obtain eq | eq := (Nat.dvd_prime h).mp div
      · exact pr.ne_one eq
      · omega
  unfold complement
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    hi, decide_true, Bool.true_and, Bool.xor_true, Bool.not_eq_true']
  simpa only [Bool.eq_false_iff] using comp

private def thirdOrigin : ℕ := 2 * limit
private def thirdSieve : ℕ := complement (segment thirdOrigin 2 12) limit

open Lean Elab Term in
elab "thirdSieveBits%" : term => pure (LegendreP2.ProofNumeral.encode thirdSieve)

def thirdBitmap : ℕ := thirdSieveBits%

private theorem thirdBitmap_checked : thirdSieve = thirdBitmap := by decide +kernel

private theorem thirdBitmap_spec {i : ℕ} (hi : i < limit) :
    thirdBitmap.testBit i = true ↔ (thirdOrigin + i).Prime :=
  thirdBitmap_checked ▸ shiftedPrime (origin := thirdOrigin) hi (by decide) (by decide)

open Lean Elab Command in
elab "certifyThirdProduct%" : command => liftTermElabM do
  let _ ← checkSegmentProduct 22 thirdOrigin thirdBitmap

certifyThirdProduct%

open Lean Elab Term in
elab "thirdProductValue%" : term =>
  return mkConst (Name.str (Name.str ``product "checkedSegment") s!"k22a{thirdOrigin}" ++ `value)

open Lean Elab Term in
elab "thirdProductIdentity%" : term =>
  return mkConst (Name.str (Name.str ``product "checkedSegment") s!"k22a{thirdOrigin}")

noncomputable def thirdFactorProduct : ℕ := factorProduct * thirdProductValue%

private theorem thirdFactorProduct_dvd {p : ℕ} (hp : p.Prime) (hlt : p < 3 * limit) :
    p ∣ thirdFactorProduct := by
  unfold thirdFactorProduct
  by_cases h : p < thirdOrigin
  · exact dvd_mul_of_dvd_left (factorProduct_dvd hp (show p < 2 ^ 23 from h)) _
  · apply dvd_mul_of_dvd_right _ _
    have identity : product 22 thirdOrigin thirdBitmap = thirdProductValue% := thirdProductIdentity%
    rw [← identity, product_members]
    apply List.dvd_prod
    have hlo : thirdOrigin ≤ p := Nat.le_of_not_gt h
    have hi : p < thirdOrigin + 2 ^ 22 := hlt
    have sub : p - thirdOrigin < limit := by unfold thirdOrigin limit at hi ⊢; omega
    have bit := (thirdBitmap_spec sub).mpr (by simpa only [Nat.add_sub_of_le hlo, Nat.add_comm] using hp)
    exact (mem_members ..).mpr ⟨hlo, hi, bit⟩

/-- Verification using all prime divisors below three segments of length 2^22. -/
theorem verify_window_third (lo hi gap : ℕ) (tree : GapTree) (inverse : ℕ)
    (hg : 2 ≤ gap) (lim : (hi + gap).sqrt < 3 * limit) (valid : tree.covers gap lo hi = true)
    (coprime : (thirdFactorProduct * inverse) % tree.product gap lo = 1) : PrimeWindow lo hi gap := by
  intro t hlo hhi
  by_cases hzero : t = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  obtain ⟨q, hqlo, hqhi, hqdiv⟩ := tree.sound (by omega) lo hi valid t hlo hhi
  refine ⟨q, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hqlo, hqhi⟩
  intro d hd hdlim hdq
  have hdp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hds : d.minFac < 3 * limit := (Nat.minFac_le (by omega)).trans_lt
    (hdlim.trans_lt ((Nat.sqrt_le_sqrt (by omega : q ≤ hi + gap)).trans_lt lim))
  have hprod := thirdFactorProduct_dvd hdp hds
  have hanchors := (Nat.minFac_dvd d).trans (hdq.trans hqdiv)
  have hone := (Nat.dvd_mod_iff hanchors).mpr (dvd_mul_of_dvd_left hprod inverse)
  rw [coprime] at hone
  exact hdp.not_dvd_one hone

end OppermannP2.InitialCertificate.SegmentPrimes
