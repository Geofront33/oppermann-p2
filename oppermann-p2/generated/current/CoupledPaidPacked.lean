import CoupledRows
import WordKernel

/-! Check a vector of physical offers with the same integer inequality
used for a single prime address. The fee vector also enters the prime-mass
receipt. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open Joint.Packed (view plainMul)
open HalfTerminalQuadratic Shared CoupledSingleton Route

def payment (length normalizer fee mark hard : ℕ) (drift : List ℕ) : Option Bool := do
  let cache := make length
  let correction ← linear cache ⟨hard,0⟩ ⟨drift,[]⟩
  let offered ← cache.signedAdd mark correction
  let weighted ← plainMul length fee normalizer
  let paid ← cache.offset weighted 0
  let smaller ← cache.minimum offered paid
  return decide (smaller=offered)

theorem payment_sound {length normalizer fee mark hard i : ℕ} {drift : List ℕ}
    (accepted : payment length normalizer fee mark hard drift = some true) (hi : i<length) :
    view mark i + (digit hard i:ℤ)*(planeCoeff drift i:ℤ) ≤
      ((normalizer*digit fee i:ℕ):ℤ) := by
  simp only [payment, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, decide_eq_true_eq] at accepted
  obtain ⟨correction, corrected, offered, offeredEq, weighted, paidMul, paid, paidEq, smaller, picked, same⟩ := accepted
  subst smaller
  have paymentRead : view paid i = ((normalizer*digit fee i:ℕ):ℤ) := by
    rw [offset_eq] at paidEq
    rw [Joint.Packed.offset_get paidEq hi, Joint.Packed.plainMul_get paidMul]
    rw [show digit 0 i=0 by simp [digit], Int.natCast_zero, sub_zero, Nat.mul_comm (digit fee i) normalizer]
  have correctionRead : view correction i = (digit hard i:ℤ)*(planeCoeff drift i:ℤ) := by
    have scalar := linear_view_success corrected hi
    simpa only [planeCoeff, Nat.mul_zero, Int.ofNat_zero, sub_zero, Int.natCast_mul] using scalar
  have pick := minimum_view picked hi
  have ordered : view offered i ≤ view paid i := pick.le.trans (min_le_right _ _)
  rw [paymentRead, signedAdd_view offeredEq hi, correctionRead] at ordered
  exact ordered

theorem paid_word {b : Budget} {f : Frame} {stage k i length fee mark hard : ℕ}
    {drift : List ℕ} (live : i<length)
    (accepted : payment length (b.hi-400) fee mark hard drift = some true)
    (ordinary : (digit hard i:ℤ) = f.hard.pos (physicalAddress b k))
    (marked : view mark i = if stage=0 then 0 else f.mark.pos (round32 (physicalAddress b k)))
    (shift : (planeCoeff drift i:ℤ) = if stage=0 then ((b.hi-400:ℕ):ℤ)-k else
      ((b.hi-b.lo+(round32 (physicalAddress b k)-physicalAddress b k):ℕ):ℤ)) :
    rawOffer b f stage k ≤ (((b.hi-400)*digit fee i:ℕ):ℤ) := by
  have sound := payment_sound accepted live
  rw [ordinary, marked, shift] at sound
  by_cases initial : stage=0
  · simpa only [Route.rawOffer, ite_eq_left initial, zero_add, mul_comm] using sound
  · simpa only [Route.rawOffer, ite_eq_right initial, mul_comm] using sound

#print axioms payment_sound
#print axioms paid_word

structure OfferColumns where
  mark : ℕ
  hard : ℕ
  drift : List ℕ

def OfferColumns.offer (length : ℕ) (words : OfferColumns) : Option ℕ := do
  let cache := make length
  let correction ← linear cache ⟨words.hard,0⟩ ⟨words.drift,[]⟩
  cache.signedAdd words.mark correction

def OfferColumns.atLane (words : OfferColumns) (i : ℕ) : ℤ :=
  view words.mark i + (digit words.hard i:ℤ)*(planeCoeff words.drift i:ℤ)

theorem OfferColumns.offer_read {length i word : ℕ} {columns : OfferColumns}
    (checked : columns.offer length = some word) (live : i<length) : view word i = columns.atLane i := by
  simp only [OfferColumns.offer, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨correction, computed, accepted⟩ := checked
  rw [signedAdd_view accepted live, OfferColumns.atLane]
  congr 1
  have sound := linear_view_success computed live
  simpa only [planeCoeff, Nat.mul_zero, Int.ofNat_zero, sub_zero, Int.natCast_mul] using sound

/-- Every score may use either the seed or the stopped prefix. The kernel
compares both vectors at once, with no table of the winning choices. -/
def eitherPayment (length normalizer fee : ℕ) (seed stopped : OfferColumns) : Option Bool := do
  let cache := make length
  let fromSeed ← seed.offer length
  let fromStopped ← stopped.offer length
  let offered ← cache.minimum fromSeed fromStopped
  let weighted ← plainMul length fee normalizer
  let paid ← cache.offset weighted 0
  let smaller ← cache.minimum offered paid
  return decide (smaller=offered)

theorem eitherPayment_sound {length normalizer fee i : ℕ} {seed stopped : OfferColumns}
    (accepted : eitherPayment length normalizer fee seed stopped = some true) (live : i<length) :
    min (seed.atLane i) (stopped.atLane i) ≤ ((normalizer*digit fee i:ℕ):ℤ) := by
  simp only [eitherPayment, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, decide_eq_true_eq] at accepted
  obtain ⟨a, ha, b, hb, offered, ho, weighted, hp, paid, hpaid, smaller, pick, same⟩ := accepted
  subst smaller
  have paymentRead : view paid i = ((normalizer*digit fee i:ℕ):ℤ) := by
    rw [offset_eq] at hpaid
    rw [Joint.Packed.offset_get hpaid live, Joint.Packed.plainMul_get hp]
    rw [show digit 0 i=0 by simp [digit], Int.natCast_zero, sub_zero, Nat.mul_comm (digit fee i) normalizer]
  have ordered : view offered i ≤ view paid i := (minimum_view pick live).le.trans (min_le_right _ _)
  rw [minimum_view ho live, seed.offer_read ha live, stopped.offer_read hb live, paymentRead] at ordered
  exact ordered

#print axioms eitherPayment_sound

end OppermannP2.CoupledLattice.Packed
