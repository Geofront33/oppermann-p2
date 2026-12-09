import CoupledFeePage

/-! The shared signed offer is a function of the row span and physical
address. The row height and fee are needed only for the final comparison. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open Joint.Packed (view plainMul)
open HalfTerminalQuadratic Shared CoupledSingleton Route
open HalfTerminalQuadratic.SharpPacket (Prices)

def addressOffer (span stage : ℕ) (state : Frame) (s : ℕ) : ℤ :=
  if stage=0 then ((33138:ℤ)+span-s)*state.hard.pos s
  else state.mark.pos (round32 s) + ((span+(round32 s-s):ℕ):ℤ)*state.hard.pos s

theorem seedDrift_eq_address {b : Budget} (geometry : RowGeometry b) (k : ℕ) :
    ((b.hi-400:ℕ):ℤ)-k =
      (33138:ℤ)+(b.hi-b.lo:ℕ)-physicalAddress b k := by
  have order := geometry.2.1
  have lower := geometry.1
  have upper := geometry.2.2.2
  have live : 400≤b.hi := by omega
  have first : 1≤b.lo := by omega
  have fits : b.lo-1≤33536 := by omega
  unfold physicalAddress feeAddress
  push_cast [Nat.cast_sub order, Nat.cast_sub live, Nat.cast_sub fits, Nat.cast_sub first]
  ring

theorem seedDrift_nat_eq_address {b : Budget} (geometry : RowGeometry b) {k : ℕ}
    (live : k < b.hi-400) :
    33138+(b.hi-b.lo)-physicalAddress b k = b.hi-400-k := by
  have drift := seedDrift_eq_address geometry k
  omega

theorem rawOffer_eq_addressOffer {b : Budget} (geometry : RowGeometry b)
    (state : Frame) (stage k : ℕ) :
    Route.rawOffer b state stage k = addressOffer (b.hi-b.lo) stage state (physicalAddress b k) := by
  by_cases initial : stage=0
  · simp only [Route.rawOffer, addressOffer, ite_eq_left initial, seedDrift_eq_address geometry]
  · simp only [Route.rawOffer, addressOffer, ite_eq_right initial]

theorem rawOffer_eq_of_span_address {b c : Budget} (left : RowGeometry b)
    (right : RowGeometry c) (state : Frame) {stage k t : ℕ}
    (sameSpan : b.hi-b.lo = c.hi-c.lo) (sameAddress : physicalAddress b k = physicalAddress c t) :
    Route.rawOffer b state stage k = Route.rawOffer c state stage t := by
  rw [rawOffer_eq_addressOffer left, rawOffer_eq_addressOffer right, sameSpan, sameAddress]

/-- At stage zero the second candidate reads the seed as well. -/
def addressNumerator (span stage : ℕ) (seed stopped : Frame) (s : ℕ) : ℤ :=
  min (addressOffer span 0 seed s)
    (addressOffer span stage (if stage=0 then seed else stopped) s)

@[simp] theorem addressNumerator_zero (span : ℕ) (seed stopped : Frame) (s : ℕ) :
    addressNumerator span 0 seed stopped s = addressOffer span 0 seed s := by
  simp [addressNumerator]

theorem min_rawOffer_eq_addressNumerator {b : Budget} (geometry : RowGeometry b)
    (seed stopped : Frame) (stage k : ℕ) :
    min (Route.rawOffer b seed 0 k) (Route.rawOffer b (if stage=0 then seed else stopped) stage k) =
      addressNumerator (b.hi-b.lo) stage seed stopped (physicalAddress b k) := by
  simp only [addressNumerator, rawOffer_eq_addressOffer geometry]

/-- Materialize the signed numerator once, independently of the fee. -/
def packedNumerator (length : ℕ) (seed stopped : OfferColumns) : Option ℕ := do
  let fromSeed ← seed.offer length
  let fromStopped ← stopped.offer length
  (make length).minimum fromSeed fromStopped

theorem packedNumerator_read {length i numerator : ℕ} {seed stopped : OfferColumns}
    (checked : packedNumerator length seed stopped = some numerator) (live : i<length) :
    view numerator i = min (seed.atLane i) (stopped.atLane i) := by
  simp only [packedNumerator, bind, Option.bind_eq_some_iff] at checked
  obtain ⟨a, ha, b, hb, picked⟩ := checked
  rw [minimum_view picked live, seed.offer_read ha live, stopped.offer_read hb live]

/-- Check the same signed numerator against a row's packed normalized fee. -/
def numeratorPayment (length normalizer fee numerator : ℕ) : Option Bool := do
  let cache := make length
  let weighted ← plainMul length fee normalizer
  let paid ← cache.offset weighted 0
  let smaller ← cache.minimum numerator paid
  return decide (smaller=numerator)

theorem numeratorPayment_sound {length normalizer fee numerator i : ℕ}
    (accepted : numeratorPayment length normalizer fee numerator = some true) (live : i<length) :
    view numerator i ≤ ((normalizer*digit fee i:ℕ):ℤ) := by
  simp only [numeratorPayment, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    decide_eq_true_eq] at accepted
  obtain ⟨weighted, mulEq, paid, paidEq, smaller, pick, same⟩ := accepted
  subst smaller
  have paymentRead : view paid i = ((normalizer*digit fee i:ℕ):ℤ) := by
    rw [offset_eq] at paidEq
    rw [Joint.Packed.offset_get paidEq live, Joint.Packed.plainMul_get mulEq]
    rw [show digit 0 i=0 by simp [digit], Int.natCast_zero, sub_zero,
      Nat.mul_comm (digit fee i) normalizer]
  exact (minimum_view pick live).le.trans ((min_le_right _ _).trans_eq paymentRead)

theorem numeratorPayment_feePage {tape : Prices} {start length height numerator i : ℕ}
    (accepted : numeratorPayment length height (feePage tape start length) numerator = some true)
    (first : 1792 ≤ start) (fits : length ≤ 128) (live : i < length) (before : start+i < height) :
    view numerator i ≤ ((height*tape.fee height (start+i):ℕ):ℤ) := by
  simpa only [feePage_digit first fits live before] using numeratorPayment_sound accepted live

theorem rawOffers_paid_of_numeratorFeePage {b : Budget} {tape : Prices}
    {seed stopped : Frame} {start length numerator stage i : ℕ}
    (geometry : RowGeometry b)
    (accepted : numeratorPayment length (b.hi-400) (feePage tape start length) numerator = some true)
    (first : 1792 ≤ start) (fits : length ≤ 128) (live : i < length) (before : start+i < b.hi-400)
    (read : view numerator i = addressNumerator (b.hi-b.lo) stage seed stopped
      (physicalAddress b (start+i))) :
    min (Route.rawOffer b seed 0 (start+i))
      (Route.rawOffer b (if stage=0 then seed else stopped) stage (start+i)) ≤
        (((b.hi-400)*tape.fee (b.hi-400) (start+i):ℕ):ℤ) := by
  rw [min_rawOffer_eq_addressNumerator geometry, ←read]
  exact numeratorPayment_feePage accepted first fits live before

#print axioms min_rawOffer_eq_addressNumerator
#print axioms packedNumerator_read
#print axioms rawOffers_paid_of_numeratorFeePage

end OppermannP2.CoupledLattice.Packed
