import OppermannP2.HalfTerminalQuadraticExactRead

/-! Share one stage and one raw integer offer across all requesting score rows. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset

set_option Elab.async false

def rawOffer (words : TerminalWords) (address span : ℕ) : ℤ :=
  words.marks 0 address true+(span:ℤ)*words.hard.pos address

theorem rawOffer_add_span (words : TerminalWords) (address span extra : ℕ) :
    rawOffer words address (span+extra) = rawOffer words address span+(extra:ℤ)*words.hard.pos address := by
  simp only [rawOffer,Nat.cast_add,add_mul,add_assoc]

structure ReadRequest where
  lo : ℕ
  hi : ℕ
  score : ℕ
  offset : ℕ
  fee : ℕ
  deriving DecidableEq

def ReadRequest.address (r : ReadRequest) : ℕ := feeAddress r.lo r.score r.offset

def ReadRequest.span (r : ReadRequest) : ℕ := r.hi-r.lo+r.offset

def ReadRequest.cap (r : ReadRequest) : ℕ := (r.hi-472)*r.fee

theorem ReadRequest.rounded_le_iff (words : TerminalWords) (r : ReadRequest) (room : 472<r.hi) :
    roundedOffer words r.lo r.hi r.score r.offset≤r.fee ↔
      (rawOffer words r.address r.span).toNat≤r.cap := by
  change (rawOffer words r.address r.span).toNat ⌈/⌉ (r.hi-472)≤r.fee ↔ _
  rw [ceilDiv_le_iff_le_mul (by omega : 0<r.hi-472)]
  rfl

theorem ReadRequest.rounded_le_of_raw (words : TerminalWords) (r : ReadRequest) (room : 472<r.hi)
    (raw : rawOffer words r.address r.span ≤ (r.cap:ℤ)) :
    roundedOffer words r.lo r.hi r.score r.offset ≤ r.fee :=
  (r.rounded_le_iff words room).2 (Int.toNat_le_toNat raw)

theorem grouped_offer_iff (words : TerminalWords) (address span : ℕ) (requests : Finset ReadRequest)
    (present : requests.Nonempty) (room : ∀ r∈requests,472<r.hi)
    (same : ∀ r∈requests,r.address=address ∧ r.span=span) :
    (∀ r∈requests,roundedOffer words r.lo r.hi r.score r.offset≤r.fee) ↔
      rawOffer words address span≤((requests.inf' present ReadRequest.cap:ℕ):ℤ) := by
  have capRelation {r : ReadRequest} (included : r∈requests) :
      roundedOffer words r.lo r.hi r.score r.offset≤r.fee ↔
        (rawOffer words address span).toNat≤r.cap := by
    have geometry := same r included
    rw [r.rounded_le_iff words (room r included),geometry.1,geometry.2]
  constructor
  · intro quoted
    have all : ∀ r∈requests,(rawOffer words address span).toNat≤r.cap :=
      fun r hr => (capRelation hr).1 (quoted r hr)
    have bound := (Finset.le_inf'_iff present ReadRequest.cap).2 all
    omega
  · intro bound r hr
    have natural : (rawOffer words address span).toNat≤requests.inf' present ReadRequest.cap := by omega
    exact (capRelation hr).2 ((Finset.le_inf'_iff present ReadRequest.cap).1 natural r hr)

#print axioms grouped_offer_iff
#print axioms rawOffer_add_span
#print axioms ReadRequest.rounded_le_of_raw

end OppermannP2.HalfTerminalQuadratic
