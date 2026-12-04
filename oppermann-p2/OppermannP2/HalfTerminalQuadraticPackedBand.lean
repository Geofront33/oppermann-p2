import OppermannP2.HalfTerminalQuadraticPackedReadout

/-! Translate raw offers between score rows of the same width. -/

namespace OppermannP2.HalfTerminalQuadratic

set_option Elab.async false

theorem ReadRequest.address_sub_span (r : ReadRequest) (fit : r.lo ≤ 33536) (order : r.lo ≤ r.hi) :
    (r.address:ℤ)-r.span = 33537+(r.score:ℤ)-r.hi := by
  unfold ReadRequest.address feeAddress ReadRequest.span
  push_cast [Nat.cast_sub fit,Nat.cast_sub order]
  ring

theorem ReadRequest.relative_geometry {first second : ReadRequest}
    (firstFit : first.lo ≤ 33536) (secondFit : second.lo ≤ 33536)
    (relative : (first.score:ℤ)-first.lo=(second.score:ℤ)-second.lo)
    (width : first.hi-first.lo=second.hi-second.lo) (offset : first.offset=second.offset) :
    first.address=second.address ∧ first.span=second.span := by
  constructor
  · unfold ReadRequest.address feeAddress
    omega
  · simp only [ReadRequest.span,width,offset]

theorem ReadRequest.raw_of_relative {words : TerminalWords} {first second : ReadRequest}
    (firstFit : first.lo ≤ 33536) (secondFit : second.lo ≤ 33536)
    (relative : (first.score:ℤ)-first.lo=(second.score:ℤ)-second.lo)
    (width : first.hi-first.lo=second.hi-second.lo) (offset : first.offset=second.offset) :
    rawOffer words first.address first.span=rawOffer words second.address second.span := by
  obtain ⟨address,span⟩ := relative_geometry firstFit secondFit relative width offset
  rw [address,span]

theorem ReadRequest.relative_of_geometry {first second : ReadRequest}
    (firstFit : first.lo ≤ 33536) (secondFit : second.lo ≤ 33536)
    (firstOrder : first.lo ≤ first.hi) (secondOrder : second.lo ≤ second.hi)
    (width : first.hi-first.lo=second.hi-second.lo)
    (address : first.address=second.address) (span : first.span=second.span) :
    (first.score:ℤ)-first.lo=(second.score:ℤ)-second.lo := by
  have firstAddress := first.address_sub_span firstFit firstOrder
  have secondAddress := second.address_sub_span secondFit secondOrder
  omega

theorem round_min_raw (a b : ℤ) {denom : ℕ} (positive : 0<denom) :
    (min a b).toNat ⌈/⌉ denom = min (a.toNat ⌈/⌉ denom) (b.toNat ⌈/⌉ denom) := by
  have roundMono : Monotone (fun value : ℤ => value.toNat ⌈/⌉ denom) := by
    intro x y order
    apply (ceilDiv_le_iff_le_mul positive).2
    exact (Int.toNat_le_toNat order).trans ((ceilDiv_le_iff_le_mul positive).1 le_rfl)
  rcases le_total a b with order | order
  · rw [min_eq_left order,min_eq_left (roundMono order)]
  · rw [min_eq_right order,min_eq_right (roundMono order)]

def prefixEligible (lo score slack level : ℕ) : Prop :=
  level ≤ score ∧ score+3*level ≤ lo+slack

theorem prefixEligible_iff_relative {lo score slack level : ℕ} (room : lo+slack ≤ 4*score) :
    prefixEligible lo score slack level ↔ ((score:ℤ)-lo)+3*level ≤ slack := by
  unfold prefixEligible
  omega

/-- After the last stage score, the same relative bin has the same
eligible stages wherever it is read. -/
theorem cutoff_tail_eligible {first second a b slack level cutoff : ℕ}
    (bounded : level ≤ cutoff) (left : cutoff ≤ a) (right : cutoff ≤ b)
    (same : (a:ℤ)-first=(b:ℤ)-second) :
    prefixEligible first a slack level ↔ prefixEligible second b slack level := by
  unfold prefixEligible
  omega

/-- All width-four rows starting at 29504 or later share these final relative bins. -/
theorem common_tail_bin {lo score slack : ℕ} (loFloor : 29504 ≤ lo) (slackCap : slack ≤ 7440)
    (lower : (-20268:ℤ) ≤ (score:ℤ)-lo) (upper : (score:ℤ)-lo ≤ -469) :
    lo+slack ≤ 4*score ∧ 1600 ≤ score ∧ score < lo+4-472 := by
  omega

theorem common_tail_eligible {first second a b slack level : ℕ}
    (left : 29504 ≤ first) (right : 29504 ≤ second) (slackCap : slack ≤ 7440)
    (same : (a:ℤ)-first=(b:ℤ)-second)
    (lower : (-20268:ℤ) ≤ (a:ℤ)-first) (upper : (a:ℤ)-first ≤ -469) :
    prefixEligible first a slack level ↔ prefixEligible second b slack level := by
  have firstRoom := (common_tail_bin left slackCap lower upper).1
  have secondRoom :=
    (common_tail_bin right slackCap (same ▸ lower) (same ▸ upper)).1
  rw [prefixEligible_iff_relative firstRoom,prefixEligible_iff_relative secondRoom,same]

#print axioms ReadRequest.raw_of_relative
#print axioms ReadRequest.relative_of_geometry
#print axioms round_min_raw
#print axioms common_tail_eligible
#print axioms cutoff_tail_eligible

end OppermannP2.HalfTerminalQuadratic
