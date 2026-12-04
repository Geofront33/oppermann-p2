import OppermannP2.HalfTerminalQuadraticPackedReadout

/-! A fixed physical address gives an affine fee comparison in the row trim. -/

namespace OppermannP2.HalfTerminalQuadratic

def AddressFee (words : TerminalWords) (trim address score fee y : ℕ) : Prop :=
  words.marks 0 address true + ((address : ℤ) + trim - 33537 - score) * words.hard.pos address ≤
    (y : ℤ) * ((fee : ℤ) - words.hard.pos address)

theorem addressFee_iff_rawOffer {words : TerminalWords} {trim address score fee lo hi : ℕ}
    (loFits : lo ≤ 33536) (ordered : lo ≤ hi) (trimFits : trim ≤ hi)
    (reachable : feeAddress lo score 0 ≤ address) :
    AddressFee words trim address score fee (hi - trim) ↔
      rawOffer words address (hi - lo + (address - feeAddress lo score 0)) ≤
        (((hi - trim) * fee : ℕ) : ℤ) := by
  have span : ((hi - lo + (address - feeAddress lo score 0) : ℕ) : ℤ) =
      ((hi - trim : ℕ) : ℤ) + ((address : ℤ) + trim - 33537 - score) := by
    push_cast [Nat.cast_sub ordered, Nat.cast_sub reachable, Nat.cast_sub trimFits]
    unfold feeAddress
    push_cast [Nat.cast_sub loFits]
    ring
  rw [rawOffer, span, Nat.cast_mul]
  unfold AddressFee
  constructor <;> intro bound <;> linarith only [bound]

theorem AddressFee.of_left {words : TerminalWords} {trim address score fee lower y : ℕ}
    (order : lower ≤ y) (slope : words.hard.pos address ≤ (fee : ℤ))
    (checked : AddressFee words trim address score fee lower) :
    AddressFee words trim address score fee y :=
  checked.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr order) (sub_nonneg.mpr slope))

theorem AddressFee.of_right {words : TerminalWords} {trim address score fee y upper : ℕ}
    (order : y ≤ upper) (slope : (fee : ℤ) ≤ words.hard.pos address)
    (checked : AddressFee words trim address score fee upper) :
    AddressFee words trim address score fee y :=
  checked.trans (mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr order) (sub_nonpos.mpr slope))

theorem AddressFee.of_endpoints {words : TerminalWords} {trim address score fee lower y upper : ℕ}
    (lo : lower ≤ y) (hi : y ≤ upper)
    (left : AddressFee words trim address score fee lower)
    (right : AddressFee words trim address score fee upper) :
    AddressFee words trim address score fee y := by
  rcases le_total (words.hard.pos address) (fee : ℤ) with increasing | decreasing
  · exact left.of_left lo increasing
  · exact right.of_right hi decreasing

#print axioms addressFee_iff_rawOffer
#print axioms AddressFee.of_endpoints

end OppermannP2.HalfTerminalQuadratic
