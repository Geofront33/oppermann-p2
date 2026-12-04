import OppermannP2.HalfTerminalQuadraticOfferMonotone
import OppermannP2.HalfTerminalQuadraticPackedBand

/-! Read every row of the initial score range from its common last eligible stage. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedHead

open LegendreP2.FiniteSieve

set_option Elab.async false

theorem eligible_iff {lo k level : ℕ} (lower : 29504 ≤ lo) (head : k ≤ 9236) :
    prefixEligible lo k 7440 level ↔ level ≤ k := by
  unfold prefixEligible
  omega

theorem address_room {lo k offset level : ℕ} (lower : 29504 ≤ lo) (head : k ≤ 9236)
    (small : offset ≤ 512) (earlier : level ≤ k) :
    feeAddress lo k offset ≤ terminalHigh ∧
      ((level-944:ℕ):ℤ) ≤ channelResidual (feeAddress lo k offset) 0 := by
  simp only [feeAddress,terminalHigh,channelResidual,Nat.cast_zero,mul_zero,add_zero]
  omega

/-- For a fixed score and offset, longer eligible prefixes can only improve the raw offer.
The same proof admits regular steps and compact steps in a single schedule. -/
theorem latest_offer_le {saved : ℕ → TerminalWords} {groups : ℕ → Group}
    {level weight : ℕ → ℕ} {initial compact : ℕ → Bool} {base : Table}
    {Q M lo k offset span first last : ℕ}
    (lower : 29504 ≤ lo) (head : k ≤ 9236) (small : offset ≤ 512)
    (order : first ≤ last) (stage : ∀ j, first ≤ j → j < last → (groups j).score ≤ k)
    (advance : ∀ j, first ≤ j → j < last → saved (j+1) =
      if compact j then (saved j).compactAdvance base (initial j) Q (level j) (weight j) (groups j)
      else (saved j).advance base (initial j) Q (level j) (weight j) M (groups j)) :
    rawOffer (saved last) (feeAddress lo k offset) span ≤
      rawOffer (saved first) (feeAddress lo k offset) span := by
  apply rawOffer_of_later_stage order
  intro j start stop
  obtain ⟨live,room⟩ := address_room lower head small (stage j start stop)
  rw [advance j start stop]
  split
  · exact (saved j).compactAdvance_rawOffer_le base (initial j) live room
  · exact (saved j).advance_rawOffer_le base (initial j) live room

/-- A fixed offset at a common stage reads one arithmetic progression of addresses. -/
theorem address_column (i : Fin 416) (k offset fee : ℕ) :
    let lo := 29504+4*i.val
    let query : ReadRequest := ⟨lo,lo+4,k,offset,fee⟩
    query.address=2373+k+offset+4*(415-i.val) ∧ query.span=4+offset := by
  have count := i.isLt
  simp only [ReadRequest.address, ReadRequest.span, feeAddress]
  omega

#print axioms eligible_iff
#print axioms latest_offer_le
#print axioms address_column

end OppermannP2.HalfTerminalQuadratic.CompressedHead
