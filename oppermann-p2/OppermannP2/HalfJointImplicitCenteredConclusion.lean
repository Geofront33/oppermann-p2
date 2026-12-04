import OppermannP2.HalfJointImplicitBandCentered

/-! Transport the checked arithmetic debit without reducing its full sum. -/

namespace OppermannP2.HalfTerminalFive

open HalfTerminalQuadratic (lowWord middleWord centeredSuffix)

theorem centeredDebitFrom_of_components {Z Y length marked : ℕ} {fees : ℕ → ℕ}
    (same : Y-3200=length)
    (computed : lowWord (fun k=>if k<Z then 0 else fees k) + middleWord fees +
      centeredSuffix length fees = marked) :
    centeredDebitFrom Z Y fees = marked := by
  unfold centeredDebitFrom
  rw [same]
  exact computed

#print axioms centeredDebitFrom_of_components

end OppermannP2.HalfTerminalFive

