import FiveObservedThrough2428
import ObservedAt2428

/-! The actual five-column state and its checked limits through the last stage
used by any original row. Every row can reuse this single physical proof. -/

namespace OppermannP2.HalfTerminalFive.VerifiedHorizon

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 200000000

noncomputable def limits : ℕ → Limits :=
  splitLimits 2428 FiveObservedThrough2428.limits (fun _ => FivePackedReplay.ObservedAt2428.caps)

private theorem large {n i : ℕ} (live : i<442)
    (band : InFiniteScore (rowLeft i) (rowRight i) n) : 2^60≤n := by
  by_contra! small
  have bound := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
  rw [←pow_mul] at bound
  have first : 60*128<rowLeft i := (by decide : 60*128<25984).trans_le (row_shape live).1
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) first)) (band.1.trans bound)

theorem observed {n A i : ℕ} (live : i<442)
    (band : InFiniteScore (rowLeft i) (rowRight i) n) :
    ObservedBlock n A (rowLeft i) limits 0 (WitnessMap.horizon+1) := by
  have fit : rowLeft i≤33536 := (row_shape live).2.1.trans ((row_shape live).2.2.1.trans (by decide))
  exact ObservedSegment.through_last_with_caps FiveObservedThrough2428.segment
    FivePackedReplay.Through8.seed (large live band) fit band FivePackedReplay.ObservedAt2428.checked

theorem holdsAt_of_checked_costs {n : ℕ} (band : InFiniteScore 25984 29504 n)
    (fee stage : ℕ → ℕ → ℕ)
    (receipts : ∀ i, i<442 → checkRowThrough (rowLeft i) (rowRight i) WitnessMap.horizon
      (fee i) (stage i) limits=true)
    (debit : ∀ i, i<442 → centeredDebit (rowRight i-416) (fee i) ≤ centeredRowCost i) : HoldsAt n :=
  holdsAt_of_checked_rows_through band limits fee stage receipts
    (fun _ live inside _ _ => observed live inside) debit

#print axioms observed
#print axioms holdsAt_of_checked_costs

end OppermannP2.HalfTerminalFive.VerifiedHorizon
