import OppermannP2.HalfGreavesPilotLow6
import OppermannP2.HalfGreavesPilotHigh8

namespace OppermannP2.HalfGreaves.Pilot
open Finset LegendreP2
open LegendreP2.FiniteSieve (tailScan)
open LegendreP2.Greaves.Bank (markedMass)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private n_large from OppermannP2.HalfGreavesRow
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

noncomputable section

private theorem low_spec (n : ℕ) :
    lowPart 0 n = ∑ j ∈ range n, Elementary.up (cost (Z+j)*markedMass (Z+j)) Grid.Q := by
  simpa only [Nat.add_zero] using lowPart_sum 0 n

private def closeTail (t : ℕ×ℕ) : ℕ :=
  t.2 + Elementary.up (400000*t.1) ((69*22)^3)

private theorem closeTail_spec (f : ℕ→ℕ) (k : ℕ) {t : ℕ×ℕ}
    (h : tailScan (fun j => f (2816+j)) 0 k = t) :
    MarkBuckets.total k (fun j => f (2816+j)) = closeTail t :=
  (BuchstabTwoCut.highFee_eq k f).symm.trans (congrArg closeTail h)

private theorem readTotals (Z Y : ℕ) (f : ℕ→ℕ) {m n : ℕ}
    (small : (∑ j ∈ range (2816-Z), Elementary.up (f (Z+j)*markedMass (Z+j)) Grid.Q) = m)
    (large : MarkBuckets.total (Y-2816) (fun j => f (2816+j)) = n) :
    replayMarkSum Z Y f = m+n := congrArg₂ Nat.add small large

/-- The actual reduced-row mark word, obtained by integer reduction of
all checked packet readouts and the complete prime bank. -/
theorem mark_word : replayMarkSum Z Y cost = 750579362558 := by
  have low := (low_spec 1664).symm.trans throughLow1664
  have high := closeTail_spec cost 4224 ((high_spec 0 4224).symm.trans throughHigh0)
  exact (readTotals Z Y cost low high).trans (by decide +kernel)

private def positiveMargin (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(hi-128-256)/(hi-128):ℕ):ℤ) -
    D - squareWords lo hi 9 Grid.Q

private theorem margin :
    positiveMargin (baseWord lo 9) (replayMarkSum Z Y cost) :=
  Eq.mpr (congrArg₂ positiveMargin Recurrence.first_base_word mark_word) (by unfold positiveMargin; decide +kernel)

/-- Both requested open halves for the first Greaves row. The prime
estimates are the shared quartic and corrected finite-height inequalities. -/
theorem first_row (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore lo hi n) : HoldsAt n := by
  apply row_of_cells theta root (bits:=9) (by decide) (by decide) (by decide) (by decide) row cost
  · intro a _ k kl ku p hp
    exact (prices row (n_large (by decide) row) a k kl ku p hp).trans_eq
      (congrArg (fun x : ℕ => (x:ℝ)) (cost_eq kl ku))
  · exact margin

/-- The first checked Greaves row in terms of the original integer parameter. -/
theorem first_explicit (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^56-1) : HoldsAt n := by
  have lower' : 2^55 ≤ n+1 := by omega
  have upper' : n+1 ≤ 2^56 := by omega
  refine first_row theta root ⟨?_, ?_⟩
  · change 2^(55*128) ≤ (n+1)^128
    rw [pow_mul]
    exact Nat.pow_le_pow_left lower' 128
  · change (n+1)^128 ≤ 2^(56*128)
    rw [pow_mul]
    exact Nat.pow_le_pow_left upper' 128


end

end OppermannP2.HalfGreaves.Pilot
