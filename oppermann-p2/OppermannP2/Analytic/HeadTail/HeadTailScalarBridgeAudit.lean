import OppermannP2.Analytic.HeadTail.HeadTailAddressesAudit
import OppermannP2.Analytic.HeadTail.HeadTailLowPartitionAudit
import OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

/-! The explicit scalar price now reaches the theorem entrance. The
remaining premise is a bound on the low-mark physical box sum. -/

namespace OppermannP2.HeadTailScalarBridge

open Real Finset TentTailCount ScoreSieveShiftedMass HeadTailLowPartition
open ScoreSievePhysicalAxes (ordinarySet)
open HeadTailAddresses (addressSize)
open HeadTailRemainderBridge (lowContribution LowBound)

noncomputable section

def BoxPriceBound (n A B : ℕ) : Prop :=
  let L := logReference n
  let h := L / log 2
  let J := ScoreSieveWordMasks.comparisonCost (addressSize n)
  ∀ terminal, (∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
    (∑ k ∈ boxes n terminal,
      |triangularMean (shiftWidth L) (fun s => boxContribution n A B s terminal k)|) ≤
      ((halfRadius (B-A):ℝ)/L) * HeadTailLowScalar.scalarPrice h J

theorem low_of_price {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) (low : BoxPriceBound n A B) : LowBound n A B := by
  intro terminal choices
  let L := logReference n
  let h := L / log 2
  let V := Volume.sieveVolume (cutoff n)
  let r : ℝ := halfRadius (B-A)
  let J := ScoreSieveWordMasks.comparisonCost (addressSize n)
  have lp : 0 < L := by dsimp only [L]; linarith only [height]
  have logPos : 0 < log (2:ℝ) := log_pos (by norm_num)
  have scale : h*log 2 = L := div_mul_cancel₀ L logPos.ne'
  have floor : 1000 ≤ h*log 2 := scale.symm ▸ height
  have rad : 0 ≤ r := by unfold r; positivity
  have J0 : 0 ≤ J := (HeadTailAddresses.padding height).nonneg
  have Jbound : J ≤ 1.02+0.32*log (1104*(h*log 2)+4) := by
    rw [scale]
    exact le_rfl
  have volume : 0.56/(0.124*(h*log 2)) ≤ V := by
    rw [scale]
    have density := volume_lower_at_1000 theta height
    apply (div_le_iff₀ (by positivity : (0:ℝ)<0.124*L)).mpr
    linarith only [density]
  have payment := (abs_mean_le_sum n A B terminal).trans (low terminal choices)
  change _ ≤ (r/L)*HeadTailLowScalar.scalarPrice h J at payment
  rw [← scale] at payment
  have small := HeadTailLowScalar.scalar_price_plus_high floor J0 Jbound rad volume payment
    (show 0.0005*(r*V) ≤ 0.0005*(r*V) from le_rfl)
  exact le_of_add_le_add_right (small.trans_eq (by ring))

theorem holdsAt_of_box_price (payment : ∀ {n A B : ℕ},
    2 ≤ n → n^2 ≤ A → A < B → B ≤ n^2+2*n → 1000 ≤ logReference n →
    0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ) → BoxPriceBound n A B)
    {n : ℕ} (start : 2^1956 ≤ (n^2+2*n)^4) : HoldsAt n := by
  apply HeadTailRemainderBridge.holdsAt_of_low_bound _ start
  intro k A B hk ha hab hb height length
  exact low_of_price CompactThetaCount.theta4 height (payment hk ha hab hb height length)

#print axioms low_of_price
#print axioms holdsAt_of_box_price

end
end OppermannP2.HeadTailScalarBridge
