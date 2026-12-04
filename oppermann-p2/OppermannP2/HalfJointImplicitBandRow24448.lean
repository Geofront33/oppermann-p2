import OppermannP2.HalfJointImplicitBandPrices
import OppermannP2.HalfJointImplicitReplayThrough800

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24448,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24496,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24448-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24448-fees.bin", 22200
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 21304 (0,0) (294244473116,321703515433) :=
  implicitFeeScan% suffix, "joint-implicit15-24448-fees.bin", 22200, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138237407520 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459974570468 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24496 24120 - (459974570468+squareWords 24448 24496 15 24120 Grid.Q)=20055206 ∧
    459974570468+squareWords 24448 24496 15 24120 Grid.Q<grossWord 474804145504 24496 24120 := by decide +kernel

private theorem checked : Band.check physical Prefix800.traceThrough800.state 800 picked price
    480 5550=true :=
  implicitBandQuotes% geometry, physical, Prefix800.traceThrough800.state, 800, picked, price, 480, 5550

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24448 24496 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix800.traceThrough800.state)
    (picked:=picked) (price:=price)
    row Prefix800.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix800.traceThrough800.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448
