import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow24448
import OppermannP2.HalfJointImplicitReplayThrough800

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.checked from OppermannP2.HalfJointImplicitBandRow24448

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24496,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24512,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24496-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24496-fees.bin", 22216
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 21320 (0,0) (294264167528,321160945846) :=
  implicitFeeScan% suffix, "joint-implicit15-24496-fees.bin", 22216, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138245943845 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459440539458 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24512 24136 - (459440539458+squareWords 24496 24512 15 24136 Grid.Q)=563903598 ∧
    459440539458+squareWords 24496 24512 15 24136 Grid.Q<grossWord 474804145504 24512 24136 := by decide +kernel

private theorem checked : Band.check physical Prefix800.traceThrough800.state 800 picked price
    480 5554=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.physical) (lanes:=12)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.physical, physical,
      Prefix800.traceThrough800.state, 800, 12, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.price, picked, price, 480, 5554)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24496 24512 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix800.traceThrough800.state)
    (picked:=picked) (price:=price)
    row Prefix800.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix800.traceThrough800.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496
