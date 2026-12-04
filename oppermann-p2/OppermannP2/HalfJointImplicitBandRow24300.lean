import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow24288
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.checked from OppermannP2.HalfJointImplicitBandRow24288

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24300,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24312,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24300-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24300-fees.bin", 22016
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 21120 (0,0) (294016563954,321691890653) :=
  implicitFeeScan% suffix, "joint-implicit15-24300-fees.bin", 22016, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138138483571 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459863995677 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24312 23936 - (459863995677+squareWords 24300 24312 15 23936 Grid.Q)=16786763 ∧
    459863995677+squareWords 24300 24312 15 23936 Grid.Q<grossWord 474804145504 24312 23936 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5504=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.physical) (lanes:=3)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.physical, physical,
      Prefix672.traceThrough672.state, 672, 3, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.price, picked, price, 480, 5504)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24300 24312 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300
