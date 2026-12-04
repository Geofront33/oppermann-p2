import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow24340
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.checked from OppermannP2.HalfJointImplicitBandRow24340

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24348,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24356,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24348-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24348-fees.bin", 22060
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 21164 (0,0) (294071396583,321678862960) :=
  implicitFeeScan% suffix, "joint-implicit15-24348-fees.bin", 22060, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138162279407 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459874770090 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24356 23980 - (459874770090+squareWords 24348 24356 15 23980 Grid.Q)=33394668 ∧
    459874770090+squareWords 24348 24356 15 23980 Grid.Q<grossWord 474804145504 24356 23980 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5515=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.physical) (lanes:=2)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.physical, physical,
      Prefix672.traceThrough672.state, 672, 2, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.price, picked, price, 480, 5515)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24348 24356 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348
