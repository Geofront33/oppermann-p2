import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow24404
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.checked from OppermannP2.HalfJointImplicitBandRow24404

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24408,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24412,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24408-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24408-fees.bin", 22116
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 21220 (0,0) (294140892118,321681587032) :=
  implicitFeeScan% suffix, "joint-implicit15-24408-fees.bin", 22116, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138192438805 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459907661507 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24412 24036 - (459907661507+squareWords 24408 24412 15 24036 Grid.Q)=35208481 ∧
    459907661507+squareWords 24408 24412 15 24036 Grid.Q<grossWord 474804145504 24412 24036 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5529=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.physical) (lanes:=1)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.physical, physical,
      Prefix672.traceThrough672.state, 672, 1, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.price, picked, price, 480, 5529)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24408 24412 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408
