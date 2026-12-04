import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow24364
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.checked from OppermannP2.HalfJointImplicitBandRow24364

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24372,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24380,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24372-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24372-fees.bin", 22084
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 21188 (0,0) (294101218095,321707411410) :=
  implicitFeeScan% suffix, "joint-implicit15-24372-fees.bin", 22084, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138175221822 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459916264366 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24380 24004 - (459916264366+squareWords 24372 24380 15 24004 Grid.Q)=6793890 ∧
    459916264366+squareWords 24372 24380 15 24004 Grid.Q<grossWord 474804145504 24380 24004 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5521=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.physical) (lanes:=2)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.physical, physical,
      Prefix672.traceThrough672.state, 672, 2, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.price, picked, price, 480, 5521)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24372 24380 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372
