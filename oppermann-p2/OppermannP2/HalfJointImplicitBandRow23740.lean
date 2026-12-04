import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow23696
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.checked from OppermannP2.HalfJointImplicitBandRow23696

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨23740,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨23780,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-23740-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-23740-fees.bin", 21484
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 20588 (0,0) (293337305360,321593833888) :=
  implicitFeeScan% suffix, "joint-implicit15-23740-fees.bin", 21484, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=137843693234 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459471070900 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 23780 23404 - (459471070900+squareWords 23740 23780 15 23404 Grid.Q)=70486231 ∧
    459471070900+squareWords 23740 23780 15 23404 Grid.Q<grossWord 474804145504 23780 23404 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5371=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.physical) (lanes:=11)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.physical, physical,
      Prefix672.traceThrough672.state, 672, 11, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.price, picked, price, 480, 5371)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 23740 23780 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740
