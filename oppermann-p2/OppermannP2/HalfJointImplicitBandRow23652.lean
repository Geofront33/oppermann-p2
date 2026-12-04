import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow23604
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.checked from OppermannP2.HalfJointImplicitBandRow23604

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨23652,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨23696,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-23652-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-23652-fees.bin", 21400
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 20504 (0,0) (293227223683,321583555651) :=
  implicitFeeScan% suffix, "joint-implicit15-23652-fees.bin", 21400, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=137795918043 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459413004884 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 23696 23320 - (459413004884+squareWords 23652 23696 15 23320 Grid.Q)=73575513 ∧
    459413004884+squareWords 23652 23696 15 23320 Grid.Q<grossWord 474804145504 23696 23320 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5350=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.physical) (lanes:=12)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.physical, physical,
      Prefix672.traceThrough672.state, 672, 12, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.price, picked, price, 480, 5350)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 23652 23696 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652
