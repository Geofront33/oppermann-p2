import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow24020
import OppermannP2.HalfJointImplicitReplayThrough672

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.checked from OppermannP2.HalfJointImplicitBandRow24020

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨24048,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨24072,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-24048-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-24048-fees.bin", 21776
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 20880 (0,0) (293713905727,321619856402) :=
  implicitFeeScan% suffix, "joint-implicit15-24048-fees.bin", 21776, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=138007134235 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=459660577481 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 24072 23696 - (459660577481+squareWords 24048 24072 15 23696 Grid.Q)=69056784 ∧
    459660577481+squareWords 24048 24072 15 23696 Grid.Q<grossWord 474804145504 24072 23696 := by decide +kernel

private theorem checked : Band.check physical Prefix672.traceThrough672.state 672 picked price
    480 5444=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.physical) (lanes:=7)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.physical, physical,
      Prefix672.traceThrough672.state, 672, 7, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.price, picked, price, 480, 5444)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 24048 24072 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix672.traceThrough672.state)
    (picked:=picked) (price:=price)
    row Prefix672.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048
