import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow26296
import OppermannP2.HalfJointImplicitReplayThrough1040

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26300

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.checked from OppermannP2.HalfJointImplicitBandRow26296
open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨26300,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26304,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-26300-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-26300-fees.bin", 24008
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 23112 (0,0) (296312341120,321815834179) :=
  implicitFeeScan% suffix, "joint-implicit15-26300-fees.bin", 24008, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=139134822647 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=460984540806 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 26304 25928 - (460984540806+squareWords 26300 26304 15 25928 Grid.Q)=42775853 ∧
    460984540806+squareWords 26300 26304 15 25928 Grid.Q<grossWord 474804145504 26304 25928 := by decide +kernel

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6002=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.physical) (lanes:=1)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.physical, physical,
      Prefix1040.traceThrough1040.state, 1040, 1, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26296.price, picked, price, 480, 6002)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 26300 26304 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price)
    row Prefix1040.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem certified_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (row : InFiniteScore 26300 26304 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass physical massBound prefixError (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price)
    row Prefix1040.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified
#print axioms certified_of_mass

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26300
