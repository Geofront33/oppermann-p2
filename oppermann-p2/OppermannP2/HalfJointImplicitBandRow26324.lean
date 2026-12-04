import OppermannP2.HalfJointImplicitBandTranslate
import OppermannP2.HalfJointImplicitBandRow26320
import OppermannP2.HalfJointImplicitReplayThrough1040

namespace OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26324

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed Band
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta)
open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.checked from OppermannP2.HalfJointImplicitBandRow26320
open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def geometry : Geometry := ⟨26324,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26328,by decide,by decide,by decide⟩
def picked : ℕ→ℕ := refinedPicks% "joint-implicit15-26324-stages.bin"
def words : Words := refinedFeeQuotes% "joint-implicit15-26324-fees.bin", 24032
def price (k : ℕ) : ℕ := words.cell (4*(k/4)-1920)
private def suffix (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked : ScanCert suffix 0 23136 (0,0) (296337852583,321826439214) :=
  implicitFeeScan% suffix, "joint-implicit15-26324-fees.bin", 24032, 1920

private theorem small_checked : BuchstabTwoCut.smallFee price (SimdReadData.flatBins 15)=139145894212 := by
  decide +kernel

theorem marks_checked : markWord 15 physical.height price=461006220324 :=
  (Band.word_of_scan (Y:=physical.height) (f:=price) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

theorem margin : grossWord 474804145504 26328 25952 - (461006220324+squareWords 26324 26328 15 25952 Grid.Q)=33836928 ∧
    461006220324+squareWords 26324 26328 15 25952 Grid.Q<grossWord 474804145504 26328 25952 := by decide +kernel

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6008=true :=
  Band.Translate.check_of_translate (old:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.physical) (lanes:=1)
    ⟨by decide,by decide⟩ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.checked
    (implicitTranslatedBandQuotes% OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.geometry, geometry, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.physical, physical,
      Prefix1040.traceThrough1040.state, 1040, 1, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.picked, OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26320.price, picked, price, 480, 6008)

theorem certified (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n : ℕ} (row : InFiniteScore 26324 26328 n) : HoldsAt n := by
  refine Band.holdsAt_of_check physical theta root tail (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price)
    row Prefix1040.trace_started ?_ rough_checked marks_checked ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    unfold price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem certified_of_mass (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (row : InFiniteScore 26324 26328 n) : HoldsAt n := by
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

end OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row26324
