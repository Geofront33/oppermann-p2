import OppermannP2.HalfJointImplicitCenteredData26576
import OppermannP2.HalfJointImplicitCenteredReferenceChecked
import OppermannP2.HalfJointImplicitCenteredConclusion
import OppermannP2.HalfJointImplicitCenteredRow26560

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26576

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26576,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26580,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 41 1861 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26580 26204 -
      (461169559385+squareWords 26576 26580 15 26204 Grid.Q)=2865073 ∧
    461169559385+squareWords 26576 26580 15 26204 Grid.Q<grossWord 474804145504 26580 26204 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1381=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1381

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6071=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=41) (cut:=1861) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461169559385 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=23004) (fees:=price) (marked:=461169559385) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26576 26580 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461169559385) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26576


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26580

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26580,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26584,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 42 1862 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26584 26208 -
      (461173109369+squareWords 26580 26584 15 26208 Grid.Q)=1395632 ∧
    461173109369+squareWords 26580 26584 15 26208 Grid.Q<grossWord 474804145504 26584 26208 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1382=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1382

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6072=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=42) (cut:=1862) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461173109369 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=23008) (fees:=price) (marked:=461173109369) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26580 26584 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461173109369) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26580


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26416_through_26584 {n : ℕ}
    (bandScore : InFiniteScore 26416 26584 n) : HoldsAt n := by
  by_cases before26576 : (n+1)^128 ≤ 2^26576
  · exact centered_26416_through_26576 ⟨bandScore.1,before26576⟩
  by_cases before26580 : (n+1)^128 ≤ 2^26580
  · exact CenteredRow26576.certified ⟨(lt_of_not_ge before26576).le,before26580⟩
  exact CenteredRow26580.certified ⟨(lt_of_not_ge before26580).le,bandScore.2⟩

#print axioms centered_26416_through_26584

end OppermannP2.HalfJoint.ImplicitJoint
