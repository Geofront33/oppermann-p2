import OppermannP2.HalfJointImplicitCenteredData26448
import OppermannP2.HalfJointImplicitCenteredReferenceChecked
import OppermannP2.HalfJointImplicitCenteredConclusion
import OppermannP2.HalfJointImplicitCenteredRow26432

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26448

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26448,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26452,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 9 1829 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26452 26076 -
      (461055743888+squareWords 26448 26452 15 26076 Grid.Q)=49766154 ∧
    461055743888+squareWords 26448 26452 15 26076 Grid.Q<grossWord 474804145504 26452 26076 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1349=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1349

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6039=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=9) (cut:=1829) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461055743888 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22876) (fees:=price) (marked:=461055743888) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26448 26452 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461055743888) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26448


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26452

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26452,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26456,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 10 1830 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26456 26080 -
      (461059330077+squareWords 26452 26456 15 26080 Grid.Q)=48280982 ∧
    461059330077+squareWords 26452 26456 15 26080 Grid.Q<grossWord 474804145504 26456 26080 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1350=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1350

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6040=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=10) (cut:=1830) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461059330077 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22880) (fees:=price) (marked:=461059330077) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26452 26456 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461059330077) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26452


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26456

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26456,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26460,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 11 1831 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26460 26084 -
      (461062894285+squareWords 26456 26460 15 26084 Grid.Q)=46817148 ∧
    461062894285+squareWords 26456 26460 15 26084 Grid.Q<grossWord 474804145504 26460 26084 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1351=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1351

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6041=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=11) (cut:=1831) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461062894285 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22884) (fees:=price) (marked:=461062894285) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26456 26460 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461062894285) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26456


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26460

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26460,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26464,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 12 1832 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26464 26088 -
      (461066457193+squareWords 26460 26464 15 26088 Grid.Q)=45353969 ∧
    461066457193+squareWords 26460 26464 15 26088 Grid.Q<grossWord 474804145504 26464 26088 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1352=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1352

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6042=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=12) (cut:=1832) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461066457193 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22888) (fees:=price) (marked:=461066457193) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26460 26464 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461066457193) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26460


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26416_through_26464 {n : ℕ}
    (bandScore : InFiniteScore 26416 26464 n) : HoldsAt n := by
  by_cases before26448 : (n+1)^128 ≤ 2^26448
  · exact centered_26416_through_26448 ⟨bandScore.1,before26448⟩
  by_cases before26452 : (n+1)^128 ≤ 2^26452
  · exact CenteredRow26448.certified ⟨(lt_of_not_ge before26448).le,before26452⟩
  by_cases before26456 : (n+1)^128 ≤ 2^26456
  · exact CenteredRow26452.certified ⟨(lt_of_not_ge before26452).le,before26456⟩
  by_cases before26460 : (n+1)^128 ≤ 2^26460
  · exact CenteredRow26456.certified ⟨(lt_of_not_ge before26456).le,before26460⟩
  exact CenteredRow26460.certified ⟨(lt_of_not_ge before26460).le,bandScore.2⟩

#print axioms centered_26416_through_26464

end OppermannP2.HalfJoint.ImplicitJoint
