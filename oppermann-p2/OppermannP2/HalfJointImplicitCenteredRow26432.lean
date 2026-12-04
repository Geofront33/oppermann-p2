import OppermannP2.HalfJointImplicitCenteredData26432
import OppermannP2.HalfJointImplicitCenteredReferenceChecked
import OppermannP2.HalfJointImplicitCenteredConclusion
import OppermannP2.HalfJointImplicitCenteredRow26416

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26432

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26432,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26436,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 5 1825 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26436 26060 -
      (461041423623+squareWords 26432 26436 15 26060 Grid.Q)=55675898 ∧
    461041423623+squareWords 26432 26436 15 26060 Grid.Q<grossWord 474804145504 26436 26060 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1345=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1345

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6035=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=5) (cut:=1825) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461041423623 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22860) (fees:=price) (marked:=461041423623) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26432 26436 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461041423623) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26432


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26436

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26436,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26440,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 6 1826 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26440 26064 -
      (461045000272+squareWords 26436 26440 15 26064 Grid.Q)=54202847 ∧
    461045000272+squareWords 26436 26440 15 26064 Grid.Q<grossWord 474804145504 26440 26064 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1346=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1346

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6036=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=6) (cut:=1826) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461045000272 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22864) (fees:=price) (marked:=461045000272) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26436 26440 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461045000272) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26436


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26440

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26440,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26444,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 7 1827 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26444 26068 -
      (461048579072+squareWords 26440 26444 15 26068 Grid.Q)=52727001 ∧
    461048579072+squareWords 26440 26444 15 26068 Grid.Q<grossWord 474804145504 26444 26068 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1347=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1347

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6037=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=7) (cut:=1827) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461048579072 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22868) (fees:=price) (marked:=461048579072) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26440 26444 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461048579072) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26440


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26444

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26444,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26448,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 8 1828 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26448 26072 -
      (461052160428+squareWords 26444 26448 15 26072 Grid.Q)=51247951 ∧
    461052160428+squareWords 26444 26448 15 26072 Grid.Q<grossWord 474804145504 26448 26072 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1348=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1348

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6038=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=8) (cut:=1828) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461052160428 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22872) (fees:=price) (marked:=461052160428) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26444 26448 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461052160428) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26444


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26416_through_26448 {n : ℕ}
    (bandScore : InFiniteScore 26416 26448 n) : HoldsAt n := by
  by_cases before26432 : (n+1)^128 ≤ 2^26432
  · exact centered_26416_through_26432 ⟨bandScore.1,before26432⟩
  by_cases before26436 : (n+1)^128 ≤ 2^26436
  · exact CenteredRow26432.certified ⟨(lt_of_not_ge before26432).le,before26436⟩
  by_cases before26440 : (n+1)^128 ≤ 2^26440
  · exact CenteredRow26436.certified ⟨(lt_of_not_ge before26436).le,before26440⟩
  by_cases before26444 : (n+1)^128 ≤ 2^26444
  · exact CenteredRow26440.certified ⟨(lt_of_not_ge before26440).le,before26444⟩
  exact CenteredRow26444.certified ⟨(lt_of_not_ge before26444).le,bandScore.2⟩

#print axioms centered_26416_through_26448

end OppermannP2.HalfJoint.ImplicitJoint
