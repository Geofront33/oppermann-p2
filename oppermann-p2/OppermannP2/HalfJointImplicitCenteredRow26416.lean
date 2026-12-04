import OppermannP2.HalfJointImplicitCenteredData26416
import OppermannP2.HalfJointImplicitCenteredReferenceChecked
import OppermannP2.HalfJointImplicitCenteredConclusion

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26416

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26416,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26420,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 1 1821 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26420 26044 -
      (461027109053+squareWords 26416 26420 15 26044 Grid.Q)=61569613 ∧
    461027109053+squareWords 26416 26420 15 26044 Grid.Q<grossWord 474804145504 26420 26044 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1341=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1341

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6031=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=1) (cut:=1821) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461027109053 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22844) (fees:=price) (marked:=461027109053) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26416 26420 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461027109053) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26416


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26420

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26420,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26424,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 2 1822 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26424 26048 -
      (461030704263+squareWords 26420 26424 15 26048 Grid.Q)=60080587 ∧
    461030704263+squareWords 26420 26424 15 26048 Grid.Q<grossWord 474804145504 26424 26048 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1342=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1342

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6032=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=2) (cut:=1822) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461030704263 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22848) (fees:=price) (marked:=461030704263) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26420 26424 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461030704263) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26420


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26424

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26424,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26428,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 3 1823 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26428 26052 -
      (461034277635+squareWords 26424 26428 15 26052 Grid.Q)=58612752 ∧
    461034277635+squareWords 26424 26428 15 26052 Grid.Q<grossWord 474804145504 26428 26052 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1343=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1343

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6033=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=3) (cut:=1823) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461034277635 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22852) (fees:=price) (marked:=461034277635) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26424 26428 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461034277635) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26424


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26428

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26428,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26432,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 4 1824 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26432 26056 -
      (461037849586+squareWords 26428 26432 15 26056 Grid.Q)=57145691 ∧
    461037849586+squareWords 26428 26432 15 26056 Grid.Q<grossWord 474804145504 26432 26056 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1344=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1344

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6034=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=4) (cut:=1824) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461037849586 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22856) (fees:=price) (marked:=461037849586) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26428 26432 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461037849586) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26428


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26416_through_26432 {n : ℕ}
    (bandScore : InFiniteScore 26416 26432 n) : HoldsAt n := by
  by_cases before26420 : (n+1)^128 ≤ 2^26420
  · exact CenteredRow26416.certified ⟨bandScore.1,before26420⟩
  by_cases before26424 : (n+1)^128 ≤ 2^26424
  · exact CenteredRow26420.certified ⟨(lt_of_not_ge before26420).le,before26424⟩
  by_cases before26428 : (n+1)^128 ≤ 2^26428
  · exact CenteredRow26424.certified ⟨(lt_of_not_ge before26424).le,before26428⟩
  exact CenteredRow26428.certified ⟨(lt_of_not_ge before26428).le,bandScore.2⟩

#print axioms centered_26416_through_26432

end OppermannP2.HalfJoint.ImplicitJoint
