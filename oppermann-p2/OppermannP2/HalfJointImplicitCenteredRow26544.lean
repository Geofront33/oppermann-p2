import OppermannP2.HalfJointImplicitCenteredData26544
import OppermannP2.HalfJointImplicitCenteredReferenceChecked
import OppermannP2.HalfJointImplicitCenteredConclusion
import OppermannP2.HalfJointImplicitCenteredRow26528

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26544

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26544,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26548,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 33 1853 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26548 26172 -
      (461141213676+squareWords 26544 26548 15 26172 Grid.Q)=14543539 ∧
    461141213676+squareWords 26544 26548 15 26172 Grid.Q<grossWord 474804145504 26548 26172 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1373=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1373

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6063=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=33) (cut:=1853) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461141213676 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22972) (fees:=price) (marked:=461141213676) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26544 26548 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461141213676) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26544


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26548

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26548,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26552,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 34 1854 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26552 26176 -
      (461144772519+squareWords 26548 26552 15 26176 Grid.Q)=13070330 ∧
    461144772519+squareWords 26548 26552 15 26176 Grid.Q<grossWord 474804145504 26552 26176 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1374=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1374

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6064=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=34) (cut:=1854) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461144772519 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22976) (fees:=price) (marked:=461144772519) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26548 26552 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461144772519) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26548


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26552

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26552,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26556,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 35 1855 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26556 26180 -
      (461148309811+squareWords 26552 26556 15 26180 Grid.Q)=11618034 ∧
    461148309811+squareWords 26552 26556 15 26180 Grid.Q<grossWord 474804145504 26556 26180 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1375=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1375

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6065=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=35) (cut:=1855) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461148309811 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22980) (fees:=price) (marked:=461148309811) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26552 26556 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461148309811) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26552


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26556

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26556,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26560,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 36 1856 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26560 26184 -
      (461151845747+squareWords 26556 26560 15 26184 Grid.Q)=10166458 ∧
    461151845747+squareWords 26556 26560 15 26184 Grid.Q<grossWord 474804145504 26560 26184 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1376=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1376

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6066=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=36) (cut:=1856) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461151845747 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=22984) (fees:=price) (marked:=461151845747) (by decide) debit

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26556 26560 n) : HoldsAt n := by
  refine holdsAt_of_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461151845747) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide)
    Prefix1040.trace_started ?_ rough_checked (le_of_eq debit_checked) ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26556


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26416_through_26560 {n : ℕ}
    (bandScore : InFiniteScore 26416 26560 n) : HoldsAt n := by
  by_cases before26544 : (n+1)^128 ≤ 2^26544
  · exact centered_26416_through_26544 ⟨bandScore.1,before26544⟩
  by_cases before26548 : (n+1)^128 ≤ 2^26548
  · exact CenteredRow26544.certified ⟨(lt_of_not_ge before26544).le,before26548⟩
  by_cases before26552 : (n+1)^128 ≤ 2^26552
  · exact CenteredRow26548.certified ⟨(lt_of_not_ge before26548).le,before26552⟩
  by_cases before26556 : (n+1)^128 ≤ 2^26556
  · exact CenteredRow26552.certified ⟨(lt_of_not_ge before26552).le,before26556⟩
  exact CenteredRow26556.certified ⟨(lt_of_not_ge before26556).le,bandScore.2⟩

#print axioms centered_26416_through_26560

end OppermannP2.HalfJoint.ImplicitJoint
