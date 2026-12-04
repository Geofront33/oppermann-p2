import OppermannP2.HalfJointImplicitCenteredData26584
import OppermannP2.HalfJointImplicitCenteredReferenceChecked
import OppermannP2.HalfJointImplicitCenteredConclusion
import OppermannP2.HalfJointImplicitCenteredRebate

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000

namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26584

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26584,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26588,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 43 1863 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26588 26212 -
      (461172375204+squareWords 26584 26588 15 26212 Grid.Q)=4209705 ∧
    461172375204+squareWords 26584 26588 15 26212 Grid.Q<grossWord 474804145504 26588 26212 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1383=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1383

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6073=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=43) (cut:=1863) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461176637687 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=23012) (fees:=price) (marked:=461176637687) (by decide) debit

private theorem rebate_checked : 211*price 4095/10000000=4262483 := by decide +kernel

private theorem rebated_debit :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price ≤ 461172375204+211*price 4095/10000000 := by
  rw [debit_checked,rebate_checked]

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26584 26588 n) : HoldsAt n := by
  refine holdsAt_of_rebated_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461172375204) (units:=211) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide) (by decide)
    Prefix1040.trace_started ?_ rough_checked rebated_debit ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26584


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26588

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26588,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26592,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 44 1864 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26592 26216 -
      (461175902006+squareWords 26588 26592 15 26216 Grid.Q)=2762177 ∧
    461175902006+squareWords 26588 26592 15 26216 Grid.Q<grossWord 474804145504 26592 26216 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1384=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1384

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6074=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=44) (cut:=1864) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461180164556 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=23016) (fees:=price) (marked:=461180164556) (by decide) debit

private theorem rebate_checked : 211*price 4095/10000000=4262550 := by decide +kernel

private theorem rebated_debit :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price ≤ 461175902006+211*price 4095/10000000 := by
  rw [debit_checked,rebate_checked]

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26588 26592 n) : HoldsAt n := by
  refine holdsAt_of_rebated_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461175902006) (units:=211) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide) (by decide)
    Prefix1040.trace_started ?_ rough_checked rebated_debit ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26588


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26592

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26592,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26596,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 45 1865 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26596 26220 -
      (461179431009+squareWords 26592 26596 15 26220 Grid.Q)=1311813 ∧
    461179431009+squareWords 26592 26596 15 26220 Grid.Q<grossWord 474804145504 26596 26220 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1385=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1385

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6075=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=45) (cut:=1865) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461183693626 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=23020) (fees:=price) (marked:=461183693626) (by decide) debit

private theorem rebate_checked : 211*price 4095/10000000=4262617 := by decide +kernel

private theorem rebated_debit :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price ≤ 461179431009+211*price 4095/10000000 := by
  rw [debit_checked,rebate_checked]

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26592 26596 n) : HoldsAt n := by
  refine holdsAt_of_rebated_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461179431009) (units:=211) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide) (by decide)
    Prefix1040.trace_started ?_ rough_checked rebated_debit ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26592


namespace OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26596

open LegendreP2 FiniteSieve Joint.Packed Band HalfJoint
open SimdWords (digit)

attribute [local irreducible] Band.check

def geometry : Geometry := ⟨26596,by decide,by decide,by decide⟩
def physical : Band.Row geometry := ⟨26600,by decide,by decide,by decide⟩
def picked : ℕ → ℕ := sharedPick 46 1866 headPick CheckedBand.Row26412.picked

private theorem rough_checked : digit roughWord.b geometry.offset=474804145504 := by decide +kernel

private theorem margin : grossWord 474804145504 26600 26224 -
      (461182740275+squareWords 26596 26600 15 26224 Grid.Q)=80553 ∧
    461182740275+squareWords 26596 26600 15 26224 Grid.Q<grossWord 474804145504 26600 26224 := by decide +kernel

private theorem head_checked : Band.check physical Prefix1040.traceThrough1040.state 1040 headPick
    (fun k => headFee (k/4)) 480 1386=true :=
  implicitBandQuotes% geometry, physical, Prefix1040.traceThrough1040.state, 1040,
    headPick, (fun k => headFee (k/4)), 480, 1386

private theorem checked : Band.check physical Prefix1040.traceThrough1040.state 1040 picked price
    480 6076=true :=
  check_of_shared_tail (old:=CheckedBand.Row26412.physical) (next:=physical)
    (states:=Prefix1040.traceThrough1040.state) (cap:=1040) (oldFee:=CenteredReference.price)
    (lanes:=46) (cut:=1866) (newPick:=headPick) (newFee:=headFee)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by decide)
    CenteredReference.quotes head_checked

private theorem debit_checked :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price = 461187225185 :=
  HalfTerminalFive.centeredDebitFrom_of_components (Z:=1920) (Y:=physical.height)
    (length:=23024) (fees:=price) (marked:=461187225185) (by decide) debit

private theorem rebate_checked : 222*price 4095/10000000=4484910 := by decide +kernel

private theorem rebated_debit :
    HalfTerminalFive.centeredDebitFrom 1920 physical.height price ≤ 461182740275+222*price 4095/10000000 := by
  rw [debit_checked,rebate_checked]

attribute [local irreducible] HalfTerminalFive.centeredDebitFrom

theorem certified {n : ℕ} (bandScore : InFiniteScore 26596 26600 n) : HoldsAt n := by
  refine holdsAt_of_rebated_centered_check physical verified_joint_mass_edge
    (n:=n) (cap:=1040) (roughCost:=474804145504) (marks:=461182740275) (units:=222) (states:=Prefix1040.traceThrough1040.state)
    (picked:=picked) (price:=price) bandScore (by decide) (by decide)
    Prefix1040.trace_started ?_ rough_checked rebated_debit ?_ checked margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix1040.traceThrough1040.step j hj
  · intro k
    change price4 ((4*(k/4))/4)=price4 (k/4)
    rw [Nat.mul_div_cancel_left _ (by decide)]

#print axioms certified

end OppermannP2.HalfJoint.ImplicitJoint.CenteredRow26596


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26584_through_26596 {n : ℕ}
    (bandScore : InFiniteScore 26584 26596 n) : HoldsAt n := by
  by_cases before26588 : (n+1)^128 ≤ 2^26588
  · exact CenteredRow26584.certified ⟨bandScore.1,before26588⟩
  by_cases before26592 : (n+1)^128 ≤ 2^26592
  · exact CenteredRow26588.certified ⟨(lt_of_not_ge before26588).le,before26592⟩
  exact CenteredRow26592.certified ⟨(lt_of_not_ge before26592).le,bandScore.2⟩

#print axioms centered_26584_through_26596

end OppermannP2.HalfJoint.ImplicitJoint


namespace OppermannP2.HalfJoint.ImplicitJoint

theorem centered_26584_through_26600 {n : ℕ}
    (bandScore : InFiniteScore 26584 26600 n) : HoldsAt n := by
  by_cases before26596 : (n+1)^128 ≤ 2^26596
  · exact centered_26584_through_26596 ⟨bandScore.1,before26596⟩
  exact CenteredRow26596.certified ⟨(lt_of_not_ge before26596).le,bandScore.2⟩

#print axioms centered_26584_through_26600

end OppermannP2.HalfJoint.ImplicitJoint
