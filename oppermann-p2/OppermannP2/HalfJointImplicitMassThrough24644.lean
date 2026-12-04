import OppermannP2.HalfJointImplicitMassThrough24416
import OppermannP2.HalfJointImplicitBandRow24416
import OppermannP2.HalfJointImplicitBandRow24420
import OppermannP2.HalfJointImplicitBandRow24424
import OppermannP2.HalfJointImplicitBandRow24428
import OppermannP2.HalfJointImplicitBandRow24432
import OppermannP2.HalfJointImplicitBandRow24436
import OppermannP2.HalfJointImplicitBandRow24440
import OppermannP2.HalfJointImplicitBandRow24448
import OppermannP2.HalfJointImplicitBandRow24496
import OppermannP2.HalfJointImplicitBandRow24512
import OppermannP2.HalfJointImplicitBandRow24556
import OppermannP2.HalfJointImplicitBandRow24600

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.checked from OppermannP2.HalfJointImplicitBandRow24416

private theorem row24416 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24416 24420 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24416.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.checked from OppermannP2.HalfJointImplicitBandRow24420

private theorem row24420 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24420 24424 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24420.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.checked from OppermannP2.HalfJointImplicitBandRow24424

private theorem row24424 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24424 24428 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24424.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.checked from OppermannP2.HalfJointImplicitBandRow24428

private theorem row24428 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24428 24432 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24428.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.checked from OppermannP2.HalfJointImplicitBandRow24432

private theorem row24432 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24432 24436 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24432.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.checked from OppermannP2.HalfJointImplicitBandRow24436

private theorem row24436 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24436 24440 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24436.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.checked from OppermannP2.HalfJointImplicitBandRow24440

private theorem row24440 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24440 24448 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24440.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.checked from OppermannP2.HalfJointImplicitBandRow24448

private theorem row24448 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24448 24496 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.physical massBound prefixError
    (states:=Prefix800.traceThrough800.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.price)
    score Prefix800.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix800.traceThrough800.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24448.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.checked from OppermannP2.HalfJointImplicitBandRow24496

private theorem row24496 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24496 24512 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.physical massBound prefixError
    (states:=Prefix800.traceThrough800.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.price)
    score Prefix800.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix800.traceThrough800.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24496.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem implicit_mass_22636_through_24644 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 24644 n) : HoldsAt n := by
  by_cases before24416 : (n+1)^128 ≤ 2^24416
  · exact implicit_mass_22636_through_24416 massBound prefixError ⟨score.1,before24416⟩
  by_cases before24420 : (n+1)^128 ≤ 2^24420
  · exact row24416 massBound prefixError ⟨(lt_of_not_ge before24416).le,before24420⟩
  by_cases before24424 : (n+1)^128 ≤ 2^24424
  · exact row24420 massBound prefixError ⟨(lt_of_not_ge before24420).le,before24424⟩
  by_cases before24428 : (n+1)^128 ≤ 2^24428
  · exact row24424 massBound prefixError ⟨(lt_of_not_ge before24424).le,before24428⟩
  by_cases before24432 : (n+1)^128 ≤ 2^24432
  · exact row24428 massBound prefixError ⟨(lt_of_not_ge before24428).le,before24432⟩
  by_cases before24436 : (n+1)^128 ≤ 2^24436
  · exact row24432 massBound prefixError ⟨(lt_of_not_ge before24432).le,before24436⟩
  by_cases before24440 : (n+1)^128 ≤ 2^24440
  · exact row24436 massBound prefixError ⟨(lt_of_not_ge before24436).le,before24440⟩
  by_cases before24448 : (n+1)^128 ≤ 2^24448
  · exact row24440 massBound prefixError ⟨(lt_of_not_ge before24440).le,before24448⟩
  by_cases before24496 : (n+1)^128 ≤ 2^24496
  · exact row24448 massBound prefixError ⟨(lt_of_not_ge before24448).le,before24496⟩
  by_cases before24512 : (n+1)^128 ≤ 2^24512
  · exact row24496 massBound prefixError ⟨(lt_of_not_ge before24496).le,before24512⟩
  by_cases before24556 : (n+1)^128 ≤ 2^24556
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24512.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24512).le,before24556⟩
  by_cases before24600 : (n+1)^128 ≤ 2^24600
  · exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24556.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24556).le,before24600⟩
  exact OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24600.certified_of_mass massBound prefixError ⟨(lt_of_not_ge before24600).le,score.2⟩

#print axioms implicit_mass_22636_through_24644

end OppermannP2.HalfJoint.ImplicitJoint
