import OppermannP2.HalfJointImplicitMassThrough24216
import OppermannP2.HalfJointImplicitBandRow24216
import OppermannP2.HalfJointImplicitBandRow24232
import OppermannP2.HalfJointImplicitBandRow24248
import OppermannP2.HalfJointImplicitBandRow24264
import OppermannP2.HalfJointImplicitBandRow24276
import OppermannP2.HalfJointImplicitBandRow24288
import OppermannP2.HalfJointImplicitBandRow24300
import OppermannP2.HalfJointImplicitBandRow24312
import OppermannP2.HalfJointImplicitBandRow24324
import OppermannP2.HalfJointImplicitBandRow24332
import OppermannP2.HalfJointImplicitBandRow24340
import OppermannP2.HalfJointImplicitBandRow24348

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.checked from OppermannP2.HalfJointImplicitBandRow24216

private theorem row24216 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24216 24232 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24216.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.checked from OppermannP2.HalfJointImplicitBandRow24232

private theorem row24232 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24232 24248 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24232.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.checked from OppermannP2.HalfJointImplicitBandRow24248

private theorem row24248 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24248 24264 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24248.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.checked from OppermannP2.HalfJointImplicitBandRow24264

private theorem row24264 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24264 24276 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24264.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.checked from OppermannP2.HalfJointImplicitBandRow24276

private theorem row24276 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24276 24288 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24276.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.checked from OppermannP2.HalfJointImplicitBandRow24288

private theorem row24288 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24288 24300 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24288.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.checked from OppermannP2.HalfJointImplicitBandRow24300

private theorem row24300 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24300 24312 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24300.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.checked from OppermannP2.HalfJointImplicitBandRow24312

private theorem row24312 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24312 24324 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24312.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.checked from OppermannP2.HalfJointImplicitBandRow24324

private theorem row24324 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24324 24332 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24324.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.checked from OppermannP2.HalfJointImplicitBandRow24332

private theorem row24332 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24332 24340 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24332.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.checked from OppermannP2.HalfJointImplicitBandRow24340

private theorem row24340 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24340 24348 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24340.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.checked from OppermannP2.HalfJointImplicitBandRow24348

private theorem row24348 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24348 24356 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24348.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem implicit_mass_22636_through_24356 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 24356 n) : HoldsAt n := by
  by_cases before24216 : (n+1)^128 ≤ 2^24216
  · exact implicit_mass_22636_through_24216 massBound prefixError ⟨score.1,before24216⟩
  by_cases before24232 : (n+1)^128 ≤ 2^24232
  · exact row24216 massBound prefixError ⟨(lt_of_not_ge before24216).le,before24232⟩
  by_cases before24248 : (n+1)^128 ≤ 2^24248
  · exact row24232 massBound prefixError ⟨(lt_of_not_ge before24232).le,before24248⟩
  by_cases before24264 : (n+1)^128 ≤ 2^24264
  · exact row24248 massBound prefixError ⟨(lt_of_not_ge before24248).le,before24264⟩
  by_cases before24276 : (n+1)^128 ≤ 2^24276
  · exact row24264 massBound prefixError ⟨(lt_of_not_ge before24264).le,before24276⟩
  by_cases before24288 : (n+1)^128 ≤ 2^24288
  · exact row24276 massBound prefixError ⟨(lt_of_not_ge before24276).le,before24288⟩
  by_cases before24300 : (n+1)^128 ≤ 2^24300
  · exact row24288 massBound prefixError ⟨(lt_of_not_ge before24288).le,before24300⟩
  by_cases before24312 : (n+1)^128 ≤ 2^24312
  · exact row24300 massBound prefixError ⟨(lt_of_not_ge before24300).le,before24312⟩
  by_cases before24324 : (n+1)^128 ≤ 2^24324
  · exact row24312 massBound prefixError ⟨(lt_of_not_ge before24312).le,before24324⟩
  by_cases before24332 : (n+1)^128 ≤ 2^24332
  · exact row24324 massBound prefixError ⟨(lt_of_not_ge before24324).le,before24332⟩
  by_cases before24340 : (n+1)^128 ≤ 2^24340
  · exact row24332 massBound prefixError ⟨(lt_of_not_ge before24332).le,before24340⟩
  by_cases before24348 : (n+1)^128 ≤ 2^24348
  · exact row24340 massBound prefixError ⟨(lt_of_not_ge before24340).le,before24348⟩
  exact row24348 massBound prefixError ⟨(lt_of_not_ge before24348).le,score.2⟩

#print axioms implicit_mass_22636_through_24356

end OppermannP2.HalfJoint.ImplicitJoint
