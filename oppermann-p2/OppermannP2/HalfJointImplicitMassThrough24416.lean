import OppermannP2.HalfJointImplicitMassThrough24356
import OppermannP2.HalfJointImplicitBandRow24356
import OppermannP2.HalfJointImplicitBandRow24364
import OppermannP2.HalfJointImplicitBandRow24372
import OppermannP2.HalfJointImplicitBandRow24380
import OppermannP2.HalfJointImplicitBandRow24384
import OppermannP2.HalfJointImplicitBandRow24388
import OppermannP2.HalfJointImplicitBandRow24392
import OppermannP2.HalfJointImplicitBandRow24396
import OppermannP2.HalfJointImplicitBandRow24400
import OppermannP2.HalfJointImplicitBandRow24404
import OppermannP2.HalfJointImplicitBandRow24408
import OppermannP2.HalfJointImplicitBandRow24412

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.checked from OppermannP2.HalfJointImplicitBandRow24356

private theorem row24356 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24356 24364 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24356.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.checked from OppermannP2.HalfJointImplicitBandRow24364

private theorem row24364 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24364 24372 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24364.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.checked from OppermannP2.HalfJointImplicitBandRow24372

private theorem row24372 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24372 24380 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24372.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.checked from OppermannP2.HalfJointImplicitBandRow24380

private theorem row24380 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24380 24384 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24380.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.checked from OppermannP2.HalfJointImplicitBandRow24384

private theorem row24384 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24384 24388 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24384.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.checked from OppermannP2.HalfJointImplicitBandRow24388

private theorem row24388 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24388 24392 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24388.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.checked from OppermannP2.HalfJointImplicitBandRow24392

private theorem row24392 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24392 24396 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24392.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.checked from OppermannP2.HalfJointImplicitBandRow24396

private theorem row24396 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24396 24400 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24396.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.checked from OppermannP2.HalfJointImplicitBandRow24400

private theorem row24400 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24400 24404 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24400.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.checked from OppermannP2.HalfJointImplicitBandRow24404

private theorem row24404 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24404 24408 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24404.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.checked from OppermannP2.HalfJointImplicitBandRow24408

private theorem row24408 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24408 24412 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24408.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.checked from OppermannP2.HalfJointImplicitBandRow24412

private theorem row24412 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24412 24416 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24412.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem implicit_mass_22636_through_24416 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 24416 n) : HoldsAt n := by
  by_cases before24356 : (n+1)^128 ≤ 2^24356
  · exact implicit_mass_22636_through_24356 massBound prefixError ⟨score.1,before24356⟩
  by_cases before24364 : (n+1)^128 ≤ 2^24364
  · exact row24356 massBound prefixError ⟨(lt_of_not_ge before24356).le,before24364⟩
  by_cases before24372 : (n+1)^128 ≤ 2^24372
  · exact row24364 massBound prefixError ⟨(lt_of_not_ge before24364).le,before24372⟩
  by_cases before24380 : (n+1)^128 ≤ 2^24380
  · exact row24372 massBound prefixError ⟨(lt_of_not_ge before24372).le,before24380⟩
  by_cases before24384 : (n+1)^128 ≤ 2^24384
  · exact row24380 massBound prefixError ⟨(lt_of_not_ge before24380).le,before24384⟩
  by_cases before24388 : (n+1)^128 ≤ 2^24388
  · exact row24384 massBound prefixError ⟨(lt_of_not_ge before24384).le,before24388⟩
  by_cases before24392 : (n+1)^128 ≤ 2^24392
  · exact row24388 massBound prefixError ⟨(lt_of_not_ge before24388).le,before24392⟩
  by_cases before24396 : (n+1)^128 ≤ 2^24396
  · exact row24392 massBound prefixError ⟨(lt_of_not_ge before24392).le,before24396⟩
  by_cases before24400 : (n+1)^128 ≤ 2^24400
  · exact row24396 massBound prefixError ⟨(lt_of_not_ge before24396).le,before24400⟩
  by_cases before24404 : (n+1)^128 ≤ 2^24404
  · exact row24400 massBound prefixError ⟨(lt_of_not_ge before24400).le,before24404⟩
  by_cases before24408 : (n+1)^128 ≤ 2^24408
  · exact row24404 massBound prefixError ⟨(lt_of_not_ge before24404).le,before24408⟩
  by_cases before24412 : (n+1)^128 ≤ 2^24412
  · exact row24408 massBound prefixError ⟨(lt_of_not_ge before24408).le,before24412⟩
  exact row24412 massBound prefixError ⟨(lt_of_not_ge before24412).le,score.2⟩

#print axioms implicit_mass_22636_through_24416

end OppermannP2.HalfJoint.ImplicitJoint
