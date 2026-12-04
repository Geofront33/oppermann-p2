import OppermannP2.HalfJointImplicitBandRow22636
import OppermannP2.HalfJointImplicitBandRow22700
import OppermannP2.HalfJointImplicitBandRow22764
import OppermannP2.HalfJointImplicitBandRow22828
import OppermannP2.HalfJointImplicitBandRow22892
import OppermannP2.HalfJointImplicitBandRow22956
import OppermannP2.HalfJointImplicitBandRow23020
import OppermannP2.HalfJointImplicitBandRow23076
import OppermannP2.HalfJointImplicitBandRow23140
import OppermannP2.HalfJointImplicitBandRow23204
import OppermannP2.HalfJointImplicitBandRow23268
import OppermannP2.HalfJointImplicitBandRow23328

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.checked from OppermannP2.HalfJointImplicitBandRow22636

private theorem row22636 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 22636 22700 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22636.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.checked from OppermannP2.HalfJointImplicitBandRow22700

private theorem row22700 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 22700 22764 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22700.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.checked from OppermannP2.HalfJointImplicitBandRow22764

private theorem row22764 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 22764 22828 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22764.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.checked from OppermannP2.HalfJointImplicitBandRow22828

private theorem row22828 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 22828 22892 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22828.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.checked from OppermannP2.HalfJointImplicitBandRow22892

private theorem row22892 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 22892 22956 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22892.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.checked from OppermannP2.HalfJointImplicitBandRow22956

private theorem row22956 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 22956 23020 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row22956.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.checked from OppermannP2.HalfJointImplicitBandRow23020

private theorem row23020 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23020 23076 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23020.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.checked from OppermannP2.HalfJointImplicitBandRow23076

private theorem row23076 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23076 23140 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23076.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.checked from OppermannP2.HalfJointImplicitBandRow23140

private theorem row23140 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23140 23204 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23140.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.checked from OppermannP2.HalfJointImplicitBandRow23204

private theorem row23204 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23204 23268 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23204.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.checked from OppermannP2.HalfJointImplicitBandRow23268

private theorem row23268 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23268 23328 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23268.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.checked from OppermannP2.HalfJointImplicitBandRow23328

private theorem row23328 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23328 23388 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23328.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem implicit_mass_22636_through_23388 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 23388 n) : HoldsAt n := by
  by_cases before22700 : (n+1)^128 ≤ 2^22700
  · exact row22636 massBound prefixError ⟨score.1,before22700⟩
  by_cases before22764 : (n+1)^128 ≤ 2^22764
  · exact row22700 massBound prefixError ⟨(lt_of_not_ge before22700).le,before22764⟩
  by_cases before22828 : (n+1)^128 ≤ 2^22828
  · exact row22764 massBound prefixError ⟨(lt_of_not_ge before22764).le,before22828⟩
  by_cases before22892 : (n+1)^128 ≤ 2^22892
  · exact row22828 massBound prefixError ⟨(lt_of_not_ge before22828).le,before22892⟩
  by_cases before22956 : (n+1)^128 ≤ 2^22956
  · exact row22892 massBound prefixError ⟨(lt_of_not_ge before22892).le,before22956⟩
  by_cases before23020 : (n+1)^128 ≤ 2^23020
  · exact row22956 massBound prefixError ⟨(lt_of_not_ge before22956).le,before23020⟩
  by_cases before23076 : (n+1)^128 ≤ 2^23076
  · exact row23020 massBound prefixError ⟨(lt_of_not_ge before23020).le,before23076⟩
  by_cases before23140 : (n+1)^128 ≤ 2^23140
  · exact row23076 massBound prefixError ⟨(lt_of_not_ge before23076).le,before23140⟩
  by_cases before23204 : (n+1)^128 ≤ 2^23204
  · exact row23140 massBound prefixError ⟨(lt_of_not_ge before23140).le,before23204⟩
  by_cases before23268 : (n+1)^128 ≤ 2^23268
  · exact row23204 massBound prefixError ⟨(lt_of_not_ge before23204).le,before23268⟩
  by_cases before23328 : (n+1)^128 ≤ 2^23328
  · exact row23268 massBound prefixError ⟨(lt_of_not_ge before23268).le,before23328⟩
  exact row23328 massBound prefixError ⟨(lt_of_not_ge before23328).le,score.2⟩

#print axioms implicit_mass_22636_through_23388

end OppermannP2.HalfJoint.ImplicitJoint
