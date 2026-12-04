import OppermannP2.HalfJointImplicitMassThrough23388
import OppermannP2.HalfJointImplicitBandRow23388
import OppermannP2.HalfJointImplicitBandRow23444
import OppermannP2.HalfJointImplicitBandRow23500
import OppermannP2.HalfJointImplicitBandRow23552
import OppermannP2.HalfJointImplicitBandRow23604
import OppermannP2.HalfJointImplicitBandRow23652
import OppermannP2.HalfJointImplicitBandRow23696
import OppermannP2.HalfJointImplicitBandRow23740
import OppermannP2.HalfJointImplicitBandRow23780
import OppermannP2.HalfJointImplicitBandRow23820
import OppermannP2.HalfJointImplicitBandRow23856
import OppermannP2.HalfJointImplicitBandRow23892

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.checked from OppermannP2.HalfJointImplicitBandRow23388

private theorem row23388 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23388 23444 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23388.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.checked from OppermannP2.HalfJointImplicitBandRow23444

private theorem row23444 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23444 23500 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23444.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.checked from OppermannP2.HalfJointImplicitBandRow23500

private theorem row23500 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23500 23552 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23500.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.checked from OppermannP2.HalfJointImplicitBandRow23552

private theorem row23552 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23552 23604 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23552.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.checked from OppermannP2.HalfJointImplicitBandRow23604

private theorem row23604 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23604 23652 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23604.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.checked from OppermannP2.HalfJointImplicitBandRow23652

private theorem row23652 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23652 23696 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23652.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.checked from OppermannP2.HalfJointImplicitBandRow23696

private theorem row23696 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23696 23740 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23696.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.checked from OppermannP2.HalfJointImplicitBandRow23740

private theorem row23740 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23740 23780 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23740.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.checked from OppermannP2.HalfJointImplicitBandRow23780

private theorem row23780 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23780 23820 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23780.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.checked from OppermannP2.HalfJointImplicitBandRow23820

private theorem row23820 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23820 23856 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23820.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.checked from OppermannP2.HalfJointImplicitBandRow23856

private theorem row23856 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23856 23892 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23856.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.checked from OppermannP2.HalfJointImplicitBandRow23892

private theorem row23892 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23892 23928 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23892.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem implicit_mass_22636_through_23928 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 23928 n) : HoldsAt n := by
  by_cases before23388 : (n+1)^128 ≤ 2^23388
  · exact implicit_mass_22636_through_23388 massBound prefixError ⟨score.1,before23388⟩
  by_cases before23444 : (n+1)^128 ≤ 2^23444
  · exact row23388 massBound prefixError ⟨(lt_of_not_ge before23388).le,before23444⟩
  by_cases before23500 : (n+1)^128 ≤ 2^23500
  · exact row23444 massBound prefixError ⟨(lt_of_not_ge before23444).le,before23500⟩
  by_cases before23552 : (n+1)^128 ≤ 2^23552
  · exact row23500 massBound prefixError ⟨(lt_of_not_ge before23500).le,before23552⟩
  by_cases before23604 : (n+1)^128 ≤ 2^23604
  · exact row23552 massBound prefixError ⟨(lt_of_not_ge before23552).le,before23604⟩
  by_cases before23652 : (n+1)^128 ≤ 2^23652
  · exact row23604 massBound prefixError ⟨(lt_of_not_ge before23604).le,before23652⟩
  by_cases before23696 : (n+1)^128 ≤ 2^23696
  · exact row23652 massBound prefixError ⟨(lt_of_not_ge before23652).le,before23696⟩
  by_cases before23740 : (n+1)^128 ≤ 2^23740
  · exact row23696 massBound prefixError ⟨(lt_of_not_ge before23696).le,before23740⟩
  by_cases before23780 : (n+1)^128 ≤ 2^23780
  · exact row23740 massBound prefixError ⟨(lt_of_not_ge before23740).le,before23780⟩
  by_cases before23820 : (n+1)^128 ≤ 2^23820
  · exact row23780 massBound prefixError ⟨(lt_of_not_ge before23780).le,before23820⟩
  by_cases before23856 : (n+1)^128 ≤ 2^23856
  · exact row23820 massBound prefixError ⟨(lt_of_not_ge before23820).le,before23856⟩
  by_cases before23892 : (n+1)^128 ≤ 2^23892
  · exact row23856 massBound prefixError ⟨(lt_of_not_ge before23856).le,before23892⟩
  exact row23892 massBound prefixError ⟨(lt_of_not_ge before23892).le,score.2⟩

#print axioms implicit_mass_22636_through_23928

end OppermannP2.HalfJoint.ImplicitJoint
