import OppermannP2.HalfJointImplicitMassThrough23928
import OppermannP2.HalfJointImplicitBandRow23928
import OppermannP2.HalfJointImplicitBandRow23960
import OppermannP2.HalfJointImplicitBandRow23992
import OppermannP2.HalfJointImplicitBandRow24020
import OppermannP2.HalfJointImplicitBandRow24048
import OppermannP2.HalfJointImplicitBandRow24072
import OppermannP2.HalfJointImplicitBandRow24096
import OppermannP2.HalfJointImplicitBandRow24120
import OppermannP2.HalfJointImplicitBandRow24140
import OppermannP2.HalfJointImplicitBandRow24160
import OppermannP2.HalfJointImplicitBandRow24180
import OppermannP2.HalfJointImplicitBandRow24200

namespace OppermannP2.HalfJoint.ImplicitJoint

open HalfGreaves (MarkPrefixBound)
open ImplicitGroups (MassEdgeBound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.checked from OppermannP2.HalfJointImplicitBandRow23928

private theorem row23928 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23928 23960 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23928.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.checked from OppermannP2.HalfJointImplicitBandRow23960

private theorem row23960 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23960 23992 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23960.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.checked from OppermannP2.HalfJointImplicitBandRow23992

private theorem row23992 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 23992 24020 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row23992.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.checked from OppermannP2.HalfJointImplicitBandRow24020

private theorem row24020 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24020 24048 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24020.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.checked from OppermannP2.HalfJointImplicitBandRow24048

private theorem row24048 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24048 24072 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24048.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.checked from OppermannP2.HalfJointImplicitBandRow24072

private theorem row24072 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24072 24096 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24072.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.checked from OppermannP2.HalfJointImplicitBandRow24096

private theorem row24096 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24096 24120 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24096.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.checked from OppermannP2.HalfJointImplicitBandRow24120

private theorem row24120 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24120 24140 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24120.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.checked from OppermannP2.HalfJointImplicitBandRow24140

private theorem row24140 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24140 24160 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24140.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.checked from OppermannP2.HalfJointImplicitBandRow24160

private theorem row24160 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24160 24180 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24160.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.checked from OppermannP2.HalfJointImplicitBandRow24180

private theorem row24180 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24180 24200 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24180.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

open private OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.checked from OppermannP2.HalfJointImplicitBandRow24200

private theorem row24200 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n : ℕ} (score : InFiniteScore 24200 24216 n) : HoldsAt n := by
  refine Band.holdsAt_of_check_of_mass OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.physical massBound prefixError
    (states:=Prefix672.traceThrough672.state) (picked:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.picked) (price:=OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.price)
    score Prefix672.trace_started ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.rough_checked
    OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.marks_checked ?_ OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.checked OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.margin.2
  · intro j hj
    simpa only [Nat.zero_add] using Prefix672.traceThrough672.step j hj
  · intro k
    unfold OppermannP2.HalfJoint.ImplicitJoint.CheckedBand.Row24200.price
    rw [Nat.mul_div_cancel_left _ (by decide)]

theorem implicit_mass_22636_through_24216 (massBound : MassEdgeBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (score : InFiniteScore 22636 24216 n) : HoldsAt n := by
  by_cases before23928 : (n+1)^128 ≤ 2^23928
  · exact implicit_mass_22636_through_23928 massBound prefixError ⟨score.1,before23928⟩
  by_cases before23960 : (n+1)^128 ≤ 2^23960
  · exact row23928 massBound prefixError ⟨(lt_of_not_ge before23928).le,before23960⟩
  by_cases before23992 : (n+1)^128 ≤ 2^23992
  · exact row23960 massBound prefixError ⟨(lt_of_not_ge before23960).le,before23992⟩
  by_cases before24020 : (n+1)^128 ≤ 2^24020
  · exact row23992 massBound prefixError ⟨(lt_of_not_ge before23992).le,before24020⟩
  by_cases before24048 : (n+1)^128 ≤ 2^24048
  · exact row24020 massBound prefixError ⟨(lt_of_not_ge before24020).le,before24048⟩
  by_cases before24072 : (n+1)^128 ≤ 2^24072
  · exact row24048 massBound prefixError ⟨(lt_of_not_ge before24048).le,before24072⟩
  by_cases before24096 : (n+1)^128 ≤ 2^24096
  · exact row24072 massBound prefixError ⟨(lt_of_not_ge before24072).le,before24096⟩
  by_cases before24120 : (n+1)^128 ≤ 2^24120
  · exact row24096 massBound prefixError ⟨(lt_of_not_ge before24096).le,before24120⟩
  by_cases before24140 : (n+1)^128 ≤ 2^24140
  · exact row24120 massBound prefixError ⟨(lt_of_not_ge before24120).le,before24140⟩
  by_cases before24160 : (n+1)^128 ≤ 2^24160
  · exact row24140 massBound prefixError ⟨(lt_of_not_ge before24140).le,before24160⟩
  by_cases before24180 : (n+1)^128 ≤ 2^24180
  · exact row24160 massBound prefixError ⟨(lt_of_not_ge before24160).le,before24180⟩
  by_cases before24200 : (n+1)^128 ≤ 2^24200
  · exact row24180 massBound prefixError ⟨(lt_of_not_ge before24180).le,before24200⟩
  exact row24200 massBound prefixError ⟨(lt_of_not_ge before24200).le,score.2⟩

#print axioms implicit_mass_22636_through_24216

end OppermannP2.HalfJoint.ImplicitJoint
