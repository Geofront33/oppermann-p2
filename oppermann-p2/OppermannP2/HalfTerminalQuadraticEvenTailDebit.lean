import OppermannP2.HalfTerminalQuadraticEvenTailWords
import OppermannP2.HalfTerminalQuadraticBankFees
import OppermannP2.Analytic.CompactThetaVerified

/-! The actual marked fee of the high suffix in the narrow row. -/

namespace OppermannP2.HalfTerminalQuadratic.EvenSeed

open Finset LegendreP2 LegendreP2.FiniteSieve
open Filter Topology LegendreP2.Cutpoints
open LegendreP2.DusartReduction (D mertens tolerance)
open LegendreP2.MarkBuckets (bucket)
open HalfJoint (localFee sum_localFee «width» grossWord)
open SievePointwise (halfSupport)
open ExplicitPrimeEstimates (reciprocalRadius canonical_reciprocal_bound reciprocal_difference)
open private radius_le_inverse_cube from OppermannP2.Analytic.ExplicitPrimeEstimates
open private score_members fee_buckets physical_bucket from OppermannP2.HalfTerminalQuadraticRowCost
open private split_bucket disjoint_bucket from OppermannP2.HalfTerminalQuadraticBankFees
open private edge_mono from OppermannP2.HalfTerminalQuadraticPrimeCost

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 0

private theorem high_estimate {x : ℝ} (lo : edge (26500:ℕ) ≤ x) :
    |D x-mertens|≤(2:ℝ)*tolerance x := by
  have height : (2:ℝ)≤edge (26500:ℕ) := calc
    _ = (2:ℝ)^(1:ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have boundary : 143 ≤ Real.log (edge (26500:ℕ)) := by
    rw [edge,Real.log_rpow (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  have lg : 143 ≤ Real.log x :=
    boundary.trans (Real.log_le_log ((by norm_num : (0:ℝ)<2).trans_le height) lo)
  have theta := CompactThetaCount.theta4
  have converges := (canonical_reciprocal_bound theta).1
  have lim : Tendsto (fun y : ℝ => |D y-D x|) atTop (𝓝 |mertens-D x|) :=
    (continuous_abs.continuousAt.tendsto).comp (converges.sub tendsto_const_nhds)
  have bound := le_of_tendsto lim ((eventually_ge_atTop x).mono (fun y hy=>
    reciprocal_difference theta (height.trans lo) (by linarith only [lg]) hy))
  rw [abs_sub_comm] at bound
  refine bound.trans ((radius_le_inverse_cube (L₀:=143) (by norm_num) lg (by norm_num : _ ≤ (2/5:ℝ))).trans_eq ?_)
  unfold tolerance
  ring

theorem checked_tail_debit : suffixAt 27559 2782 2 tailWord = 4935247431 := by decide +kernel

/-- A self-contained aggregate for the 2782 high fee buckets. -/
theorem first_narrow_tail_debit {n A : ℕ} (band : InFiniteScore 30812 30813 n) :
    (∑ p ∈ bucket 27559 30341,
      (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤ 4935247431 := by
  have actual : (∑ p ∈ bucket 27559 30341,
        (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤
      ∑ p ∈ bucket 27559 30341,(tailWord (smallScore p):ℝ)/p := by
    apply sum_le_sum
    intro p hp
    obtain ⟨prime,lo,hi⟩ := score_members.mp hp
    have q := tail_words_sound (A:=A) band prime lo hi
    apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
    convert q using 1
    ring
  have beforeEdge : edge (26500:ℕ) ≤ edge (27559:ℕ) := edge_mono (by norm_num)
  have outer := suffixAt_sound 27559 2782 2 tailWord (by decide)
    (fun _ hx=>high_estimate (beforeEdge.trans hx))
  rw [←fee_buckets,show (27559+2782:ℕ)=30341 from rfl,checked_tail_debit] at outer
  exact actual.trans outer

theorem first_narrow_of_split_debit {n cut cost tailCost : ℕ} (band : InFiniteScore 30812 30813 n)
    (head : 1602 ≤ cut) (tail : cut ≤ 30341)
    (middle : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (∑ p ∈ bucket 1602 cut,
        (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤ cost)
    (suffix : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (∑ p ∈ bucket cut 30341,
        (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤ tailCost)
    (positive : 832695128+(cost+tailCost)+17200001 < grossWord (baseWord 30812) 30813 30341) :
    HoldsAt n := by
  apply holdsAt_of_sharp_terminal_mark (cost:=832695128+(cost+tailCost))
    (by decide) (by decide) (by decide) band _ positive
  intro A side
  have inside : ∀ m ∈ halfSupport n A (5793:ℕ), 0 < m := fun m hm=>
    (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  simp only [Nat.reduceMul,Nat.reduceSub]
  rw [show (5793:ℝ)=((5793:ℕ):ℝ) by norm_num,
    sum_localFee n A 5793 (61626:ℕ) (30341:ℕ) inside,mul_sum,sum_div,physical_bucket,
    split_bucket (a:=1600) (b:=1602) (c:=30341) (by decide) (by decide),
    sum_union (disjoint_bucket 1600 1602 30341),split_bucket head tail,
    sum_union (disjoint_bucket 1602 cut 30341)]
  have total := add_le_add (first_narrow_head_debit (A:=A) band)
    (add_le_add (middle A side) (suffix A side))
  simpa only [Nat.cast_add,Nat.cast_ofNat] using total

/-- The remaining mark debit in the first narrow row is the middle range only. -/
theorem first_narrow_of_middle_debit {n : ℕ} (band : InFiniteScore 30812 30813 n)
    (middle : ∀ A, A=n^2 ∨ A=n*(n+1) →
      (∑ p ∈ bucket 1602 27559,
        (Grid.Q:ℝ)/«width» n*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ)) ≤ 545733484325) :
    HoldsAt n :=
  first_narrow_of_split_debit (cut:=27559) (cost:=545733484325) (tailCost:=4935247431) band
    (by decide) (by decide) middle
    (fun A _=>by simpa only [Nat.cast_ofNat] using first_narrow_tail_debit (A:=A) band)
    (by decide +kernel)

#print axioms checked_tail_debit
#print axioms first_narrow_tail_debit
#print axioms first_narrow_of_middle_debit

end OppermannP2.HalfTerminalQuadratic.EvenSeed
