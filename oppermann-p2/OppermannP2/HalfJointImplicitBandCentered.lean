import OppermannP2.HalfJointImplicitBandPrices
import OppermannP2.HalfTerminalFiveCenteredCost

/-! Use centered directed reciprocal sums with the checked rough-15 trace. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.Band

open Finset LegendreP2 LegendreP2.FiniteSieve Joint.Packed
open Cutpoints (edge)
open MarkBuckets (bucket)
open Joint (marked)
open HalfGreaves (peakWeight)
open SievePointwise (halfSupport)
open SimdWords (digit)
open ImplicitGroups (MassEdgeBound)
open HalfTerminalFive (centeredDebitFrom centeredDebitFrom_sound)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem prime_bucket {Y : ℕ} :
    (Nat.primesBelow ⌈edge Y⌉₊).filter (fun p => 2^15 ≤ p) = bucket 1920 Y := by
  have cutoff : edge (1920:ℕ)=(2:ℝ)^15 := by
    norm_num [edge,show (1920:ℝ)/128=(15:ℕ) by norm_num,Real.rpow_natCast]
  ext p
  rw [mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,Joint.Packed.bucket_mem,cutoff]
  constructor
  · rintro ⟨⟨high,prime⟩,low⟩
    exact ⟨prime,by exact_mod_cast low,high⟩
  · rintro ⟨prime,low,high⟩
    exact ⟨⟨high,prime⟩,by exact_mod_cast low⟩

theorem centered_marked_word {n A J Y Q : ℕ} (live : 3200 ≤ Y) (f : ℕ → ℕ)
    (quotes : ∀ p : ℕ, p.Prime → 2^15 ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Q:ℝ)/HalfJoint.«width» n)*localFee n A p (2^15) J Y/Y ≤ f (smallScore p)) :
    (Q:ℝ)/HalfJoint.«width» n*(∑ m∈halfSupport n A ((2:ℝ)^15),peakWeight n A m*marked J Y m)/Y ≤
      centeredDebitFrom 1920 Y f := by
  rw [show (2:ℝ)^15=((2^15:ℕ):ℝ) by norm_num]
  have positive (m : ℕ) (hm : m∈halfSupport n A ((2^15:ℕ):ℝ)) : 0 < m :=
    (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  rw [sum_localFee n A (2^15) J Y positive,mul_sum,sum_div]
  apply le_trans _ (centeredDebitFrom_sound (by decide) (by decide) live f)
  rw [←prime_bucket]
  apply sum_le_sum
  intro p hp
  obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have value := quotes p prime (mem_filter.mp hp).2 (Nat.lt_ceil.mp below)
  apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
  convert value using 1
  ring

theorem holdsAt_of_centered_check {G : Geometry} (R : Row G) (massBound : MassEdgeBound)
    {n cap roughCost marks : ℕ} {states : ℕ → State} {picked price : ℕ → ℕ}
    (rowBand : InFiniteScore G.lo R.hi n) (height : 3200 ≤ R.height)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (readDebit : centeredDebitFrom 1920 R.height price ≤ marks)
    (price_four : ∀ k, price (4*(k/4))=price k)
    (checked : check R states cap picked price 480 ((R.height+3)/4-480)=true)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n := by
  refine holdsAt_of_quotes_with_debit R massBound (price:=price) (picked:=fun k=>picked (4*(k/4)))
    rowBand init steps roughRead ?_ ?_ margin
  · intro k lo high
    have first : 480 ≤ k/4 := by omega
    have last : k/4<480+((R.height+3)/4-480) := by omega
    have quote := List.all_eq_true.mp checked (k/4) (List.mem_range'_1.mpr ⟨first,last⟩)
    exact quote_of_four (price_four k) (of_decide_eq_true quote)
  · intro a bounded
    exact (centered_marked_word height price bounded).trans (Nat.cast_le.mpr readDebit)

#print axioms centered_marked_word
#print axioms holdsAt_of_centered_check

end OppermannP2.HalfJoint.ImplicitJoint.Band
