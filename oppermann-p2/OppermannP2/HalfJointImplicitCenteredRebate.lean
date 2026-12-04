import OppermannP2.HalfJointImplicitBandCentered
import OppermannP2.HalfTerminalQuadraticCenteredSharper

/-! Use the verified prime-mass rebate with the existing centered integer debit. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.Band

open Finset LegendreP2 LegendreP2.FiniteSieve Joint.Packed
open Cutpoints (edge)
open MarkBuckets (bucket)
open Joint (marked)
open HalfGreaves (peakWeight)
open SievePointwise (halfSupport)
open SimdWords (digit)
open ImplicitGroups (MassEdgeBound)
open HalfTerminalFive (centeredDebitFrom)
open HalfTerminalQuadratic (rebated_rough15_cost)
open private prime_bucket from OppermannP2.HalfJointImplicitBandCentered

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 450000

private theorem reciprocal_with_rebate {Y units : ℕ} (large : 4096≤Y) (cap : units≤222)
    (fee : ℕ → ℕ) :
    (∑ p∈bucket 1920 Y,(fee (smallScore p):ℝ)/p) + (units:ℝ)/10000000*fee 4095 ≤
      centeredDebitFrom 1920 Y fee := by
  have size : (units:ℝ)/10000000 ≤ 222/10000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast cap) (by norm_num)
  have cost := rebated_rough15_cost (rebate:=(units:ℝ)/10000000)
    (by positivity) size (K:=Y-3200) (by omega) fee
  rw [show 3200+(Y-3200)=Y by omega] at cost
  exact cost

attribute [local irreducible] centeredDebitFrom

private theorem marked_word_with_rebate {n A J Y Q marks units : ℕ} (live : 4096≤Y)
    (cap : units≤222) (fee : ℕ → ℕ)
    (debit : centeredDebitFrom 1920 Y fee ≤ marks + units*fee 4095/10000000)
    (quotes : ∀ p : ℕ, p.Prime → 2^15 ≤ p → (p:ℝ)<edge Y →
      (p:ℝ)*((Q:ℝ)/HalfJoint.«width» n)*localFee n A p (2^15) J Y/Y ≤ fee (smallScore p)) :
    (Q:ℝ)/HalfJoint.«width» n*(∑ m∈halfSupport n A ((2:ℝ)^15),peakWeight n A m*marked J Y m)/Y ≤
      marks := by
  have rebate := reciprocal_with_rebate live cap fee
  have rounding : ((units*fee 4095/10000000:ℕ):ℝ) ≤ (units:ℝ)/10000000*fee 4095 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<10000000)).mpr
    exact_mod_cast (Nat.div_mul_le_self (units*fee 4095) 10000000)
  have total : (centeredDebitFrom 1920 Y fee:ℝ) ≤ ((marks+units*fee 4095/10000000:ℕ):ℝ) := by
    exact_mod_cast debit
  rw [Nat.cast_add] at total
  have bound : (∑ p∈bucket 1920 Y,(fee (smallScore p):ℝ)/p) ≤ marks :=
    (add_le_add_iff_right _).mp (rebate.trans (total.trans (add_le_add le_rfl rounding)))
  rw [show (2:ℝ)^15=((2^15:ℕ):ℝ) by norm_num]
  have positive (m : ℕ) (hm : m∈halfSupport n A ((2^15:ℕ):ℝ)) : 0 < m :=
    (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1
  rw [sum_localFee n A (2^15) J Y positive,mul_sum,sum_div]
  apply le_trans _ bound
  rw [←prime_bucket]
  apply sum_le_sum
  intro p hp
  obtain ⟨below,prime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
  have value := quotes p prime (mem_filter.mp hp).2 (Nat.lt_ceil.mp below)
  apply (le_div_iff₀ (Nat.cast_pos.mpr prime.pos)).mpr
  convert value using 1
  ring

theorem holdsAt_of_rebated_centered_check {G : Geometry} (R : Row G) (massBound : MassEdgeBound)
    {n cap roughCost marks units : ℕ} {states : ℕ → State} {picked price : ℕ → ℕ}
    (rowBand : InFiniteScore G.lo R.hi n) (height : 4096≤R.height) (rebateUnits : units≤222)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (readDebit : centeredDebitFrom 1920 R.height price ≤ marks+units*price 4095/10000000)
    (price_four : ∀ k, price (4*(k/4))=price k)
    (checked : check R states cap picked price 480 ((R.height+3)/4-480)=true)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n := by
  refine holdsAt_of_quotes_with_debit R massBound (price:=price) (picked:=fun k=>picked (4*(k/4)))
    rowBand init steps roughRead ?_ ?_ margin
  · intro k lo high
    have first : 480≤k/4 := by omega
    have last : k/4<480+((R.height+3)/4-480) := by omega
    have quote := List.all_eq_true.mp checked (k/4) (List.mem_range'_1.mpr ⟨first,last⟩)
    exact quote_of_four (price_four k) (of_decide_eq_true quote)
  · intro a bounded
    exact marked_word_with_rebate height rebateUnits price readDebit bounded

#print axioms holdsAt_of_rebated_centered_check

end OppermannP2.HalfJoint.ImplicitJoint.Band
