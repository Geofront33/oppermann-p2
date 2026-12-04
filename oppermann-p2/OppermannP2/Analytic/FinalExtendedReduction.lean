import OppermannP2.Analytic.D9ContinuousCoverage
import OppermannP2.Analytic.SchoenfeldJointFiveNarrowExtension
import OppermannP2.HalfTerminalQuadraticCenteredLower
import OppermannP2.HalfTerminalQuadraticCoarseCubicReplay
import OppermannP2.HalfTerminalQuadraticExtendedCover
import OppermannP2.HalfTerminalQuadraticSquareBank
import OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

/-! Reduce the extended finite bridge to bounds on its actual replay words. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover

open Finset LegendreP2 LegendreP2.FiniteSieve
open Cutpoints (edge)
open CoarseCubicSchedule (extendedCount extendedPlan extendedReplay_sound)
open Rebate800WideRows (wide_inputs)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option Elab.async false
set_option exponentiation.threshold 45000

def FeeReads (fees : Fin 99 → ℕ → ℕ) : Prop :=
  ∀ i k, 1600 ≤ k → k < (rowAt i).hi-400 →
    ∃ j offset, j ≤ extendedCount ∧ extendedPlan.level j ≤ k ∧
      feeAddress (rowAt i).lo k offset ≤ terminalHigh ∧
      rawOffer (extendedPlan.replay Rebate800Initial.hard j)
        (feeAddress (rowAt i).lo k offset) ((rowAt i).hi-(rowAt i).lo+offset) ≤
        (((rowAt i).hi-400)*fees i k:ℕ)

def FeeBudgetsWith (fees : Fin 99 → ℕ → ℕ) (debits : Fin 99 → ℕ) : Prop :=
  ∀ i, sharpenedMarkingWord ((rowAt i).hi-400) (fees i) ≤ debits i

abbrev FeeBudgets (fees : Fin 99 → ℕ → ℕ) : Prop :=
  FeeBudgetsWith fees fun i => (rowAt i).debit

def DebitRoom (debits : Fin 99 → ℕ) : Prop :=
  ∀ i, debits i + squareWord (rowAt i).hi <
    HalfJoint.grossWord (baseWord (rowAt i).lo) (rowAt i).hi ((rowAt i).hi-400)

def FeeQuotes (fees : Fin 99 → ℕ → ℕ) : Prop :=
  ∀ i {n A p : ℕ}, InFiniteScore (rowAt i).lo (rowAt i).hi n →
    A=n^2 ∨ A=n*(n+1) → p.Prime → 5793 ≤ p → (p:ℝ) < edge ((rowAt i).hi-400:ℕ) →
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*(rowAt i).hi:ℕ)
      ((rowAt i).hi-400:ℕ)/((rowAt i).hi-400:ℕ) ≤ fees i (smallScore p)

theorem quotes_of_reads {fees : Fin 99 → ℕ → ℕ} (reads : FeeReads fees) : FeeQuotes fees := by
  intro i n A p inside side prime rough last
  obtain ⟨lower, order, upper, _, _⟩ := rowAt_bounds i
  have bucket : p ∈ MarkBuckets.bucket 1600 ((rowAt i).hi-400) := by
    rw [←physical_bucket]
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last,prime⟩,rough⟩
  obtain ⟨j,offset,within,before,readable,offer⟩ := reads i (smallScore p)
    (score_members.mp bucket).2.1 ((BuchstabTwoCut.score_lt_edge prime).mpr last)
  have state := extendedReplay_sound (wide_inputs lower inside) (by omega) inside upper side within
  exact extendedPlan.quote_of_readable lower order.le upper prime rough last within before readable state offer

theorem holdsAt_of_quotes_with_budget {n : ℕ} (band : InFiniteScore 29504 31296 n)
    {fees : Fin 99 → ℕ → ℕ} {debits : Fin 99 → ℕ}
    (budget : FeeBudgetsWith fees debits) (room : DebitRoom debits) (quotes : FeeQuotes fees) : HoldsAt n := by
  obtain ⟨i, inside⟩ := rowAt_cover band
  obtain ⟨lower, order, upper, _, _⟩ := rowAt_bounds i
  apply holdsAt_of_terminal_mark_with_square_trim (trim:=400) (cost:=debits i)
    lower order.le (by omega) (by decide)
    inside (fun big => SquareBank.square_bound big lower order.le upper inside)
  · intro A side
    apply marked_readout_of_fee_total (fees i)
      ((sharpened_bank_fee_total (by omega : 3200 ≤ (rowAt i).hi-400) (fees i)).trans
        (by exact_mod_cast budget i))
      (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
    exact fun p prime rough last => quotes i inside side prime rough last
  · exact room i

theorem target_of_finite_bridge
    (bridgeProof : ∀ {n}, InFiniteScore 29504 31296 n → HoldsAt n) : Target := by
  intro n start
  by_cases early : (n+1)^128 ≤ 2^29504
  · exact HalfJoint.initial_through29504 start early
  by_cases bridge : n < Nat.sqrt (2^489)
  · have square : (n+1)^2 ≤ (2:ℕ)^489 :=
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt bridge) 2).trans (Nat.sqrt_le' _)
    have power := Nat.pow_le_pow_left square 64
    rw [←pow_mul, ←pow_mul] at power
    exact bridgeProof ⟨(lt_of_not_ge early).le,power⟩
  exact D9ContinuousCoverage.holdsAt (D9VerifiedScore.score_lower_of_root (le_of_not_gt bridge))

theorem target_of_quotes_with_budget {fees : Fin 99 → ℕ → ℕ} {debits : Fin 99 → ℕ}
    (budget : FeeBudgetsWith fees debits) (room : DebitRoom debits) (quotes : FeeQuotes fees) : Target :=
  target_of_finite_bridge (fun band => holdsAt_of_quotes_with_budget band budget room quotes)

theorem target_of_quotes {fees : Fin 99 → ℕ → ℕ} (budget : FeeBudgets fees) (quotes : FeeQuotes fees) :
    Target :=
  target_of_quotes_with_budget budget rowAt_room quotes

theorem target_of_fees {fees : Fin 99 → ℕ → ℕ} (budget : FeeBudgets fees) (reads : FeeReads fees) :
    Target :=
  target_of_quotes budget (quotes_of_reads reads)

#print axioms target_of_quotes_with_budget
#print axioms target_of_quotes
#print axioms target_of_fees

end OppermannP2.HalfTerminalQuadratic.ExtendedCover
