import OppermannP2.Analytic.ExtendedArchivedHead
import OppermannP2.HalfTerminalQuadraticStock64Middle
import OppermannP2.HalfTerminalQuadraticStock64Prefix
import OppermannP2.HalfTerminalQuadraticStock64TailBudget

/-! Join the physical fees on three prime-score bands for each of the 99 height rows. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset LegendreP2 LegendreP2.FiniteSieve
open Cutpoints (edge)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option Elab.async false

def feesWith (middleFee : Fin 99 → ℕ → ℕ) (i : Fin 99) (k : ℕ) : ℕ :=
  if k < 5633 then prefixFee i k else if k < tailStart then middleFee i k else tailFee i k

def StockQuotesOn (start stop : ℕ) (fee : Fin 99 → ℕ → ℕ) : Prop :=
  ∀ i {n A p : ℕ}, InFiniteScore (rowAt i).lo (rowAt i).hi n →
    A=n^2 ∨ A=n*(n+1) → p.Prime → 5793 ≤ p → (p:ℝ) < edge ((rowAt i).hi-400:ℕ) →
    start ≤ smallScore p → smallScore p < stop →
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*(rowAt i).hi:ℕ)
      ((rowAt i).hi-400:ℕ)/((rowAt i).hi-400:ℕ) ≤ fee i (smallScore p)

theorem prefix_quotes : StockQuotesOn 1600 5633 prefixFee := by
  intro i n A p inside side prime rough last first early
  exact quote_of_archived_head inside side prime rough last first early
    (prefix_quote_checked i first early)

theorem quotes_of_stock_bands {middleFee : Fin 99 → ℕ → ℕ}
    (middle : StockQuotesOn 5633 tailStart middleFee)
    (tail : StockQuotesOn tailStart 31296 tailFee) : FeeQuotes (feesWith middleFee) := by
  intro i n A p inside side prime rough last
  by_cases early : smallScore p < 5633
  · have bucket : p ∈ MarkBuckets.bucket 1600 ((rowAt i).hi-400) := by
      rw [←physical_bucket]
      exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last, prime⟩, rough⟩
    rw [feesWith, ite_eq_left early]
    exact prefix_quotes i inside side prime rough last (score_members.mp bucket).2.1 early
  rw [feesWith, ite_eq_right early]
  by_cases beforeTail : smallScore p < tailStart
  · rw [ite_eq_left beforeTail]
    exact middle i inside side prime rough last (Nat.le_of_not_gt early) beforeTail
  rw [ite_eq_right beforeTail]
  have score_lt := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have row_hi := (rowAt_bounds i).2.2.1
  exact tail i inside side prime rough last (Nat.le_of_not_gt beforeTail) (by omega)

theorem target_of_stock_bands {middleFee : Fin 99 → ℕ → ℕ} {headCap : Fin 99 → ℕ}
    (head : ∀ i, headCharge (feesWith middleFee i) ≤ headCap i)
    (room : DebitRoom (fun i => headCap i + tailCap i))
    (middle : StockQuotesOn 5633 tailStart middleFee)
    (tail : StockQuotesOn tailStart 31296 tailFee) : Target := by
  apply target_of_quotes_with_budget _ room (quotes_of_stock_bands middle tail)
  intro i
  apply markingWord_of_head_bound i (head i)
  intro k start _
  have late : ¬k < 5633 := by unfold tailStart at start; omega
  rw [feesWith, ite_eq_right late, ite_eq_right (Nat.not_lt.mpr start)]

#print axioms prefix_quotes
#print axioms target_of_stock_bands

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
