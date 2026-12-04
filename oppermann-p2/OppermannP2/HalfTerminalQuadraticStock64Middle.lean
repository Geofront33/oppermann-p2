import OppermannP2.HalfTerminalQuadraticExtendedCover
import OppermannP2.HalfTerminalQuadraticStockContinuation

/-! Middle scores read the unshifted address in a stage determined by the
prime score alone. The same stage certifies all rows. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2 LegendreP2.FiniteSieve
open StockContinuation (plan)

set_option Elab.async false

def middleStage (k : ℕ) : ℕ :=
  if k < 6401 then 1312+(k-3201)/4 else 2112+(k-6401)/8

def firstScore (j : ℕ) : ℕ :=
  if j < 2112 then 3201+4*(j-1312) else 6401+8*(j-2112)

def scoreCount (j : ℕ) : ℕ := if j < 2112 then 4 else 8

theorem middle_stage_range {k : ℕ} (first : 5633 ≤ k) (last : k < 8705) :
    let j := middleStage k
    1920 ≤ j ∧ j < 2400 ∧ firstScore j ≤ k ∧ k < firstScore j+scoreCount j := by
  unfold middleStage
  split_ifs with h
  · dsimp only
    have j_lt : 1312+(k-3201)/4 < 2112 := by omega
    simp only [firstScore, scoreCount, ite_eq_left j_lt]
    omega
  · dsimp only
    have j_ge : ¬2112+(k-6401)/8 < 2112 := by omega
    simp only [firstScore, scoreCount, ite_eq_right j_ge]
    omega

theorem stock_level_eq_firstScore {j : ℕ} (lower : 1920 ≤ j) (upper : j ≤ 2400) :
    plan.level j = firstScore j := by
  change Rebate800Schedule.level (StockContinuation.stockIndex j) = firstScore j
  have same : StockContinuation.stockIndex j = j := by
    unfold StockContinuation.stockIndex
    simp only [ite_eq_left (show j ≤ 2522 by omega)]
  rw [same]
  unfold Rebate800Schedule.level Rebate800Schedule.cutAt Implicit.label ImplicitBlock.pad firstScore
  split_ifs <;> omega

theorem middle_stage_levels {k : ℕ} (first : 5633 ≤ k) (last : k < 8705) :
    plan.level (middleStage k) ≤ k ∧ k < plan.level (middleStage k+1) := by
  obtain ⟨lower, upper, begins, ends⟩ := middle_stage_range first last
  rw [stock_level_eq_firstScore lower (by omega), stock_level_eq_firstScore (by omega) (by omega)]
  refine ⟨begins, ?_⟩
  have step : firstScore (middleStage k+1) =
      firstScore (middleStage k)+scoreCount (middleStage k) := by
    unfold firstScore scoreCount
    split_ifs <;> omega
  rwa [step]

theorem unshifted_address (i : Fin 99) (k : ℕ) :
    feeAddress (rowAt i).lo k 0 = 33537-(rowAt i).lo+k := by
  obtain ⟨_,order,upper,_,_⟩ := rowAt_bounds i
  unfold feeAddress
  omega

theorem quote_of_middle_bound {i : Fin 99} {n A p fee : ℕ} {words : TerminalWords}
    (inside : InFiniteScore (rowAt i).lo (rowAt i).hi n)
    (side : A=n^2 ∨ A=n*(n+1)) (prime : p.Prime) (rough : 5793 ≤ p)
    (last : (p:ℝ) < Cutpoints.edge ((rowAt i).hi-400:ℕ))
    (begins : 5633 ≤ smallScore p) (ends : smallScore p < 8705)
    (physical : plan.State n A (rowAt i).lo (middleStage (smallScore p)) words)
    (offer : rawOffer words (33537-(rowAt i).lo+smallScore p)
        ((rowAt i).hi-(rowAt i).lo) ≤ (((rowAt i).hi-400)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*(rowAt i).hi:ℕ)
      ((rowAt i).hi-400:ℕ)/((rowAt i).hi-400:ℕ) ≤ fee := by
  obtain ⟨lower, order, upper, _, _⟩ := rowAt_bounds i
  have slot := (middle_stage_range begins ends).2.1
  have before := (middle_stage_levels begins ends).1
  rw [← unshifted_address] at offer
  refine plan.quote_of_readable (offset:=0) lower order.le upper prime rough last
    (show middleStage (smallScore p) ≤ StockContinuation.count by
      unfold StockContinuation.count; omega) before ?_ physical ?_
  · rw [unshifted_address]
    unfold terminalHigh
    omega
  · simpa only [Nat.add_zero] using offer

#print axioms middle_stage_levels
#print axioms quote_of_middle_bound

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
