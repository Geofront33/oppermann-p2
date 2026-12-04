import OppermannP2.FiniteTerminalStock.OldChordThrough2336
import OppermannP2.FiniteTerminalStock.LateProjectedThrough2400
import OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

/-! Every middle quote follows from the original or continued physical sieve. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2 LegendreP2.FiniteSieve

set_option Elab.async false

theorem middle_quotes (i : Fin 99) {n A p : ℕ}
    (inside : InFiniteScore (rowAt i).lo (rowAt i).hi n)
    (side : A=n^2 ∨ A=n*(n+1)) (prime : p.Prime) (rough : 5793 ≤ p)
    (last : (p:ℝ) < Cutpoints.edge ((rowAt i).hi-400:ℕ))
    (begins : 5633 ≤ smallScore p) (ends : smallScore p < 8705) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*(rowAt i).hi:ℕ)
      ((rowAt i).hi-400:ℕ)/((rowAt i).hi-400:ℕ) ≤ middleFee i (smallScore p) := by
  obtain ⟨lower, order, upper, _, _⟩ := rowAt_bounds i
  obtain ⟨lo, hi, _, _⟩ := middle_stage_range begins ends
  let j := middleStage (smallScore p)
  change 1920 ≤ j at lo
  change j < 2400 at hi
  have large := Rebate800WideRows.wide_inputs lower inside
  have fits : (rowAt i).lo ≤ 33536 := by omega
  by_cases archived : j ≤ 2336
  · obtain ⟨words, state, accepted⟩ := StockContinuation.OldChordThrough2336.covered
      large fits inside upper side lo archived
    exact quote_of_middle_bound inside side prime rough last begins ends state
      (middle_offer_of_observation i begins ends accepted)
  obtain ⟨packed, ⟨words, state, alignment⟩, accepted⟩ := StockContinuation.late_projected_covered large fits inside upper side
    (j:=j) (by omega) (by omega)
  have measured : observeHead j packed.headWords = true := by
    simpa only [StockContinuation.lateProjectedObservation, ite_eq_left hi] using accepted
  apply quote_of_middle_bound inside side prime rough last begins ends state
  unfold rawOffer
  rw [alignment.hard, alignment.marks 0 _ true (by decide)]
  exact middle_offer_of_observation i begins ends measured

#print axioms middle_quotes

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
