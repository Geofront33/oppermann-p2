import OppermannP2.Analytic.FinalExtendedReduction
import OppermannP2.HalfTerminalQuadraticStock64PrefixStages

/-! Reuse existing physical head observations in the new row geometry. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover

open LegendreP2 LegendreP2.FiniteSieve
open Cutpoints (edge)
open Rebate800WideRows (checkHeadQuote read_archived_head wide_inputs)
open Rebate800Schedule (headSlot)

set_option Elab.async false

theorem quote_of_archived_head {i : Fin 99} {n A p j fee : ℕ}
    (inside : InFiniteScore (rowAt i).lo (rowAt i).hi n)
    (side : A=n^2 ∨ A=n*(n+1)) (prime : p.Prime) (rough : 5793 ≤ p)
    (last : (p:ℝ) < edge ((rowAt i).hi-400:ℕ))
    (first : 1600 ≤ smallScore p) (early : smallScore p < 5633)
    (priced : checkHeadQuote (rowAt i).lo (rowAt i).hi (smallScore p) j fee = true) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*(rowAt i).hi:ℕ)
      ((rowAt i).hi-400:ℕ)/((rowAt i).hi-400:ℕ) ≤ fee := by
  obtain ⟨lower, order, upper, _, _⟩ := rowAt_bounds i
  have slot : headSlot (smallScore p) < 1929 := by
    unfold headSlot
    split_ifs <;> omega
  obtain ⟨words, physical, checks⟩ := stock64_prefixStageAnchor.1
    (wide_inputs lower inside) (by omega) inside upper side (headSlot (smallScore p))
    (Nat.zero_le _) slot
  obtain ⟨slot, offset, words, within, before, readable, physical, offer⟩ :=
    read_archived_head physical (checks.head _ first (by omega) rfl) priced
  exact Rebate800WideRows.quote_of_readable lower order.le upper prime rough last
    within before readable physical offer

#print axioms quote_of_archived_head

end OppermannP2.HalfTerminalQuadratic.ExtendedCover
