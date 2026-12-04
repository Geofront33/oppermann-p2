import OppermannP2.HalfTerminalQuadraticStockContinuation
import OppermannP2.HalfTerminalQuadraticStock64PrefixStages
import OppermannP2.HalfTerminalQuadraticStock64TailArchivedStages

/-! The archived endpoint starts the continuation for every admissible height row. -/

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns (PackedState)
open ExtendedCover (stock64_prefixStageAnchor)
open Rebate800WideRows.Stock64TailStages (lateArchive)

set_option Elab.async false

noncomputable abbrev archivedSeamWords : PackedState := Rebate800OrdinaryScanReads2334To2336.packed

theorem archived_seam_state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.State n A lo 2336 archivedSeamWords.read :=
  (state_iff_stock (by decide)).mpr
    ((lateArchive stock64_prefixStageAnchor.2).2.1 large fits band scope side)

theorem continuation_late {j : ℕ} (fromSeam : seam ≤ j) : terminalHigh < 5*(plan.group j).score := by
  have monotone := plan.level_mono (Nat.succ_le_succ fromSeam)
  rw [←plan.score_succ,←plan.score_succ] at monotone
  exact (show terminalHigh < 5*(plan.group seam).score by decide).trans_le (Nat.mul_le_mul_left 5 monotone)

#print axioms archived_seam_state

end OppermannP2.HalfTerminalQuadratic.StockContinuation
