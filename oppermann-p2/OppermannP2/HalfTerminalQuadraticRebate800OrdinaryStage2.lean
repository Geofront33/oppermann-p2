import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage1
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage2Data

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage2

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage2Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := ⟨PackedUnitTruncation.MarkZero1601.hard,Rebate800OrdinaryStage1Data.savedWords⟩
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 1)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 1 previous highWords overrides := by
  intro m lower upper up
  interval_cases m <;> cases up
  · checkHigh 4 false
  · checkHigh 4 true
  · checkHigh 5 false
  · checkHigh 5 true
  · checkHigh 6 false
  · checkHigh 6 true
  · checkHigh 7 false
  · checkHigh 7 true

private def input := prepare hardCheck highCheck

local macro "checkMarks " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary marks" (some (savedWords $m $up))⟩)

private theorem columns : ∀ m < 4,∀ up, checkColumn (input.withNeighbor (packed.marks (m-1) up))
    m up (pieces m up) (packed.marks m up) := by
  intro m small up
  interval_cases m <;> cases up
  · checkMarks 0 false
  · checkMarks 0 true
  · checkMarks 1 false
  · checkMarks 1 true
  · checkMarks 2 false
  · checkMarks 2 true
  · checkMarks 3 false
  · checkMarks 3 true

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 2 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage1.first_state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage2
