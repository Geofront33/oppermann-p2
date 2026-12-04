import OppermannP2.HalfTerminalQuadraticOrdinaryPackedContinuation
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage2

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage3Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 3 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26283,.truncation 4⟩, ⟨29491,.truncation 2⟩, ⟨29492,.quadratic (2438887252747701)⟩, ⟨32335,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27889,.truncation 3⟩, ⟨31094,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26283,.truncation 4⟩, ⟨29490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33135,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27887,.truncation 3⟩, ⟨27889,.neighbor⟩, ⟨31091,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26283,.truncation 4⟩, ⟨29490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27887,.truncation 3⟩, ⟨27889,.neighbor⟩, ⟨31091,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26282,.truncation 4⟩, ⟨29490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27887,.truncation 3⟩, ⟨27889,.neighbor⟩, ⟨31091,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage3Data


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage3

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage3Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := Rebate800OrdinaryStage2.packed
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 2)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 2 previous highWords overrides := by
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
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 3 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage2.state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage3


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage4Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 4 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864749944109), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778856245991), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29490,.truncation 2⟩, ⟨32334,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30840,.truncation 2⟩, ⟨31093,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33134,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30840,.truncation 2⟩, ⟨31090,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30840,.truncation 2⟩, ⟨31090,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30840,.truncation 2⟩, ⟨31090,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage4Data


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage4

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage4Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := Rebate800OrdinaryStage3.packed
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 3)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 3 previous highWords overrides := by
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
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 4 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage3.state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage4


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage5Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 5 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29233,.truncation 3⟩, ⟨29488,.truncation 2⟩, ⟨32333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27883,.truncation 3⟩, ⟨31092,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29233,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27880,.truncation 3⟩, ⟨27883,.neighbor⟩, ⟨31088,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29233,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27880,.truncation 3⟩, ⟨27883,.neighbor⟩, ⟨31088,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29233,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27880,.truncation 3⟩, ⟨27883,.neighbor⟩, ⟨31088,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage5Data


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage5

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage5Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := Rebate800OrdinaryStage4.packed
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 4)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 4 previous highWords overrides := by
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
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 5 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage4.state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage5


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage6Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 6 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29486,.truncation 2⟩, ⟨32332,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30836,.truncation 2⟩, ⟨31092,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29482,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33132,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30836,.truncation 2⟩, ⟨31087,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29482,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30836,.truncation 2⟩, ⟨31087,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29482,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30836,.truncation 2⟩, ⟨31087,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage6Data


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage6

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage6Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := Rebate800OrdinaryStage5.packed
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 5)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 5 previous highWords overrides := by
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
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 6 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage5.state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage6


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage7Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 7 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29227,.truncation 3⟩, ⟨29484,.truncation 2⟩, ⟨32331,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27878,.truncation 3⟩, ⟨31091,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29227,.truncation 3⟩, ⟨29480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33131,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27873,.truncation 3⟩, ⟨27877,.neighbor⟩, ⟨31085,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29227,.truncation 3⟩, ⟨29480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33931,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27873,.truncation 3⟩, ⟨27877,.neighbor⟩, ⟨31085,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29227,.truncation 3⟩, ⟨29480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27873,.truncation 3⟩, ⟨27877,.neighbor⟩, ⟨31085,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage7Data


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage7

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage7Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := Rebate800OrdinaryStage6.packed
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 6)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 6 previous highWords overrides := by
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
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 7 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage6.state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage7


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage8Data

open OrdinaryPackedRuns (Piece)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (biasWord)

set_option Elab.async false

local macro "ordinary800Word%" column:num : term =>
  `(ordinaryRebateColumn% 8 18 $column)

def highWords : ℕ → Bool → ℕ
  | 4, true => ordinary800Word% 0
  | 4, false => ordinary800Word% 1
  | 5, true => ordinary800Word% 2
  | 5, false => ordinary800Word% 3
  | 6, true => ordinary800Word% 4
  | 6, false => ordinary800Word% 5
  | 7, true => ordinary800Word% 6
  | 7, false => ordinary800Word% 7
  | _, _ => 0

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []


def savedWords : ℕ → Bool → ℕ
  | 0, true => ordinary800Word% 8
  | 0, false => ordinary800Word% 9
  | 1, true => ordinary800Word% 10
  | 1, false => ordinary800Word% 11
  | 2, true => ordinary800Word% 12
  | 2, false => ordinary800Word% 13
  | 3, true => ordinary800Word% 14
  | 3, false => ordinary800Word% 15
  | _, _ => 0

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26247,.truncation 4⟩, ⟨29482,.truncation 2⟩, ⟨32330,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27874,.truncation 3⟩, ⟨31090,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26246,.truncation 4⟩, ⟨29477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33130,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27869,.truncation 3⟩, ⟨27874,.neighbor⟩, ⟨31083,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26246,.truncation 4⟩, ⟨29477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27869,.truncation 3⟩, ⟨27874,.neighbor⟩, ⟨31083,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26245,.truncation 4⟩, ⟨29477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27869,.truncation 3⟩, ⟨27874,.neighbor⟩, ⟨31083,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def hardWords : Pair := ⟨ordinary800Word% 16 - biasWord 34176,ordinary800Word% 17 - biasWord 34176⟩

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage8Data


namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage8

open LegendreP2 LegendreP2.FiniteSieve
open OrdinaryPackedRuns
open Rebate800OrdinaryStage8Data

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def previous : PackedState := Rebate800OrdinaryStage7.packed
def packed : PackedState := ⟨hardWords,savedWords⟩

private theorem hardCheck : Simd.stage HardReplay.ops terminalHigh (Rebate800Schedule.group 7)
    previous.hardWords=some packed.hardWords :=
  checkRebate800Lower% "ordinary hard transition" (some packed.hardWords)

local macro "checkHigh " m:num up:term : tactic =>
  `(tactic| exact ⟨by decide +kernel, checkRebate800Lower% "ordinary high child" (some (highWords $m $up))⟩)

private theorem highCheck : HighChecked 7 previous highWords overrides := by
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
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 8 packed.read :=
  state_of_receipt hardCheck highCheck columns (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    large fits band scope side (Rebate800OrdinaryStage7.state large fits band scope side)

#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryStage8
