import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScan2To6
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads6To10

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage7

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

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

end Stage7

namespace Stage8

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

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

end Stage8

namespace Stage9

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26242,.truncation 4⟩, ⟨29480,.truncation 2⟩, ⟨32329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27871,.truncation 3⟩, ⟨31088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26241,.truncation 4⟩, ⟨29474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27865,.truncation 3⟩, ⟨27871,.neighbor⟩, ⟨31081,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26241,.truncation 4⟩, ⟨29474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27865,.truncation 3⟩, ⟨27871,.neighbor⟩, ⟨31081,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26240,.truncation 4⟩, ⟨29474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27865,.truncation 3⟩, ⟨27871,.neighbor⟩, ⟨31081,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage9

namespace Stage10

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26237,.truncation 4⟩, ⟨29477,.truncation 2⟩, ⟨29478,.quadratic (2441135803471084)⟩, ⟨32328,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27868,.truncation 3⟩, ⟨31087,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26236,.truncation 4⟩, ⟨29470,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33128,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27861,.truncation 3⟩, ⟨27868,.neighbor⟩, ⟨31079,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26236,.truncation 4⟩, ⟨29470,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33928,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27861,.truncation 3⟩, ⟨27868,.neighbor⟩, ⟨31079,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26235,.truncation 4⟩, ⟨29470,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27861,.truncation 3⟩, ⟨27868,.neighbor⟩, ⟨31079,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage10

private def plans : List Plan := [⟨Stage7.overrides,Stage7.pieces⟩, ⟨Stage8.overrides,Stage8.pieces⟩, ⟨Stage9.overrides,Stage9.pieces⟩, ⟨Stage10.overrides,Stage10.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 10 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1607 (ordinaryHeadBands% 1607,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 6 Rebate800OrdinaryScan2To6.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 10 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScan2To6.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 6<k) (last : k≤10) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScan2To6.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 6<headSlot k) (high : headSlot k≤10) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 7 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 10 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 7=1607 by decide +kernel] at lower
  rw [show firstHeadScore 10=1610 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1607≤k := lower.trans starts
  have beforeEnd : k<1618 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 7 11 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScan2To6.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads6To10
