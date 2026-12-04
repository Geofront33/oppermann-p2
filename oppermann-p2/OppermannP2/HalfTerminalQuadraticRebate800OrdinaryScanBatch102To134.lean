import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch70To102
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads102To104

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage103

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25857,.truncation 4⟩, ⟨29274,.truncation 2⟩, ⟨32235,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27571,.truncation 3⟩, ⟨30976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25854,.truncation 4⟩, ⟨29195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33035,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27504,.truncation 3⟩, ⟨27571,.neighbor⟩, ⟨30897,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25851,.truncation 4⟩, ⟨29195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33835,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27504,.truncation 3⟩, ⟨27571,.neighbor⟩, ⟨30897,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25849,.truncation 4⟩, ⟨29195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27504,.truncation 3⟩, ⟨27571,.neighbor⟩, ⟨30897,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage103

namespace Stage104

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25844,.truncation 4⟩, ⟨29271,.truncation 2⟩, ⟨32234,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27568,.truncation 3⟩, ⟨30975,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25840,.truncation 4⟩, ⟨29192,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33034,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27493,.truncation 3⟩, ⟨27568,.neighbor⟩, ⟨30894,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25836,.truncation 4⟩, ⟨29192,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27493,.truncation 3⟩, ⟨27568,.neighbor⟩, ⟨30894,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25832,.truncation 4⟩, ⟨29192,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27493,.truncation 3⟩, ⟨27568,.neighbor⟩, ⟨30894,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage104

private def plans : List Plan := [⟨Stage103.overrides,Stage103.pieces⟩, ⟨Stage104.overrides,Stage104.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 104 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1703 (ordinaryHeadBands% 1703,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 102 Rebate800OrdinaryScanBatch70To102.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 104 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch70To102.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 102<k) (last : k≤104) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch70To102.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 102<headSlot k) (high : headSlot k≤104) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 103 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 104 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 103=1703 by decide +kernel] at lower
  rw [show firstHeadScore 104=1704 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1703≤k := lower.trans starts
  have beforeEnd : k<1712 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 103 105 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanBatch70To102.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads102To104

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads104To106

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage105

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25789,.truncation 4⟩, ⟨29269,.truncation 2⟩, ⟨32233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27564,.truncation 3⟩, ⟨30974,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25777,.truncation 4⟩, ⟨29189,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27493,.truncation 3⟩, ⟨27564,.neighbor⟩, ⟨30893,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25773,.truncation 4⟩, ⟨29189,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27493,.truncation 3⟩, ⟨27564,.neighbor⟩, ⟨30893,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25769,.truncation 4⟩, ⟨29189,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27493,.truncation 3⟩, ⟨27564,.neighbor⟩, ⟨30893,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage105

namespace Stage106

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25835,.truncation 4⟩, ⟨29267,.truncation 2⟩, ⟨32232,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27561,.truncation 3⟩, ⟨30973,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25831,.truncation 4⟩, ⟨29186,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33032,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27493,.truncation 3⟩, ⟨27561,.neighbor⟩, ⟨30891,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25827,.truncation 4⟩, ⟨29186,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33832,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27493,.truncation 3⟩, ⟨27561,.neighbor⟩, ⟨30891,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25822,.truncation 4⟩, ⟨29186,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27493,.truncation 3⟩, ⟨27561,.neighbor⟩, ⟨30891,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage106

private def plans : List Plan := [⟨Stage105.overrides,Stage105.pieces⟩, ⟨Stage106.overrides,Stage106.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 106 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1705 (ordinaryHeadBands% 1705,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 104 Rebate800OrdinaryScanReads102To104.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 106 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads102To104.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 104<k) (last : k≤106) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads102To104.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 104<headSlot k) (high : headSlot k≤106) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 105 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 106 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 105=1705 by decide +kernel] at lower
  rw [show firstHeadScore 106=1706 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1705≤k := lower.trans starts
  have beforeEnd : k<1714 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 105 107 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads102To104.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads104To106

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads106To108

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage107

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25839,.truncation 4⟩, ⟨29264,.truncation 2⟩, ⟨29265,.quadratic (2474000231883640)⟩, ⟨32231,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27558,.truncation 3⟩, ⟨30971,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25836,.truncation 4⟩, ⟨29182,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33031,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27481,.truncation 3⟩, ⟨27558,.neighbor⟩, ⟨30888,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25833,.truncation 4⟩, ⟨29182,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33831,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27481,.truncation 3⟩, ⟨27558,.neighbor⟩, ⟨30888,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25830,.truncation 4⟩, ⟨29182,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27481,.truncation 3⟩, ⟨27558,.neighbor⟩, ⟨30888,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage107

namespace Stage108

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25716,.truncation 4⟩, ⟨29262,.truncation 2⟩, ⟨29263,.quadratic (2474297037672961)⟩, ⟨32230,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27555,.truncation 3⟩, ⟨30970,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25707,.truncation 4⟩, ⟨29179,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33030,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27481,.truncation 3⟩, ⟨27555,.neighbor⟩, ⟨30887,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25701,.truncation 4⟩, ⟨29179,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27481,.truncation 3⟩, ⟨27555,.neighbor⟩, ⟨30887,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25696,.truncation 4⟩, ⟨29179,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27481,.truncation 3⟩, ⟨27555,.neighbor⟩, ⟨30887,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage108

private def plans : List Plan := [⟨Stage107.overrides,Stage107.pieces⟩, ⟨Stage108.overrides,Stage108.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 108 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1707 (ordinaryHeadBands% 1707,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 106 Rebate800OrdinaryScanReads104To106.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 108 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads104To106.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 106<k) (last : k≤108) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads104To106.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 106<headSlot k) (high : headSlot k≤108) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 107 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 108 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 107=1707 by decide +kernel] at lower
  rw [show firstHeadScore 108=1708 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1707≤k := lower.trans starts
  have beforeEnd : k<1716 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 107 109 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads104To106.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads106To108

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads108To110

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage109

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25709,.truncation 4⟩, ⟨29261,.truncation 2⟩, ⟨32229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27552,.truncation 3⟩, ⟨30969,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25700,.truncation 4⟩, ⟨29177,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27481,.truncation 3⟩, ⟨27552,.neighbor⟩, ⟨30885,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25694,.truncation 4⟩, ⟨29177,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27481,.truncation 3⟩, ⟨27552,.neighbor⟩, ⟨30885,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25689,.truncation 4⟩, ⟨29177,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27481,.truncation 3⟩, ⟨27552,.neighbor⟩, ⟨30885,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage109

namespace Stage110

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25826,.truncation 4⟩, ⟨29258,.truncation 2⟩, ⟨32228,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27549,.truncation 3⟩, ⟨30968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25823,.truncation 4⟩, ⟨29174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33028,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27476,.truncation 3⟩, ⟨27549,.neighbor⟩, ⟨30883,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25820,.truncation 4⟩, ⟨29174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33828,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27476,.truncation 3⟩, ⟨27549,.neighbor⟩, ⟨30883,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25817,.truncation 4⟩, ⟨29174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27476,.truncation 3⟩, ⟨27549,.neighbor⟩, ⟨30883,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage110

private def plans : List Plan := [⟨Stage109.overrides,Stage109.pieces⟩, ⟨Stage110.overrides,Stage110.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 110 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1709 (ordinaryHeadBands% 1709,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 108 Rebate800OrdinaryScanReads106To108.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 110 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads106To108.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 108<k) (last : k≤110) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads106To108.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 108<headSlot k) (high : headSlot k≤110) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 109 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 110 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 109=1709 by decide +kernel] at lower
  rw [show firstHeadScore 110=1710 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1709≤k := lower.trans starts
  have beforeEnd : k<1718 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 109 111 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads106To108.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads108To110

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads110To112

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage111

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25700,.truncation 4⟩, ⟨29256,.truncation 2⟩, ⟨29257,.quadratic (2475187762405275)⟩, ⟨32227,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27546,.truncation 3⟩, ⟨30967,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25691,.truncation 4⟩, ⟨29171,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33027,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27476,.truncation 3⟩, ⟨27546,.neighbor⟩, ⟨30882,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25685,.truncation 4⟩, ⟨29171,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33827,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27476,.truncation 3⟩, ⟨27546,.neighbor⟩, ⟨30882,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25680,.truncation 4⟩, ⟨29171,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27476,.truncation 3⟩, ⟨27546,.neighbor⟩, ⟨30882,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage111

namespace Stage112

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25792,.truncation 4⟩, ⟨29254,.truncation 2⟩, ⟨32226,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27543,.truncation 3⟩, ⟨30966,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25783,.truncation 4⟩, ⟨29169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33026,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27476,.truncation 3⟩, ⟨27543,.neighbor⟩, ⟨30880,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25775,.truncation 4⟩, ⟨29169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27476,.truncation 3⟩, ⟨27543,.neighbor⟩, ⟨30880,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25766,.truncation 4⟩, ⟨29169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27476,.truncation 3⟩, ⟨27543,.neighbor⟩, ⟨30880,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage112

private def plans : List Plan := [⟨Stage111.overrides,Stage111.pieces⟩, ⟨Stage112.overrides,Stage112.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 112 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1711 (ordinaryHeadBands% 1711,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 110 Rebate800OrdinaryScanReads108To110.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 112 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads108To110.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 110<k) (last : k≤112) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads108To110.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 110<headSlot k) (high : headSlot k≤112) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 111 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 112 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 111=1711 by decide +kernel] at lower
  rw [show firstHeadScore 112=1712 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1711≤k := lower.trans starts
  have beforeEnd : k<1720 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 111 113 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads108To110.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads110To112

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads112To114

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage113

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25804,.truncation 4⟩, ⟨29252,.truncation 2⟩, ⟨32225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27539,.truncation 3⟩, ⟨30965,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25799,.truncation 4⟩, ⟨29166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27465,.truncation 3⟩, ⟨27539,.neighbor⟩, ⟨30878,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25794,.truncation 4⟩, ⟨29166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27465,.truncation 3⟩, ⟨27539,.neighbor⟩, ⟨30878,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25789,.truncation 4⟩, ⟨29166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27465,.truncation 3⟩, ⟨27539,.neighbor⟩, ⟨30878,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage113

namespace Stage114

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25808,.truncation 4⟩, ⟨29250,.truncation 2⟩, ⟨32224,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27536,.truncation 3⟩, ⟨30963,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25805,.truncation 4⟩, ⟨29162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33024,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27457,.truncation 3⟩, ⟨27536,.neighbor⟩, ⟨30875,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25802,.truncation 4⟩, ⟨29162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33824,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27457,.truncation 3⟩, ⟨27536,.neighbor⟩, ⟨30875,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25799,.truncation 4⟩, ⟨29162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27457,.truncation 3⟩, ⟨27536,.neighbor⟩, ⟨30875,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage114

private def plans : List Plan := [⟨Stage113.overrides,Stage113.pieces⟩, ⟨Stage114.overrides,Stage114.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 114 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1713 (ordinaryHeadBands% 1713,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 112 Rebate800OrdinaryScanReads110To112.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 114 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads110To112.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 112<k) (last : k≤114) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads110To112.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 112<headSlot k) (high : headSlot k≤114) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 113 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 114 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 113=1713 by decide +kernel] at lower
  rw [show firstHeadScore 114=1714 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1713≤k := lower.trans starts
  have beforeEnd : k<1722 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 113 115 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads110To112.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads112To114

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads114To116

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage115

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25675,.truncation 4⟩, ⟨29248,.truncation 2⟩, ⟨32223,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27533,.truncation 3⟩, ⟨30962,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25666,.truncation 4⟩, ⟨29160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33023,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27457,.truncation 3⟩, ⟨27533,.neighbor⟩, ⟨30874,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25659,.truncation 4⟩, ⟨29160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33823,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27457,.truncation 3⟩, ⟨27533,.neighbor⟩, ⟨30874,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25654,.truncation 4⟩, ⟨29160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27457,.truncation 3⟩, ⟨27533,.neighbor⟩, ⟨30874,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage115

namespace Stage116

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25729,.truncation 4⟩, ⟨29246,.truncation 2⟩, ⟨32222,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27530,.truncation 3⟩, ⟨30962,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25720,.truncation 4⟩, ⟨29157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33022,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27454,.truncation 3⟩, ⟨27455,.neighbor⟩, ⟨27457,.truncation 3⟩, ⟨27530,.neighbor⟩, ⟨30872,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25714,.truncation 4⟩, ⟨29157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27454,.truncation 3⟩, ⟨27455,.neighbor⟩, ⟨27457,.truncation 3⟩, ⟨27530,.neighbor⟩, ⟨30872,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25710,.truncation 4⟩, ⟨29157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27454,.truncation 3⟩, ⟨27455,.neighbor⟩, ⟨27457,.truncation 3⟩, ⟨27530,.neighbor⟩, ⟨30872,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage116

private def plans : List Plan := [⟨Stage115.overrides,Stage115.pieces⟩, ⟨Stage116.overrides,Stage116.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 116 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1715 (ordinaryHeadBands% 1715,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 114 Rebate800OrdinaryScanReads112To114.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 116 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads112To114.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 114<k) (last : k≤116) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads112To114.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 114<headSlot k) (high : headSlot k≤116) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 115 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 116 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 115=1715 by decide +kernel] at lower
  rw [show firstHeadScore 116=1716 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1715≤k := lower.trans starts
  have beforeEnd : k<1724 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 115 117 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads112To114.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads114To116

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads116To118

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage117

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25795,.truncation 4⟩, ⟨29243,.truncation 2⟩, ⟨29244,.quadratic (2477113011350178)⟩, ⟨32221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27527,.truncation 3⟩, ⟨30960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25792,.truncation 4⟩, ⟨29154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27449,.truncation 3⟩, ⟨27527,.neighbor⟩, ⟨30870,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25789,.truncation 4⟩, ⟨29154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27449,.truncation 3⟩, ⟨27527,.neighbor⟩, ⟨30870,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25785,.truncation 4⟩, ⟨29154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27449,.truncation 3⟩, ⟨27527,.neighbor⟩, ⟨30870,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage117

namespace Stage118

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25718,.truncation 4⟩, ⟨29241,.truncation 2⟩, ⟨29242,.quadratic (2477408394332159)⟩, ⟨32220,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27524,.truncation 3⟩, ⟨30959,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25709,.truncation 4⟩, ⟨29151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33020,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27449,.truncation 3⟩, ⟨27524,.neighbor⟩, ⟨30868,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25704,.truncation 4⟩, ⟨29151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33820,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27449,.truncation 3⟩, ⟨27524,.neighbor⟩, ⟨30868,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25699,.truncation 4⟩, ⟨29151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27449,.truncation 3⟩, ⟨27524,.neighbor⟩, ⟨30868,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage118

private def plans : List Plan := [⟨Stage117.overrides,Stage117.pieces⟩, ⟨Stage118.overrides,Stage118.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 118 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1717 (ordinaryHeadBands% 1717,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 116 Rebate800OrdinaryScanReads114To116.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 118 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads114To116.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 116<k) (last : k≤118) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads114To116.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 116<headSlot k) (high : headSlot k≤118) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 117 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 118 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 117=1717 by decide +kernel] at lower
  rw [show firstHeadScore 118=1718 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1717≤k := lower.trans starts
  have beforeEnd : k<1726 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 117 119 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads114To116.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads116To118

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads118To120

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage119

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25713,.truncation 4⟩, ⟨29239,.truncation 2⟩, ⟨29240,.quadratic (2477703572322474)⟩, ⟨32219,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27521,.truncation 3⟩, ⟨30958,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25704,.truncation 4⟩, ⟨29149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33019,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27449,.truncation 3⟩, ⟨27521,.neighbor⟩, ⟨30867,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25699,.truncation 4⟩, ⟨29149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33819,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27449,.truncation 3⟩, ⟨27521,.neighbor⟩, ⟨30867,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25694,.truncation 4⟩, ⟨29149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27449,.truncation 3⟩, ⟨27521,.neighbor⟩, ⟨30867,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage119

namespace Stage120

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25782,.truncation 4⟩, ⟨29237,.truncation 2⟩, ⟨32218,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27517,.truncation 3⟩, ⟨30957,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25779,.truncation 4⟩, ⟨29146,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33018,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27438,.truncation 3⟩, ⟨27517,.neighbor⟩, ⟨30864,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25775,.truncation 4⟩, ⟨29146,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27438,.truncation 3⟩, ⟨27517,.neighbor⟩, ⟨30864,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25772,.truncation 4⟩, ⟨29146,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27438,.truncation 3⟩, ⟨27517,.neighbor⟩, ⟨30864,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage120

private def plans : List Plan := [⟨Stage119.overrides,Stage119.pieces⟩, ⟨Stage120.overrides,Stage120.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 120 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1719 (ordinaryHeadBands% 1719,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 118 Rebate800OrdinaryScanReads116To118.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 120 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads116To118.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 118<k) (last : k≤120) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads116To118.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 118<headSlot k) (high : headSlot k≤120) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 119 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 120 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 119=1719 by decide +kernel] at lower
  rw [show firstHeadScore 120=1720 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1719≤k := lower.trans starts
  have beforeEnd : k<1728 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 119 121 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads116To118.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads118To120

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads120To122

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage121

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25702,.truncation 4⟩, ⟨29235,.truncation 2⟩, ⟨32217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27514,.truncation 3⟩, ⟨30956,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25694,.truncation 4⟩, ⟨29143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27438,.truncation 3⟩, ⟨27514,.neighbor⟩, ⟨30863,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25688,.truncation 4⟩, ⟨29143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27438,.truncation 3⟩, ⟨27514,.neighbor⟩, ⟨30863,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25684,.truncation 4⟩, ⟨29143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27438,.truncation 3⟩, ⟨27514,.neighbor⟩, ⟨30863,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage121

namespace Stage122

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25763,.truncation 4⟩, ⟨29233,.truncation 2⟩, ⟨32216,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27511,.truncation 3⟩, ⟨30955,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25757,.truncation 4⟩, ⟨29140,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33016,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27434,.truncation 3⟩, ⟨27435,.neighbor⟩, ⟨27438,.truncation 3⟩, ⟨27511,.neighbor⟩, ⟨30861,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25752,.truncation 4⟩, ⟨29140,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33816,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27434,.truncation 3⟩, ⟨27435,.neighbor⟩, ⟨27438,.truncation 3⟩, ⟨27511,.neighbor⟩, ⟨30861,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25746,.truncation 4⟩, ⟨29140,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27434,.truncation 3⟩, ⟨27436,.neighbor⟩, ⟨27438,.truncation 3⟩, ⟨27511,.neighbor⟩, ⟨30861,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage122

private def plans : List Plan := [⟨Stage121.overrides,Stage121.pieces⟩, ⟨Stage122.overrides,Stage122.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 122 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1721 (ordinaryHeadBands% 1721,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 120 Rebate800OrdinaryScanReads118To120.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 122 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads118To120.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 120<k) (last : k≤122) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads118To120.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 120<headSlot k) (high : headSlot k≤122) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 121 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 122 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 121=1721 by decide +kernel] at lower
  rw [show firstHeadScore 122=1722 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1721≤k := lower.trans starts
  have beforeEnd : k<1730 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 121 123 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads118To120.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads120To122

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads122To124

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage123

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25738,.truncation 4⟩, ⟨29231,.truncation 2⟩, ⟨32215,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27508,.truncation 3⟩, ⟨30954,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25728,.truncation 4⟩, ⟨29137,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33015,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27430,.truncation 3⟩, ⟨27508,.neighbor⟩, ⟨30859,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25718,.truncation 4⟩, ⟨29137,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33815,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27430,.truncation 3⟩, ⟨27508,.neighbor⟩, ⟨30859,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25708,.truncation 4⟩, ⟨29137,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27428,.truncation 3⟩, ⟨27429,.neighbor⟩, ⟨27430,.truncation 3⟩, ⟨27508,.neighbor⟩, ⟨30859,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage123

namespace Stage124

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25754,.truncation 4⟩, ⟨29229,.truncation 2⟩, ⟨32214,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27505,.truncation 3⟩, ⟨30952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25748,.truncation 4⟩, ⟨29134,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33014,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27427,.truncation 3⟩, ⟨27505,.neighbor⟩, ⟨30857,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25742,.truncation 4⟩, ⟨29134,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27427,.truncation 3⟩, ⟨27505,.neighbor⟩, ⟨30857,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25736,.truncation 4⟩, ⟨29134,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27427,.truncation 3⟩, ⟨27505,.neighbor⟩, ⟨30857,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage124

private def plans : List Plan := [⟨Stage123.overrides,Stage123.pieces⟩, ⟨Stage124.overrides,Stage124.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 124 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1723 (ordinaryHeadBands% 1723,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 122 Rebate800OrdinaryScanReads120To122.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 124 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads120To122.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 122<k) (last : k≤124) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads120To122.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 122<headSlot k) (high : headSlot k≤124) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 123 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 124 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 123=1723 by decide +kernel] at lower
  rw [show firstHeadScore 124=1724 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1723≤k := lower.trans starts
  have beforeEnd : k<1732 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 123 125 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads120To122.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads122To124

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads124To126

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage125

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25681,.truncation 4⟩, ⟨29227,.truncation 2⟩, ⟨32213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27502,.truncation 3⟩, ⟨30951,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25672,.truncation 4⟩, ⟨29131,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27426,.truncation 3⟩, ⟨27502,.neighbor⟩, ⟨30856,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25666,.truncation 4⟩, ⟨29131,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27426,.truncation 3⟩, ⟨27502,.neighbor⟩, ⟨30856,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25662,.truncation 4⟩, ⟨29131,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27426,.truncation 3⟩, ⟨27502,.neighbor⟩, ⟨30856,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage125

namespace Stage126

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25723,.truncation 4⟩, ⟨29225,.truncation 2⟩, ⟨32212,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27499,.truncation 3⟩, ⟨30950,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25713,.truncation 4⟩, ⟨29129,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33012,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27426,.truncation 3⟩, ⟨27499,.neighbor⟩, ⟨30854,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25702,.truncation 4⟩, ⟨29129,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33812,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27426,.truncation 3⟩, ⟨27499,.neighbor⟩, ⟨30854,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25692,.truncation 4⟩, ⟨29129,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27426,.truncation 3⟩, ⟨27499,.neighbor⟩, ⟨30854,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage126

private def plans : List Plan := [⟨Stage125.overrides,Stage125.pieces⟩, ⟨Stage126.overrides,Stage126.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 126 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1725 (ordinaryHeadBands% 1725,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 124 Rebate800OrdinaryScanReads122To124.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 126 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads122To124.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 124<k) (last : k≤126) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads122To124.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 124<headSlot k) (high : headSlot k≤126) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 125 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 126 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 125=1725 by decide +kernel] at lower
  rw [show firstHeadScore 126=1726 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1725≤k := lower.trans starts
  have beforeEnd : k<1734 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 125 127 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads122To124.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads124To126

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads126To128

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage127

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25751,.truncation 4⟩, ⟨29222,.truncation 2⟩, ⟨32211,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27496,.truncation 3⟩, ⟨30949,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25747,.truncation 4⟩, ⟨29126,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33011,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27415,.truncation 3⟩, ⟨27417,.neighbor⟩, ⟨27418,.truncation 3⟩, ⟨27496,.neighbor⟩, ⟨30852,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25743,.truncation 4⟩, ⟨29126,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33811,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27415,.truncation 3⟩, ⟨27417,.neighbor⟩, ⟨27418,.truncation 3⟩, ⟨27496,.neighbor⟩, ⟨30852,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25739,.truncation 4⟩, ⟨29126,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27415,.truncation 3⟩, ⟨27496,.neighbor⟩, ⟨30852,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage127

namespace Stage128

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25590,.truncation 4⟩, ⟨29220,.truncation 2⟩, ⟨32210,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27493,.truncation 3⟩, ⟨30948,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25579,.truncation 4⟩, ⟨29123,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33010,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27415,.truncation 3⟩, ⟨27493,.neighbor⟩, ⟨30850,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25571,.truncation 4⟩, ⟨29123,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27415,.truncation 3⟩, ⟨27493,.neighbor⟩, ⟨30850,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25565,.truncation 4⟩, ⟨29123,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27415,.truncation 3⟩, ⟨27493,.neighbor⟩, ⟨30850,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage128

private def plans : List Plan := [⟨Stage127.overrides,Stage127.pieces⟩, ⟨Stage128.overrides,Stage128.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 128 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1727 (ordinaryHeadBands% 1727,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 126 Rebate800OrdinaryScanReads124To126.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 128 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads124To126.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 126<k) (last : k≤128) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads124To126.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 126<headSlot k) (high : headSlot k≤128) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 127 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 128 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 127=1727 by decide +kernel] at lower
  rw [show firstHeadScore 128=1728 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1727≤k := lower.trans starts
  have beforeEnd : k<1736 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 127 129 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads124To126.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads126To128

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads128To130

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage129

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25709,.truncation 4⟩, ⟨29218,.truncation 2⟩, ⟨29219,.quadratic (2480794382286123)⟩, ⟨32209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27490,.truncation 3⟩, ⟨30947,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25698,.truncation 4⟩, ⟨29121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27411,.truncation 3⟩, ⟨27490,.neighbor⟩, ⟨30849,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25687,.truncation 4⟩, ⟨29121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27411,.truncation 3⟩, ⟨27490,.neighbor⟩, ⟨30849,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25676,.truncation 4⟩, ⟨29121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27411,.truncation 3⟩, ⟨27490,.neighbor⟩, ⟨30849,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage129

namespace Stage130

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25704,.truncation 4⟩, ⟨29216,.truncation 2⟩, ⟨32208,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27487,.truncation 3⟩, ⟨30946,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25693,.truncation 4⟩, ⟨29118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33008,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27411,.truncation 3⟩, ⟨27487,.neighbor⟩, ⟨30847,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25681,.truncation 4⟩, ⟨29118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33808,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27411,.truncation 3⟩, ⟨27487,.neighbor⟩, ⟨30847,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25670,.truncation 4⟩, ⟨29118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27411,.truncation 3⟩, ⟨27487,.neighbor⟩, ⟨30847,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage130

private def plans : List Plan := [⟨Stage129.overrides,Stage129.pieces⟩, ⟨Stage130.overrides,Stage130.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 130 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1729 (ordinaryHeadBands% 1729,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 128 Rebate800OrdinaryScanReads126To128.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 130 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads126To128.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 128<k) (last : k≤130) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads126To128.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 128<headSlot k) (high : headSlot k≤130) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 129 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 130 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 129=1729 by decide +kernel] at lower
  rw [show firstHeadScore 130=1730 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1729≤k := lower.trans starts
  have beforeEnd : k<1738 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 129 131 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads126To128.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads128To130

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads130To132

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage131

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25571,.truncation 4⟩, ⟨29215,.truncation 2⟩, ⟨32207,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27484,.truncation 3⟩, ⟨30945,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25560,.truncation 4⟩, ⟨29116,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33007,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27411,.truncation 3⟩, ⟨27484,.neighbor⟩, ⟨30846,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25551,.truncation 4⟩, ⟨29116,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33807,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27411,.truncation 3⟩, ⟨27484,.neighbor⟩, ⟨30846,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25545,.truncation 4⟩, ⟨29116,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27411,.truncation 3⟩, ⟨27484,.neighbor⟩, ⟨30846,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage131

namespace Stage132

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25743,.truncation 4⟩, ⟨29212,.truncation 2⟩, ⟨32206,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27480,.truncation 3⟩, ⟨30944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25741,.truncation 4⟩, ⟨29112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33006,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27382,.truncation 3⟩, ⟨27383,.neighbor⟩, ⟨27388,.truncation 3⟩, ⟨27480,.neighbor⟩, ⟨30843,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25740,.truncation 4⟩, ⟨29112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27382,.truncation 3⟩, ⟨27383,.neighbor⟩, ⟨27387,.truncation 3⟩, ⟨27480,.neighbor⟩, ⟨30843,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25738,.truncation 4⟩, ⟨29112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27382,.truncation 3⟩, ⟨27480,.neighbor⟩, ⟨30843,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage132

private def plans : List Plan := [⟨Stage131.overrides,Stage131.pieces⟩, ⟨Stage132.overrides,Stage132.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 132 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1731 (ordinaryHeadBands% 1731,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 130 Rebate800OrdinaryScanReads128To130.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 132 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads128To130.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 130<k) (last : k≤132) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads128To130.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 130<headSlot k) (high : headSlot k≤132) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 131 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 132 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 131=1731 by decide +kernel] at lower
  rw [show firstHeadScore 132=1732 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1731≤k := lower.trans starts
  have beforeEnd : k<1740 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 131 133 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads128To130.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads130To132

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads132To134

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage133

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25688,.truncation 4⟩, ⟨29210,.truncation 2⟩, ⟨32205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27477,.truncation 3⟩, ⟨30942,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25676,.truncation 4⟩, ⟨29109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27382,.truncation 3⟩, ⟨27477,.neighbor⟩, ⟨30841,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25665,.truncation 4⟩, ⟨29109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27382,.truncation 3⟩, ⟨27477,.neighbor⟩, ⟨30841,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25653,.truncation 4⟩, ⟨29109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27382,.truncation 3⟩, ⟨27477,.neighbor⟩, ⟨30841,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage133

namespace Stage134

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25720,.truncation 4⟩, ⟨29207,.truncation 2⟩, ⟨29208,.quadratic (2482407530052028)⟩, ⟨32204,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27474,.truncation 3⟩, ⟨30941,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25716,.truncation 4⟩, ⟨29106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33004,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27381,.truncation 3⟩, ⟨27474,.neighbor⟩, ⟨30839,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25711,.truncation 4⟩, ⟨29106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33804,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27381,.truncation 3⟩, ⟨27474,.neighbor⟩, ⟨30839,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25707,.truncation 4⟩, ⟨29106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27381,.truncation 3⟩, ⟨27474,.neighbor⟩, ⟨30839,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage134

private def plans : List Plan := [⟨Stage133.overrides,Stage133.pieces⟩, ⟨Stage134.overrides,Stage134.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 134 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1733 (ordinaryHeadBands% 1733,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 132 Rebate800OrdinaryScanReads130To132.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 134 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads130To132.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 132<k) (last : k≤134) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads130To132.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 132<headSlot k) (high : headSlot k≤134) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 133 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 134 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 133=1733 by decide +kernel] at lower
  rw [show firstHeadScore 134=1734 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1733≤k := lower.trans starts
  have beforeEnd : k<1742 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 133 135 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads130To132.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads132To134

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch102To134

noncomputable def packed := Rebate800OrdinaryScanReads132To134.packed

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 134 packed.read :=
  Rebate800OrdinaryScanReads132To134.state large fits band scope side

theorem covered : Rebate800StageReads.CoveredStages 25000 103 135 := (((((((((((((((Rebate800OrdinaryScanReads102To104.covered).append Rebate800OrdinaryScanReads104To106.covered).append Rebate800OrdinaryScanReads106To108.covered).append Rebate800OrdinaryScanReads108To110.covered).append Rebate800OrdinaryScanReads110To112.covered).append Rebate800OrdinaryScanReads112To114.covered).append Rebate800OrdinaryScanReads114To116.covered).append Rebate800OrdinaryScanReads116To118.covered).append Rebate800OrdinaryScanReads118To120.covered).append Rebate800OrdinaryScanReads120To122.covered).append Rebate800OrdinaryScanReads122To124.covered).append Rebate800OrdinaryScanReads124To126.covered).append Rebate800OrdinaryScanReads126To128.covered).append Rebate800OrdinaryScanReads128To130.covered).append Rebate800OrdinaryScanReads130To132.covered).append Rebate800OrdinaryScanReads132To134.covered

#print axioms covered

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch102To134
