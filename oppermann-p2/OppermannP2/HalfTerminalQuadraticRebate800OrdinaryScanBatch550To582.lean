import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary550
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary582

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads550To552

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage551

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23947,.truncation 4⟩, ⟨28303,.truncation 2⟩, ⟨31787,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26152,.truncation 3⟩, ⟨30436,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23935,.truncation 4⟩, ⟨27882,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32587,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25862,.truncation 3⟩, ⟨26152,.neighbor⟩, ⟨30032,.truncation 1⟩, ⟨30436,.neighbor⟩, ⟨30453,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23923,.truncation 4⟩, ⟨27882,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33387,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25862,.truncation 3⟩, ⟨26152,.neighbor⟩, ⟨30032,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23911,.truncation 4⟩, ⟨27882,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25850,.truncation 3⟩, ⟨26152,.neighbor⟩, ⟨30032,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage551

namespace Stage552

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23949,.truncation 4⟩, ⟨28300,.truncation 2⟩, ⟨31786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26148,.truncation 3⟩, ⟨30434,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23938,.truncation 4⟩, ⟨27880,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32586,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25854,.truncation 3⟩, ⟨25856,.neighbor⟩, ⟨25858,.truncation 3⟩, ⟨26148,.neighbor⟩, ⟨30031,.truncation 1⟩, ⟨30434,.neighbor⟩, ⟨30452,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23927,.truncation 4⟩, ⟨27880,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33386,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25854,.truncation 3⟩, ⟨25856,.neighbor⟩, ⟨25858,.truncation 3⟩, ⟨26148,.neighbor⟩, ⟨30031,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23916,.truncation 4⟩, ⟨27880,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25846,.truncation 3⟩, ⟨25849,.neighbor⟩, ⟨25850,.truncation 3⟩, ⟨26148,.neighbor⟩, ⟨30031,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage552

private def plans : List Plan := [⟨Stage551.overrides,Stage551.pieces⟩, ⟨Stage552.overrides,Stage552.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 552 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2151 (ordinaryHeadBands% 2151,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 550 Rebate800OrdinaryBoundary550.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 550<headSlot k) (high : headSlot k≤552) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 551 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 552 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 551=2151 by decide +kernel] at lower
  rw [show firstHeadScore 552=2152 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2151≤k := lower.trans starts
  have beforeEnd : k<2160 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 550 552
    Rebate800OrdinaryBoundary550.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads550To552

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads552To554

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage553

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23941,.truncation 4⟩, ⟨28298,.truncation 2⟩, ⟨31785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26145,.truncation 3⟩, ⟨30432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23929,.truncation 4⟩, ⟨27877,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25854,.truncation 3⟩, ⟨26145,.neighbor⟩, ⟨30029,.truncation 1⟩, ⟨30432,.neighbor⟩, ⟨30450,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23917,.truncation 4⟩, ⟨27877,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25854,.truncation 3⟩, ⟨26145,.neighbor⟩, ⟨30029,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23906,.truncation 4⟩, ⟨27877,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25843,.truncation 3⟩, ⟨26145,.neighbor⟩, ⟨30029,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage553

namespace Stage554

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23960,.truncation 4⟩, ⟨28295,.truncation 2⟩, ⟨31784,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26142,.truncation 3⟩, ⟨30430,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23953,.truncation 4⟩, ⟨27874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32584,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25847,.truncation 3⟩, ⟨25848,.neighbor⟩, ⟨25850,.truncation 3⟩, ⟨26142,.neighbor⟩, ⟨30026,.truncation 1⟩, ⟨30430,.neighbor⟩, ⟨30448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23946,.truncation 4⟩, ⟨27874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33384,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25846,.truncation 3⟩, ⟨25848,.neighbor⟩, ⟨25850,.truncation 3⟩, ⟨26142,.neighbor⟩, ⟨30026,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23939,.truncation 4⟩, ⟨27874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25838,.truncation 3⟩, ⟨26142,.neighbor⟩, ⟨30026,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage554

private def plans : List Plan := [⟨Stage553.overrides,Stage553.pieces⟩, ⟨Stage554.overrides,Stage554.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 554 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2153 (ordinaryHeadBands% 2153,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 552 Rebate800OrdinaryScanReads550To552.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 552<headSlot k) (high : headSlot k≤554) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 553 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 554 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 553=2153 by decide +kernel] at lower
  rw [show firstHeadScore 554=2154 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2153≤k := lower.trans starts
  have beforeEnd : k<2162 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 552 554
    Rebate800OrdinaryScanReads550To552.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads552To554

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads554To556

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage555

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23934,.truncation 4⟩, ⟨28293,.truncation 2⟩, ⟨31783,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26138,.truncation 3⟩, ⟨30428,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23922,.truncation 4⟩, ⟨27871,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32583,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25846,.truncation 3⟩, ⟨26138,.neighbor⟩, ⟨30025,.truncation 1⟩, ⟨30428,.neighbor⟩, ⟨30447,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23911,.truncation 4⟩, ⟨27871,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33383,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25843,.truncation 3⟩, ⟨25844,.neighbor⟩, ⟨25845,.truncation 3⟩, ⟨26138,.neighbor⟩, ⟨30025,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23900,.truncation 4⟩, ⟨27871,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25834,.truncation 3⟩, ⟨26138,.neighbor⟩, ⟨30025,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage555

namespace Stage556

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23932,.truncation 4⟩, ⟨28290,.truncation 2⟩, ⟨31782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26135,.truncation 3⟩, ⟨30426,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23921,.truncation 4⟩, ⟨27868,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32582,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25840,.truncation 3⟩, ⟨25841,.neighbor⟩, ⟨25842,.truncation 3⟩, ⟨26135,.neighbor⟩, ⟨30023,.truncation 1⟩, ⟨30426,.neighbor⟩, ⟨30446,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23910,.truncation 4⟩, ⟨27868,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33382,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25840,.truncation 3⟩, ⟨25841,.neighbor⟩, ⟨25842,.truncation 3⟩, ⟨26135,.neighbor⟩, ⟨30023,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23899,.truncation 4⟩, ⟨27868,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25833,.truncation 3⟩, ⟨26135,.neighbor⟩, ⟨30023,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage556

private def plans : List Plan := [⟨Stage555.overrides,Stage555.pieces⟩, ⟨Stage556.overrides,Stage556.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 556 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2155 (ordinaryHeadBands% 2155,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 554 Rebate800OrdinaryScanReads552To554.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 554<headSlot k) (high : headSlot k≤556) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 555 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 556 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 555=2155 by decide +kernel] at lower
  rw [show firstHeadScore 556=2156 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2155≤k := lower.trans starts
  have beforeEnd : k<2164 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 554 556
    Rebate800OrdinaryScanReads552To554.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads554To556

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads556To558

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage557

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23942,.truncation 4⟩, ⟨28288,.truncation 2⟩, ⟨31781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26131,.truncation 3⟩, ⟨30424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23934,.truncation 4⟩, ⟨27865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25836,.truncation 3⟩, ⟨25837,.neighbor⟩, ⟨25838,.truncation 3⟩, ⟨26131,.neighbor⟩, ⟨30021,.truncation 1⟩, ⟨30424,.neighbor⟩, ⟨30444,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23926,.truncation 4⟩, ⟨27865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25836,.truncation 3⟩, ⟨25837,.neighbor⟩, ⟨25838,.truncation 3⟩, ⟨26131,.neighbor⟩, ⟨30021,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23918,.truncation 4⟩, ⟨27865,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25830,.truncation 3⟩, ⟨26131,.neighbor⟩, ⟨30021,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage557

namespace Stage558

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23915,.truncation 4⟩, ⟨28286,.truncation 2⟩, ⟨31780,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26128,.truncation 3⟩, ⟨30422,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23902,.truncation 4⟩, ⟨27862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32580,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25834,.truncation 3⟩, ⟨26128,.neighbor⟩, ⟨30019,.truncation 1⟩, ⟨30422,.neighbor⟩, ⟨30443,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23889,.truncation 4⟩, ⟨27862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33380,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25834,.truncation 3⟩, ⟨26128,.neighbor⟩, ⟨30019,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23877,.truncation 4⟩, ⟨27862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25823,.truncation 3⟩, ⟨25824,.neighbor⟩, ⟨25826,.truncation 3⟩, ⟨26128,.neighbor⟩, ⟨30019,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage558

private def plans : List Plan := [⟨Stage557.overrides,Stage557.pieces⟩, ⟨Stage558.overrides,Stage558.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 558 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2157 (ordinaryHeadBands% 2157,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 556 Rebate800OrdinaryScanReads554To556.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 556<headSlot k) (high : headSlot k≤558) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 557 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 558 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 557=2157 by decide +kernel] at lower
  rw [show firstHeadScore 558=2158 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2157≤k := lower.trans starts
  have beforeEnd : k<2166 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 556 558
    Rebate800OrdinaryScanReads554To556.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads556To558

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads558To560

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage559

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23902,.truncation 4⟩, ⟨28283,.truncation 2⟩, ⟨31779,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26125,.truncation 3⟩, ⟨30420,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23887,.truncation 4⟩, ⟨27859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32579,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25833,.truncation 3⟩, ⟨26125,.neighbor⟩, ⟨30017,.truncation 1⟩, ⟨30420,.neighbor⟩, ⟨30442,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23872,.truncation 4⟩, ⟨27859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33379,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25833,.truncation 3⟩, ⟨26125,.neighbor⟩, ⟨30017,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23858,.truncation 4⟩, ⟨27859,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25819,.truncation 3⟩, ⟨25820,.neighbor⟩, ⟨25821,.truncation 3⟩, ⟨25822,.neighbor⟩, ⟨25823,.truncation 3⟩, ⟨26125,.neighbor⟩, ⟨30017,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage559

namespace Stage560

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23935,.truncation 4⟩, ⟨28281,.truncation 2⟩, ⟨31778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26121,.truncation 3⟩, ⟨30418,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23928,.truncation 4⟩, ⟨27856,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32578,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25830,.truncation 3⟩, ⟨26121,.neighbor⟩, ⟨30015,.truncation 1⟩, ⟨30418,.neighbor⟩, ⟨30440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23921,.truncation 4⟩, ⟨27856,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33378,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25830,.truncation 3⟩, ⟨26121,.neighbor⟩, ⟨30015,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23914,.truncation 4⟩, ⟨27856,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25816,.truncation 3⟩, ⟨26121,.neighbor⟩, ⟨30015,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage560

private def plans : List Plan := [⟨Stage559.overrides,Stage559.pieces⟩, ⟨Stage560.overrides,Stage560.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 560 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2159 (ordinaryHeadBands% 2159,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 558 Rebate800OrdinaryScanReads556To558.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 558<headSlot k) (high : headSlot k≤560) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 559 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 560 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 559=2159 by decide +kernel] at lower
  rw [show firstHeadScore 560=2160 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2159≤k := lower.trans starts
  have beforeEnd : k<2168 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 558 560
    Rebate800OrdinaryScanReads556To558.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads558To560

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads560To562

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage561

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23910,.truncation 4⟩, ⟨28279,.truncation 2⟩, ⟨31777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26118,.truncation 3⟩, ⟨30416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23898,.truncation 4⟩, ⟨27853,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25823,.truncation 3⟩, ⟨25824,.neighbor⟩, ⟨25825,.truncation 3⟩, ⟨26118,.neighbor⟩, ⟨30013,.truncation 1⟩, ⟨30416,.neighbor⟩, ⟨30439,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23887,.truncation 4⟩, ⟨27853,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25819,.truncation 3⟩, ⟨25820,.neighbor⟩, ⟨25821,.truncation 3⟩, ⟨25822,.neighbor⟩, ⟨25823,.truncation 3⟩, ⟨25824,.neighbor⟩, ⟨25825,.truncation 3⟩, ⟨26118,.neighbor⟩, ⟨30013,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23876,.truncation 4⟩, ⟨27853,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25815,.truncation 3⟩, ⟨26118,.neighbor⟩, ⟨30013,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage561

namespace Stage562

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23926,.truncation 4⟩, ⟨28276,.truncation 2⟩, ⟨31776,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26114,.truncation 3⟩, ⟨30414,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23919,.truncation 4⟩, ⟨27850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32576,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25819,.truncation 3⟩, ⟨26114,.neighbor⟩, ⟨30011,.truncation 1⟩, ⟨30414,.neighbor⟩, ⟨30438,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23911,.truncation 4⟩, ⟨27850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33376,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25818,.truncation 3⟩, ⟨26114,.neighbor⟩, ⟨30011,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23904,.truncation 4⟩, ⟨27850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25807,.truncation 3⟩, ⟨25808,.neighbor⟩, ⟨25810,.truncation 3⟩, ⟨26114,.neighbor⟩, ⟨30011,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage562

private def plans : List Plan := [⟨Stage561.overrides,Stage561.pieces⟩, ⟨Stage562.overrides,Stage562.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 562 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2161 (ordinaryHeadBands% 2161,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 560 Rebate800OrdinaryScanReads558To560.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 560<headSlot k) (high : headSlot k≤562) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 561 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 562 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 561=2161 by decide +kernel] at lower
  rw [show firstHeadScore 562=2162 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2161≤k := lower.trans starts
  have beforeEnd : k<2170 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 560 562
    Rebate800OrdinaryScanReads558To560.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads560To562

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads562To564

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage563

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23906,.truncation 4⟩, ⟨28274,.truncation 2⟩, ⟨31775,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26111,.truncation 3⟩, ⟨30412,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23895,.truncation 4⟩, ⟨27847,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32575,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25815,.truncation 3⟩, ⟨26111,.neighbor⟩, ⟨30009,.truncation 1⟩, ⟨30412,.neighbor⟩, ⟨30436,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23884,.truncation 4⟩, ⟨27847,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33375,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25815,.truncation 3⟩, ⟨26111,.neighbor⟩, ⟨30009,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23874,.truncation 4⟩, ⟨27847,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25806,.truncation 3⟩, ⟨26111,.neighbor⟩, ⟨30009,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage563

namespace Stage564

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23901,.truncation 4⟩, ⟨28272,.truncation 2⟩, ⟨31774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26108,.truncation 3⟩, ⟨30410,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23890,.truncation 4⟩, ⟨27844,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32574,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25815,.truncation 3⟩, ⟨26108,.neighbor⟩, ⟨30007,.truncation 1⟩, ⟨30410,.neighbor⟩, ⟨30435,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23879,.truncation 4⟩, ⟨27844,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33374,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25814,.truncation 3⟩, ⟨26108,.neighbor⟩, ⟨30007,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23869,.truncation 4⟩, ⟨27844,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25801,.truncation 3⟩, ⟨26108,.neighbor⟩, ⟨30007,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage564

private def plans : List Plan := [⟨Stage563.overrides,Stage563.pieces⟩, ⟨Stage564.overrides,Stage564.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 564 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2163 (ordinaryHeadBands% 2163,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 562 Rebate800OrdinaryScanReads560To562.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 562<headSlot k) (high : headSlot k≤564) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 563 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 564 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 563=2163 by decide +kernel] at lower
  rw [show firstHeadScore 564=2164 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2163≤k := lower.trans starts
  have beforeEnd : k<2172 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 562 564
    Rebate800OrdinaryScanReads560To562.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads562To564

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads564To566

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage565

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23898,.truncation 4⟩, ⟨28269,.truncation 2⟩, ⟨31773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26104,.truncation 3⟩, ⟨30408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23888,.truncation 4⟩, ⟨27841,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25810,.truncation 3⟩, ⟨26104,.neighbor⟩, ⟨30005,.truncation 1⟩, ⟨30408,.neighbor⟩, ⟨30434,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23878,.truncation 4⟩, ⟨27841,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25807,.truncation 3⟩, ⟨25808,.neighbor⟩, ⟨25810,.truncation 3⟩, ⟨26104,.neighbor⟩, ⟨30005,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23868,.truncation 4⟩, ⟨27841,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25795,.truncation 3⟩, ⟨25796,.neighbor⟩, ⟨25799,.truncation 3⟩, ⟨26104,.neighbor⟩, ⟨30005,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage565

namespace Stage566

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23896,.truncation 4⟩, ⟨28267,.truncation 2⟩, ⟨31772,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26101,.truncation 3⟩, ⟨30406,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23886,.truncation 4⟩, ⟨27838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32572,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25806,.truncation 3⟩, ⟨26101,.neighbor⟩, ⟨30003,.truncation 1⟩, ⟨30406,.neighbor⟩, ⟨30432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23876,.truncation 4⟩, ⟨27838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33372,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25806,.truncation 3⟩, ⟨26101,.neighbor⟩, ⟨30003,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23866,.truncation 4⟩, ⟨27838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25795,.truncation 3⟩, ⟨25797,.neighbor⟩, ⟨25798,.truncation 3⟩, ⟨26101,.neighbor⟩, ⟨30003,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage566

private def plans : List Plan := [⟨Stage565.overrides,Stage565.pieces⟩, ⟨Stage566.overrides,Stage566.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 566 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2165 (ordinaryHeadBands% 2165,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 564 Rebate800OrdinaryScanReads562To564.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 564<headSlot k) (high : headSlot k≤566) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 565 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 566 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 565=2165 by decide +kernel] at lower
  rw [show firstHeadScore 566=2166 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2165≤k := lower.trans starts
  have beforeEnd : k<2174 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 564 566
    Rebate800OrdinaryScanReads562To564.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads564To566

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads566To568

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage567

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23898,.truncation 4⟩, ⟨28264,.truncation 2⟩, ⟨31771,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26098,.truncation 3⟩, ⟨30404,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23889,.truncation 4⟩, ⟨27835,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32571,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25800,.truncation 3⟩, ⟨26097,.neighbor⟩, ⟨30001,.truncation 1⟩, ⟨30404,.neighbor⟩, ⟨30430,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23881,.truncation 4⟩, ⟨27835,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33371,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25800,.truncation 3⟩, ⟨26097,.neighbor⟩, ⟨30001,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23872,.truncation 4⟩, ⟨27835,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25792,.truncation 3⟩, ⟨25793,.neighbor⟩, ⟨25794,.truncation 3⟩, ⟨26097,.neighbor⟩, ⟨30001,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage567

namespace Stage568

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23877,.truncation 4⟩, ⟨28262,.truncation 2⟩, ⟨31770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26094,.truncation 3⟩, ⟨30402,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23865,.truncation 4⟩, ⟨27832,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32570,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25795,.truncation 3⟩, ⟨25796,.neighbor⟩, ⟨25799,.truncation 3⟩, ⟨26094,.neighbor⟩, ⟨29999,.truncation 1⟩, ⟨30402,.neighbor⟩, ⟨30429,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23853,.truncation 4⟩, ⟨27832,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33370,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25795,.truncation 3⟩, ⟨25796,.neighbor⟩, ⟨25799,.truncation 3⟩, ⟨26094,.neighbor⟩, ⟨29999,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23841,.truncation 4⟩, ⟨27832,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25786,.truncation 3⟩, ⟨25789,.neighbor⟩, ⟨25790,.truncation 3⟩, ⟨26094,.neighbor⟩, ⟨29999,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage568

private def plans : List Plan := [⟨Stage567.overrides,Stage567.pieces⟩, ⟨Stage568.overrides,Stage568.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 568 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2167 (ordinaryHeadBands% 2167,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 566 Rebate800OrdinaryScanReads564To566.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 566<headSlot k) (high : headSlot k≤568) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 567 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 568 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 567=2167 by decide +kernel] at lower
  rw [show firstHeadScore 568=2168 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2167≤k := lower.trans starts
  have beforeEnd : k<2176 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 566 568
    Rebate800OrdinaryScanReads564To566.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads566To568

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads568To570

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage569

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23881,.truncation 4⟩, ⟨28260,.truncation 2⟩, ⟨31769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26091,.truncation 3⟩, ⟨30400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23871,.truncation 4⟩, ⟨27829,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25795,.truncation 3⟩, ⟨25797,.neighbor⟩, ⟨25798,.truncation 3⟩, ⟨26091,.neighbor⟩, ⟨29997,.truncation 1⟩, ⟨30400,.neighbor⟩, ⟨30428,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23860,.truncation 4⟩, ⟨27829,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25795,.truncation 3⟩, ⟨26091,.neighbor⟩, ⟨29997,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23850,.truncation 4⟩, ⟨27829,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25784,.truncation 3⟩, ⟨26091,.neighbor⟩, ⟨29997,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage569

namespace Stage570

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23876,.truncation 4⟩, ⟨28257,.truncation 2⟩, ⟨31768,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26087,.truncation 3⟩, ⟨30398,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23865,.truncation 4⟩, ⟨27826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32568,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25792,.truncation 3⟩, ⟨25793,.neighbor⟩, ⟨25795,.truncation 3⟩, ⟨26087,.neighbor⟩, ⟨29995,.truncation 1⟩, ⟨30398,.neighbor⟩, ⟨30426,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23855,.truncation 4⟩, ⟨27826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33368,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25792,.truncation 3⟩, ⟨25793,.neighbor⟩, ⟨25794,.truncation 3⟩, ⟨26087,.neighbor⟩, ⟨29995,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23844,.truncation 4⟩, ⟨27826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25783,.truncation 3⟩, ⟨26087,.neighbor⟩, ⟨29995,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage570

private def plans : List Plan := [⟨Stage569.overrides,Stage569.pieces⟩, ⟨Stage570.overrides,Stage570.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 570 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2169 (ordinaryHeadBands% 2169,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 568 Rebate800OrdinaryScanReads566To568.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 568<headSlot k) (high : headSlot k≤570) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 569 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 570 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 569=2169 by decide +kernel] at lower
  rw [show firstHeadScore 570=2170 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2169≤k := lower.trans starts
  have beforeEnd : k<2178 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 568 570
    Rebate800OrdinaryScanReads566To568.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads568To570

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads570To572

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage571

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23841,.truncation 4⟩, ⟨28255,.truncation 2⟩, ⟨31767,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26084,.truncation 3⟩, ⟨30396,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23824,.truncation 4⟩, ⟨27823,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32567,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25791,.truncation 3⟩, ⟨26084,.neighbor⟩, ⟨29993,.truncation 1⟩, ⟨30396,.neighbor⟩, ⟨30426,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23807,.truncation 4⟩, ⟨27823,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33367,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25791,.truncation 3⟩, ⟨26084,.neighbor⟩, ⟨29993,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23791,.truncation 4⟩, ⟨27823,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25781,.truncation 3⟩, ⟨26084,.neighbor⟩, ⟨29993,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage571

namespace Stage572

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23878,.truncation 4⟩, ⟨28253,.truncation 2⟩, ⟨31766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26081,.truncation 3⟩, ⟨30394,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23870,.truncation 4⟩, ⟨27820,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32566,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25785,.truncation 3⟩, ⟨26081,.neighbor⟩, ⟨29991,.truncation 1⟩, ⟨30394,.neighbor⟩, ⟨30424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23861,.truncation 4⟩, ⟨27820,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33366,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25785,.truncation 3⟩, ⟨26081,.neighbor⟩, ⟨29991,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23853,.truncation 4⟩, ⟨27820,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25773,.truncation 3⟩, ⟨25774,.neighbor⟩, ⟨25776,.truncation 3⟩, ⟨25777,.neighbor⟩, ⟨25779,.truncation 3⟩, ⟨26081,.neighbor⟩, ⟨29991,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage572

private def plans : List Plan := [⟨Stage571.overrides,Stage571.pieces⟩, ⟨Stage572.overrides,Stage572.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 572 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2171 (ordinaryHeadBands% 2171,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 570 Rebate800OrdinaryScanReads568To570.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 570<headSlot k) (high : headSlot k≤572) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 571 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 572 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 571=2171 by decide +kernel] at lower
  rw [show firstHeadScore 572=2172 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2171≤k := lower.trans starts
  have beforeEnd : k<2180 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 570 572
    Rebate800OrdinaryScanReads568To570.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads570To572

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads572To574

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage573

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23873,.truncation 4⟩, ⟨28250,.truncation 2⟩, ⟨31765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26077,.truncation 3⟩, ⟨30392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23865,.truncation 4⟩, ⟨27817,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25783,.truncation 3⟩, ⟨26077,.neighbor⟩, ⟨29989,.truncation 1⟩, ⟨30392,.neighbor⟩, ⟨30422,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23856,.truncation 4⟩, ⟨27817,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25783,.truncation 3⟩, ⟨26077,.neighbor⟩, ⟨29989,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23847,.truncation 4⟩, ⟨27817,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25768,.truncation 3⟩, ⟨25769,.neighbor⟩, ⟨25771,.truncation 3⟩, ⟨26077,.neighbor⟩, ⟨29989,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage573

namespace Stage574

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23873,.truncation 4⟩, ⟨28248,.truncation 2⟩, ⟨31764,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26074,.truncation 3⟩, ⟨30390,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23866,.truncation 4⟩, ⟨27814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32564,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25779,.truncation 3⟩, ⟨26074,.neighbor⟩, ⟨29987,.truncation 1⟩, ⟨30390,.neighbor⟩, ⟨30421,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23859,.truncation 4⟩, ⟨27814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33364,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25779,.truncation 3⟩, ⟨26074,.neighbor⟩, ⟨29987,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23851,.truncation 4⟩, ⟨27814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25767,.truncation 3⟩, ⟨26074,.neighbor⟩, ⟨29987,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage574

private def plans : List Plan := [⟨Stage573.overrides,Stage573.pieces⟩, ⟨Stage574.overrides,Stage574.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 574 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2173 (ordinaryHeadBands% 2173,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 572 Rebate800OrdinaryScanReads570To572.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 572<headSlot k) (high : headSlot k≤574) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 573 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 574 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 573=2173 by decide +kernel] at lower
  rw [show firstHeadScore 574=2174 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2173≤k := lower.trans starts
  have beforeEnd : k<2182 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 572 574
    Rebate800OrdinaryScanReads570To572.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads572To574

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads574To576

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage575

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23841,.truncation 4⟩, ⟨28245,.truncation 2⟩, ⟨31763,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26070,.truncation 3⟩, ⟨30388,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23827,.truncation 4⟩, ⟨27811,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32563,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25773,.truncation 3⟩, ⟨25774,.neighbor⟩, ⟨25776,.truncation 3⟩, ⟨26070,.neighbor⟩, ⟨29985,.truncation 1⟩, ⟨30388,.neighbor⟩, ⟨30420,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23814,.truncation 4⟩, ⟨27811,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33363,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25773,.truncation 3⟩, ⟨25774,.neighbor⟩, ⟨25776,.truncation 3⟩, ⟨26070,.neighbor⟩, ⟨29985,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23800,.truncation 4⟩, ⟨27811,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25763,.truncation 3⟩, ⟨25764,.neighbor⟩, ⟨25765,.truncation 3⟩, ⟨25766,.neighbor⟩, ⟨25767,.truncation 3⟩, ⟨26070,.neighbor⟩, ⟨29985,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage575

namespace Stage576

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23851,.truncation 4⟩, ⟨28243,.truncation 2⟩, ⟨31762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26067,.truncation 3⟩, ⟨30386,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23841,.truncation 4⟩, ⟨27808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32562,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25768,.truncation 3⟩, ⟨25769,.neighbor⟩, ⟨25771,.truncation 3⟩, ⟨26067,.neighbor⟩, ⟨29983,.truncation 1⟩, ⟨30386,.neighbor⟩, ⟨30418,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23830,.truncation 4⟩, ⟨27808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33362,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25768,.truncation 3⟩, ⟨25769,.neighbor⟩, ⟨25771,.truncation 3⟩, ⟨26067,.neighbor⟩, ⟨29983,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23820,.truncation 4⟩, ⟨27808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25760,.truncation 3⟩, ⟨25761,.neighbor⟩, ⟨25763,.truncation 3⟩, ⟨26067,.neighbor⟩, ⟨29983,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage576

private def plans : List Plan := [⟨Stage575.overrides,Stage575.pieces⟩, ⟨Stage576.overrides,Stage576.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 576 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2175 (ordinaryHeadBands% 2175,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 574 Rebate800OrdinaryScanReads572To574.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 574<headSlot k) (high : headSlot k≤576) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 575 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 576 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 575=2175 by decide +kernel] at lower
  rw [show firstHeadScore 576=2176 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2175≤k := lower.trans starts
  have beforeEnd : k<2184 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 574 576
    Rebate800OrdinaryScanReads572To574.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads574To576

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads576To578

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage577

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23846,.truncation 4⟩, ⟨28241,.truncation 2⟩, ⟨31761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26064,.truncation 3⟩, ⟨30384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23836,.truncation 4⟩, ⟨27805,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25768,.truncation 3⟩, ⟨26064,.neighbor⟩, ⟨29981,.truncation 1⟩, ⟨30384,.neighbor⟩, ⟨30417,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23825,.truncation 4⟩, ⟨27805,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25767,.truncation 3⟩, ⟨26064,.neighbor⟩, ⟨29981,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23814,.truncation 4⟩, ⟨27805,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25756,.truncation 3⟩, ⟨25762,.neighbor⟩, ⟨25763,.truncation 3⟩, ⟨26064,.neighbor⟩, ⟨29981,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage577

namespace Stage578

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23829,.truncation 4⟩, ⟨28238,.truncation 2⟩, ⟨31760,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26060,.truncation 3⟩, ⟨30382,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23816,.truncation 4⟩, ⟨27802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32560,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25767,.truncation 3⟩, ⟨26060,.neighbor⟩, ⟨29979,.truncation 1⟩, ⟨30382,.neighbor⟩, ⟨30416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23802,.truncation 4⟩, ⟨27802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33360,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25763,.truncation 3⟩, ⟨25764,.neighbor⟩, ⟨25767,.truncation 3⟩, ⟨26060,.neighbor⟩, ⟨29979,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23789,.truncation 4⟩, ⟨27802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25755,.truncation 3⟩, ⟨26060,.neighbor⟩, ⟨29979,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage578

private def plans : List Plan := [⟨Stage577.overrides,Stage577.pieces⟩, ⟨Stage578.overrides,Stage578.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 578 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2177 (ordinaryHeadBands% 2177,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 576 Rebate800OrdinaryScanReads574To576.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 576<headSlot k) (high : headSlot k≤578) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 577 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 578 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 577=2177 by decide +kernel] at lower
  rw [show firstHeadScore 578=2178 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2177≤k := lower.trans starts
  have beforeEnd : k<2186 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 576 578
    Rebate800OrdinaryScanReads574To576.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads576To578

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads578To580

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage579

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23849,.truncation 4⟩, ⟨28236,.truncation 2⟩, ⟨31759,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26057,.truncation 3⟩, ⟨30380,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23842,.truncation 4⟩, ⟨27799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32559,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25760,.truncation 3⟩, ⟨25761,.neighbor⟩, ⟨25763,.truncation 3⟩, ⟨26057,.neighbor⟩, ⟨29977,.truncation 1⟩, ⟨30380,.neighbor⟩, ⟨30414,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23833,.truncation 4⟩, ⟨27799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33359,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25760,.truncation 3⟩, ⟨25761,.neighbor⟩, ⟨25763,.truncation 3⟩, ⟨26057,.neighbor⟩, ⟨29977,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23825,.truncation 4⟩, ⟨27799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25744,.truncation 3⟩, ⟨25745,.neighbor⟩, ⟨25749,.truncation 3⟩, ⟨25751,.neighbor⟩, ⟨25752,.truncation 3⟩, ⟨26057,.neighbor⟩, ⟨29977,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage579

namespace Stage580

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23819,.truncation 4⟩, ⟨28234,.truncation 2⟩, ⟨31758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26054,.truncation 3⟩, ⟨30378,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23805,.truncation 4⟩, ⟨27796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32558,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25756,.truncation 3⟩, ⟨25757,.neighbor⟩, ⟨25759,.truncation 3⟩, ⟨25761,.neighbor⟩, ⟨25763,.truncation 3⟩, ⟨26054,.neighbor⟩, ⟨29976,.truncation 1⟩, ⟨30378,.neighbor⟩, ⟨30413,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23791,.truncation 4⟩, ⟨27796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33358,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25756,.truncation 3⟩, ⟨25757,.neighbor⟩, ⟨25758,.truncation 3⟩, ⟨25762,.neighbor⟩, ⟨25763,.truncation 3⟩, ⟨26054,.neighbor⟩, ⟨29976,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23777,.truncation 4⟩, ⟨27796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25744,.truncation 3⟩, ⟨25747,.neighbor⟩, ⟨25748,.truncation 3⟩, ⟨26054,.neighbor⟩, ⟨29976,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage580

private def plans : List Plan := [⟨Stage579.overrides,Stage579.pieces⟩, ⟨Stage580.overrides,Stage580.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 580 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2179 (ordinaryHeadBands% 2179,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 578 Rebate800OrdinaryScanReads576To578.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 578<headSlot k) (high : headSlot k≤580) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 579 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 580 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 579=2179 by decide +kernel] at lower
  rw [show firstHeadScore 580=2180 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2179≤k := lower.trans starts
  have beforeEnd : k<2188 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 578 580
    Rebate800OrdinaryScanReads576To578.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads578To580

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads580To582

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage581

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23829,.truncation 4⟩, ⟨28231,.truncation 2⟩, ⟨31757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26050,.truncation 3⟩, ⟨30376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23818,.truncation 4⟩, ⟨27794,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25755,.truncation 3⟩, ⟨26050,.neighbor⟩, ⟨29974,.truncation 1⟩, ⟨30376,.neighbor⟩, ⟨30412,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23807,.truncation 4⟩, ⟨27794,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25755,.truncation 3⟩, ⟨26050,.neighbor⟩, ⟨29974,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23796,.truncation 4⟩, ⟨27794,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25742,.truncation 3⟩, ⟨26050,.neighbor⟩, ⟨29974,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage581

namespace Stage582

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23824,.truncation 4⟩, ⟨28229,.truncation 2⟩, ⟨31756,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26047,.truncation 3⟩, ⟨30374,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23813,.truncation 4⟩, ⟨27791,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32556,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25752,.truncation 3⟩, ⟨26047,.neighbor⟩, ⟨29972,.truncation 1⟩, ⟨30374,.neighbor⟩, ⟨30410,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23802,.truncation 4⟩, ⟨27791,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33356,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25752,.truncation 3⟩, ⟨26047,.neighbor⟩, ⟨29972,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23791,.truncation 4⟩, ⟨27791,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25738,.truncation 3⟩, ⟨25739,.neighbor⟩, ⟨25740,.truncation 3⟩, ⟨26047,.neighbor⟩, ⟨29972,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage582

private def plans : List Plan := [⟨Stage581.overrides,Stage581.pieces⟩, ⟨Stage582.overrides,Stage582.pieces⟩]

def packed := Rebate800OrdinaryBoundary582.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2181 (ordinaryHeadBands% 2181,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 580 Rebate800OrdinaryScanReads578To580.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 580<headSlot k) (high : headSlot k≤582) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 581 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 582 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 581=2181 by decide +kernel] at lower
  rw [show firstHeadScore 582=2182 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2181≤k := lower.trans starts
  have beforeEnd : k<2190 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 580 582
    Rebate800OrdinaryScanReads578To580.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads580To582

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch550To582

theorem certified : Rebate800StageReads.CertifiedBlock 25000 550 582 Rebate800OrdinaryBoundary550.packed Rebate800OrdinaryBoundary582.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads550To552.block).append Rebate800OrdinaryScanReads552To554.block).append Rebate800OrdinaryScanReads554To556.block).append Rebate800OrdinaryScanReads556To558.block).append Rebate800OrdinaryScanReads558To560.block).append Rebate800OrdinaryScanReads560To562.block).append Rebate800OrdinaryScanReads562To564.block).append Rebate800OrdinaryScanReads564To566.block).append Rebate800OrdinaryScanReads566To568.block).append Rebate800OrdinaryScanReads568To570.block).append Rebate800OrdinaryScanReads570To572.block).append Rebate800OrdinaryScanReads572To574.block).append Rebate800OrdinaryScanReads574To576.block).append Rebate800OrdinaryScanReads576To578.block).append Rebate800OrdinaryScanReads578To580.block).append Rebate800OrdinaryScanReads580To582.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch550To582
