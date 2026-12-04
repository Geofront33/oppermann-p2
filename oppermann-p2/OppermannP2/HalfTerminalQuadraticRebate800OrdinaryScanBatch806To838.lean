import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary806
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary838

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads806To808

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage807

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22835,.truncation 4⟩, ⟨27700,.truncation 2⟩, ⟨31531,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25293,.truncation 3⟩, ⟨29924,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22824,.truncation 4⟩, ⟨27124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32331,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24987,.truncation 3⟩, ⟨24988,.neighbor⟩, ⟨24989,.truncation 3⟩, ⟨24990,.neighbor⟩, ⟨24991,.truncation 3⟩, ⟨25293,.neighbor⟩, ⟨29530,.truncation 1⟩, ⟨29924,.neighbor⟩, ⟨30106,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22814,.truncation 4⟩, ⟨27124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33131,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24987,.truncation 3⟩, ⟨24988,.neighbor⟩, ⟨24989,.truncation 3⟩, ⟨25293,.neighbor⟩, ⟨29530,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22803,.truncation 4⟩, ⟨27124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33931,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24967,.truncation 3⟩, ⟨25293,.neighbor⟩, ⟨29530,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage807

namespace Stage808

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22816,.truncation 4⟩, ⟨27698,.truncation 2⟩, ⟨31530,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25290,.truncation 3⟩, ⟨29922,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22802,.truncation 4⟩, ⟨27121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32330,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24987,.truncation 3⟩, ⟨25290,.neighbor⟩, ⟨29528,.truncation 1⟩, ⟨29922,.neighbor⟩, ⟨30105,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22789,.truncation 4⟩, ⟨27121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33130,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24984,.truncation 3⟩, ⟨24985,.neighbor⟩, ⟨24987,.truncation 3⟩, ⟨25290,.neighbor⟩, ⟨29528,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22776,.truncation 4⟩, ⟨27121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24964,.truncation 3⟩, ⟨24966,.neighbor⟩, ⟨24967,.truncation 3⟩, ⟨25290,.neighbor⟩, ⟨29528,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage808

private def plans : List Plan := [⟨Stage807.overrides,Stage807.pieces⟩, ⟨Stage808.overrides,Stage808.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 808 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2407 (ordinaryHeadBands% 2407,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 806 Rebate800OrdinaryBoundary806.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 806<headSlot k) (high : headSlot k≤808) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 807 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 808 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 807=2407 by decide +kernel] at lower
  rw [show firstHeadScore 808=2408 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2407≤k := lower.trans starts
  have beforeEnd : k<2416 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 806 808
    Rebate800OrdinaryBoundary806.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads806To808

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads808To810

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage809

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22816,.truncation 4⟩, ⟨27695,.truncation 2⟩, ⟨31529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25286,.truncation 3⟩, ⟨29920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22803,.truncation 4⟩, ⟨27118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24984,.truncation 3⟩, ⟨24985,.neighbor⟩, ⟨24986,.truncation 3⟩, ⟨25286,.neighbor⟩, ⟨29526,.truncation 1⟩, ⟨29920,.neighbor⟩, ⟨30104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22791,.truncation 4⟩, ⟨27118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24980,.truncation 3⟩, ⟨24981,.neighbor⟩, ⟨24984,.truncation 3⟩, ⟨25286,.neighbor⟩, ⟨29526,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22778,.truncation 4⟩, ⟨27118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24959,.truncation 3⟩, ⟨24960,.neighbor⟩, ⟨24963,.truncation 3⟩, ⟨25286,.neighbor⟩, ⟨29526,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage809

namespace Stage810

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22829,.truncation 4⟩, ⟨27693,.truncation 2⟩, ⟨31528,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25283,.truncation 3⟩, ⟨29918,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22820,.truncation 4⟩, ⟨27115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32328,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24979,.truncation 3⟩, ⟨24982,.neighbor⟩, ⟨24983,.truncation 3⟩, ⟨25283,.neighbor⟩, ⟨29524,.truncation 1⟩, ⟨29918,.neighbor⟩, ⟨30102,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22811,.truncation 4⟩, ⟨27115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33128,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24979,.truncation 3⟩, ⟨24982,.neighbor⟩, ⟨24983,.truncation 3⟩, ⟨25283,.neighbor⟩, ⟨29524,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22802,.truncation 4⟩, ⟨27115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33928,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24957,.truncation 3⟩, ⟨25283,.neighbor⟩, ⟨29524,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage810

private def plans : List Plan := [⟨Stage809.overrides,Stage809.pieces⟩, ⟨Stage810.overrides,Stage810.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 810 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2409 (ordinaryHeadBands% 2409,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 808 Rebate800OrdinaryScanReads806To808.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 808<headSlot k) (high : headSlot k≤810) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 809 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 810 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 809=2409 by decide +kernel] at lower
  rw [show firstHeadScore 810=2410 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2409≤k := lower.trans starts
  have beforeEnd : k<2418 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 808 810
    Rebate800OrdinaryScanReads806To808.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads808To810

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads810To812

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage811

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22809,.truncation 4⟩, ⟨27691,.truncation 2⟩, ⟨31527,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25280,.truncation 3⟩, ⟨29916,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22796,.truncation 4⟩, ⟨27112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32327,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24979,.truncation 3⟩, ⟨25280,.neighbor⟩, ⟨29522,.truncation 1⟩, ⟨29916,.neighbor⟩, ⟨30101,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22784,.truncation 4⟩, ⟨27112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33127,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24977,.truncation 3⟩, ⟨25280,.neighbor⟩, ⟨29522,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22772,.truncation 4⟩, ⟨27112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33927,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24951,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨24956,.truncation 3⟩, ⟨25280,.neighbor⟩, ⟨29522,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage811

namespace Stage812

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22817,.truncation 4⟩, ⟨27688,.truncation 2⟩, ⟨31526,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25276,.truncation 3⟩, ⟨29914,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22807,.truncation 4⟩, ⟨27109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32326,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24972,.truncation 3⟩, ⟨24973,.neighbor⟩, ⟨24975,.truncation 3⟩, ⟨25276,.neighbor⟩, ⟨29520,.truncation 1⟩, ⟨29914,.neighbor⟩, ⟨30100,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22798,.truncation 4⟩, ⟨27109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33126,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24971,.truncation 3⟩, ⟨24974,.neighbor⟩, ⟨24975,.truncation 3⟩, ⟨25276,.neighbor⟩, ⟨29520,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22788,.truncation 4⟩, ⟨27109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24948,.truncation 3⟩, ⟨24950,.neighbor⟩, ⟨24951,.truncation 3⟩, ⟨25276,.neighbor⟩, ⟨29520,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage812

private def plans : List Plan := [⟨Stage811.overrides,Stage811.pieces⟩, ⟨Stage812.overrides,Stage812.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 812 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2411 (ordinaryHeadBands% 2411,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 810 Rebate800OrdinaryScanReads808To810.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 810<headSlot k) (high : headSlot k≤812) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 811 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 812 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 811=2411 by decide +kernel] at lower
  rw [show firstHeadScore 812=2412 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2411≤k := lower.trans starts
  have beforeEnd : k<2420 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 810 812
    Rebate800OrdinaryScanReads808To810.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads810To812

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads812To814

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage813

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22808,.truncation 4⟩, ⟨27686,.truncation 2⟩, ⟨31525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25273,.truncation 3⟩, ⟨29912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22797,.truncation 4⟩, ⟨27106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24969,.truncation 3⟩, ⟨24970,.neighbor⟩, ⟨24971,.truncation 3⟩, ⟨24974,.neighbor⟩, ⟨24975,.truncation 3⟩, ⟨25273,.neighbor⟩, ⟨29518,.truncation 1⟩, ⟨29912,.neighbor⟩, ⟨30098,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22787,.truncation 4⟩, ⟨27106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24969,.truncation 3⟩, ⟨24970,.neighbor⟩, ⟨24971,.truncation 3⟩, ⟨25273,.neighbor⟩, ⟨29518,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22776,.truncation 4⟩, ⟨27106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24944,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨24947,.truncation 3⟩, ⟨25273,.neighbor⟩, ⟨29518,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage813

namespace Stage814

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22805,.truncation 4⟩, ⟨27684,.truncation 2⟩, ⟨31524,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25270,.truncation 3⟩, ⟨29910,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22795,.truncation 4⟩, ⟨27103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32324,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24968,.truncation 3⟩, ⟨24970,.neighbor⟩, ⟨24971,.truncation 3⟩, ⟨25270,.neighbor⟩, ⟨29516,.truncation 1⟩, ⟨29910,.neighbor⟩, ⟨30097,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22784,.truncation 4⟩, ⟨27103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33124,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24967,.truncation 3⟩, ⟨25270,.neighbor⟩, ⟨29516,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22774,.truncation 4⟩, ⟨27103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33924,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24943,.truncation 3⟩, ⟨25270,.neighbor⟩, ⟨29516,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage814

private def plans : List Plan := [⟨Stage813.overrides,Stage813.pieces⟩, ⟨Stage814.overrides,Stage814.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 814 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2413 (ordinaryHeadBands% 2413,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 812 Rebate800OrdinaryScanReads810To812.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 812<headSlot k) (high : headSlot k≤814) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 813 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 814 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 813=2413 by decide +kernel] at lower
  rw [show firstHeadScore 814=2414 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2413≤k := lower.trans starts
  have beforeEnd : k<2422 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 812 814
    Rebate800OrdinaryScanReads810To812.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads812To814

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads814To816

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage815

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22798,.truncation 4⟩, ⟨27681,.truncation 2⟩, ⟨31523,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25266,.truncation 3⟩, ⟨29908,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22787,.truncation 4⟩, ⟨27100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32323,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24967,.truncation 3⟩, ⟨25266,.neighbor⟩, ⟨29514,.truncation 1⟩, ⟨29908,.neighbor⟩, ⟨30096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22776,.truncation 4⟩, ⟨27100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33123,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24967,.truncation 3⟩, ⟨25266,.neighbor⟩, ⟨29514,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22765,.truncation 4⟩, ⟨27100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33923,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24940,.truncation 3⟩, ⟨25266,.neighbor⟩, ⟨29514,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage815

namespace Stage816

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22798,.truncation 4⟩, ⟨27679,.truncation 2⟩, ⟨31522,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25263,.truncation 3⟩, ⟨29906,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22788,.truncation 4⟩, ⟨27097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32322,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24963,.truncation 3⟩, ⟨25263,.neighbor⟩, ⟨29512,.truncation 1⟩, ⟨29906,.neighbor⟩, ⟨30094,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22778,.truncation 4⟩, ⟨27097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33122,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24959,.truncation 3⟩, ⟨24960,.neighbor⟩, ⟨24963,.truncation 3⟩, ⟨25263,.neighbor⟩, ⟨29512,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22768,.truncation 4⟩, ⟨27097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24932,.truncation 3⟩, ⟨24933,.neighbor⟩, ⟨24935,.truncation 3⟩, ⟨24936,.neighbor⟩, ⟨24938,.truncation 3⟩, ⟨25263,.neighbor⟩, ⟨29512,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage816

private def plans : List Plan := [⟨Stage815.overrides,Stage815.pieces⟩, ⟨Stage816.overrides,Stage816.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 816 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2415 (ordinaryHeadBands% 2415,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 814 Rebate800OrdinaryScanReads812To814.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 814<headSlot k) (high : headSlot k≤816) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 815 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 816 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 815=2415 by decide +kernel] at lower
  rw [show firstHeadScore 816=2416 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2415≤k := lower.trans starts
  have beforeEnd : k<2424 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 814 816
    Rebate800OrdinaryScanReads812To814.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads814To816

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads816To818

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage817

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22790,.truncation 4⟩, ⟨27677,.truncation 2⟩, ⟨31521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25260,.truncation 3⟩, ⟨29904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22779,.truncation 4⟩, ⟨27094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24959,.truncation 3⟩, ⟨24961,.neighbor⟩, ⟨24963,.truncation 3⟩, ⟨25260,.neighbor⟩, ⟨29510,.truncation 1⟩, ⟨29904,.neighbor⟩, ⟨30093,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22768,.truncation 4⟩, ⟨27094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24957,.truncation 3⟩, ⟨25260,.neighbor⟩, ⟨29510,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22757,.truncation 4⟩, ⟨27094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24932,.truncation 3⟩, ⟨24934,.neighbor⟩, ⟨24935,.truncation 3⟩, ⟨25260,.neighbor⟩, ⟨29510,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage817

namespace Stage818

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22760,.truncation 4⟩, ⟨27674,.truncation 2⟩, ⟨31520,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25256,.truncation 3⟩, ⟨29902,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22744,.truncation 4⟩, ⟨27091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32320,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24957,.truncation 3⟩, ⟨25256,.neighbor⟩, ⟨29508,.truncation 1⟩, ⟨29902,.neighbor⟩, ⟨30092,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22728,.truncation 4⟩, ⟨27091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33120,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24951,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨24957,.truncation 3⟩, ⟨25256,.neighbor⟩, ⟨29508,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22713,.truncation 4⟩, ⟨27091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33920,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24931,.truncation 3⟩, ⟨25256,.neighbor⟩, ⟨29508,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage818

private def plans : List Plan := [⟨Stage817.overrides,Stage817.pieces⟩, ⟨Stage818.overrides,Stage818.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 818 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2417 (ordinaryHeadBands% 2417,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 816 Rebate800OrdinaryScanReads814To816.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 816<headSlot k) (high : headSlot k≤818) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 817 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 818 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 817=2417 by decide +kernel] at lower
  rw [show firstHeadScore 818=2418 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2417≤k := lower.trans starts
  have beforeEnd : k<2426 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 816 818
    Rebate800OrdinaryScanReads814To816.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads816To818

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads818To820

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage819

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22790,.truncation 4⟩, ⟨27672,.truncation 2⟩, ⟨31519,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25253,.truncation 3⟩, ⟨29900,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22781,.truncation 4⟩, ⟨27088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32319,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24951,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨24953,.truncation 3⟩, ⟨25253,.neighbor⟩, ⟨29506,.truncation 1⟩, ⟨29900,.neighbor⟩, ⟨30090,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22772,.truncation 4⟩, ⟨27088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33119,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24951,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨24953,.truncation 3⟩, ⟨25253,.neighbor⟩, ⟨29506,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22763,.truncation 4⟩, ⟨27088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33919,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24926,.truncation 3⟩, ⟨25253,.neighbor⟩, ⟨29506,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage819

namespace Stage820

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22777,.truncation 4⟩, ⟨27670,.truncation 2⟩, ⟨31518,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25250,.truncation 3⟩, ⟨29898,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22766,.truncation 4⟩, ⟨27085,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32318,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24945,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨24948,.truncation 3⟩, ⟨24950,.neighbor⟩, ⟨24951,.truncation 3⟩, ⟨25250,.neighbor⟩, ⟨29504,.truncation 1⟩, ⟨29898,.neighbor⟩, ⟨30089,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22755,.truncation 4⟩, ⟨27085,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33118,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24944,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨24947,.truncation 3⟩, ⟨25250,.neighbor⟩, ⟨29504,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22744,.truncation 4⟩, ⟨27085,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24923,.truncation 3⟩, ⟨25250,.neighbor⟩, ⟨29504,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage820

private def plans : List Plan := [⟨Stage819.overrides,Stage819.pieces⟩, ⟨Stage820.overrides,Stage820.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 820 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2419 (ordinaryHeadBands% 2419,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 818 Rebate800OrdinaryScanReads816To818.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 818<headSlot k) (high : headSlot k≤820) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 819 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 820 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 819=2419 by decide +kernel] at lower
  rw [show firstHeadScore 820=2420 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2419≤k := lower.trans starts
  have beforeEnd : k<2428 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 818 820
    Rebate800OrdinaryScanReads816To818.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads818To820

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads820To822

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage821

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22769,.truncation 4⟩, ⟨27667,.truncation 2⟩, ⟨31517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25246,.truncation 3⟩, ⟨29896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22757,.truncation 4⟩, ⟨27082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24944,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨24947,.truncation 3⟩, ⟨25246,.neighbor⟩, ⟨29502,.truncation 1⟩, ⟨29896,.neighbor⟩, ⟨30088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22746,.truncation 4⟩, ⟨27082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24943,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨24947,.truncation 3⟩, ⟨25246,.neighbor⟩, ⟨29502,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22735,.truncation 4⟩, ⟨27082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24918,.truncation 3⟩, ⟨24919,.neighbor⟩, ⟨24920,.truncation 3⟩, ⟨25246,.neighbor⟩, ⟨29502,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage821

namespace Stage822

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22773,.truncation 4⟩, ⟨27665,.truncation 2⟩, ⟨31516,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25243,.truncation 3⟩, ⟨29894,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22763,.truncation 4⟩, ⟨27079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32316,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24943,.truncation 3⟩, ⟨25243,.neighbor⟩, ⟨29500,.truncation 1⟩, ⟨29894,.neighbor⟩, ⟨30086,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22753,.truncation 4⟩, ⟨27079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33116,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24942,.truncation 3⟩, ⟨25243,.neighbor⟩, ⟨29500,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22743,.truncation 4⟩, ⟨27079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33916,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24912,.truncation 3⟩, ⟨24914,.neighbor⟩, ⟨24916,.truncation 3⟩, ⟨25243,.neighbor⟩, ⟨29500,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage822

private def plans : List Plan := [⟨Stage821.overrides,Stage821.pieces⟩, ⟨Stage822.overrides,Stage822.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 822 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2421 (ordinaryHeadBands% 2421,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 820 Rebate800OrdinaryScanReads818To820.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 820<headSlot k) (high : headSlot k≤822) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 821 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 822 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 821=2421 by decide +kernel] at lower
  rw [show firstHeadScore 822=2422 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2421≤k := lower.trans starts
  have beforeEnd : k<2430 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 820 822
    Rebate800OrdinaryScanReads818To820.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads820To822

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads822To824

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage823

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22763,.truncation 4⟩, ⟨27663,.truncation 2⟩, ⟨31515,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25240,.truncation 3⟩, ⟨29892,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22751,.truncation 4⟩, ⟨27076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32315,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24940,.truncation 3⟩, ⟨25240,.neighbor⟩, ⟨29498,.truncation 1⟩, ⟨29892,.neighbor⟩, ⟨30085,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22740,.truncation 4⟩, ⟨27076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33115,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24938,.truncation 3⟩, ⟨24939,.neighbor⟩, ⟨24940,.truncation 3⟩, ⟨25240,.neighbor⟩, ⟨29498,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22729,.truncation 4⟩, ⟨27076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33915,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24909,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24912,.truncation 3⟩, ⟨25240,.neighbor⟩, ⟨29498,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage823

namespace Stage824

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22761,.truncation 4⟩, ⟨27660,.truncation 2⟩, ⟨31514,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25236,.truncation 3⟩, ⟨29890,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22751,.truncation 4⟩, ⟨27073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32314,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24932,.truncation 3⟩, ⟨24933,.neighbor⟩, ⟨24935,.truncation 3⟩, ⟨24936,.neighbor⟩, ⟨24938,.truncation 3⟩, ⟨25236,.neighbor⟩, ⟨29496,.truncation 1⟩, ⟨29890,.neighbor⟩, ⟨30083,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22740,.truncation 4⟩, ⟨27073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33114,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24932,.truncation 3⟩, ⟨24934,.neighbor⟩, ⟨24935,.truncation 3⟩, ⟨25236,.neighbor⟩, ⟨29496,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22730,.truncation 4⟩, ⟨27073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24904,.truncation 3⟩, ⟨24905,.neighbor⟩, ⟨24907,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24911,.truncation 3⟩, ⟨25236,.neighbor⟩, ⟨29496,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage824

private def plans : List Plan := [⟨Stage823.overrides,Stage823.pieces⟩, ⟨Stage824.overrides,Stage824.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 824 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2423 (ordinaryHeadBands% 2423,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 822 Rebate800OrdinaryScanReads820To822.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 822<headSlot k) (high : headSlot k≤824) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 823 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 824 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 823=2423 by decide +kernel] at lower
  rw [show firstHeadScore 824=2424 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2423≤k := lower.trans starts
  have beforeEnd : k<2432 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 822 824
    Rebate800OrdinaryScanReads820To822.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads822To824

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads824To826

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage825

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22740,.truncation 4⟩, ⟨27658,.truncation 2⟩, ⟨31513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25233,.truncation 3⟩, ⟨29888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22726,.truncation 4⟩, ⟨27070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24932,.truncation 3⟩, ⟨24934,.neighbor⟩, ⟨24935,.truncation 3⟩, ⟨25233,.neighbor⟩, ⟨29494,.truncation 1⟩, ⟨29888,.neighbor⟩, ⟨30082,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22712,.truncation 4⟩, ⟨27070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24932,.truncation 3⟩, ⟨24934,.neighbor⟩, ⟨24935,.truncation 3⟩, ⟨25233,.neighbor⟩, ⟨29494,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22699,.truncation 4⟩, ⟨27070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24904,.truncation 3⟩, ⟨24905,.neighbor⟩, ⟨24907,.truncation 3⟩, ⟨25233,.neighbor⟩, ⟨29494,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage825

namespace Stage826

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22755,.truncation 4⟩, ⟨27655,.truncation 2⟩, ⟨31512,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25230,.truncation 3⟩, ⟨29886,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22745,.truncation 4⟩, ⟨27067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32312,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24931,.truncation 3⟩, ⟨25230,.neighbor⟩, ⟨29492,.truncation 1⟩, ⟨29886,.neighbor⟩, ⟨30081,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22735,.truncation 4⟩, ⟨27067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33112,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24927,.truncation 3⟩, ⟨24930,.neighbor⟩, ⟨24931,.truncation 3⟩, ⟨25230,.neighbor⟩, ⟨29492,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22725,.truncation 4⟩, ⟨27067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33912,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24896,.truncation 3⟩, ⟨24897,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨24901,.neighbor⟩, ⟨24903,.truncation 3⟩, ⟨25230,.neighbor⟩, ⟨29492,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage826

private def plans : List Plan := [⟨Stage825.overrides,Stage825.pieces⟩, ⟨Stage826.overrides,Stage826.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 826 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2425 (ordinaryHeadBands% 2425,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 824 Rebate800OrdinaryScanReads822To824.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 824<headSlot k) (high : headSlot k≤826) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 825 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 826 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 825=2425 by decide +kernel] at lower
  rw [show firstHeadScore 826=2426 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2425≤k := lower.trans starts
  have beforeEnd : k<2434 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 824 826
    Rebate800OrdinaryScanReads822To824.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads824To826

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads826To828

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage827

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22745,.truncation 4⟩, ⟨27653,.truncation 2⟩, ⟨31511,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25226,.truncation 3⟩, ⟨29884,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22733,.truncation 4⟩, ⟨27064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32311,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24926,.truncation 3⟩, ⟨25226,.neighbor⟩, ⟨29490,.truncation 1⟩, ⟨29884,.neighbor⟩, ⟨30079,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22722,.truncation 4⟩, ⟨27064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33111,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24926,.truncation 3⟩, ⟨25226,.neighbor⟩, ⟨29490,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22711,.truncation 4⟩, ⟨27064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33911,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24896,.truncation 3⟩, ⟨24898,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨25226,.neighbor⟩, ⟨29490,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage827

namespace Stage828

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22736,.truncation 4⟩, ⟨27651,.truncation 2⟩, ⟨31510,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25223,.truncation 3⟩, ⟨29882,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22724,.truncation 4⟩, ⟨27061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32310,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24924,.truncation 3⟩, ⟨25223,.neighbor⟩, ⟨29488,.truncation 1⟩, ⟨29882,.neighbor⟩, ⟨30078,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22712,.truncation 4⟩, ⟨27061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33110,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24921,.truncation 3⟩, ⟨24922,.neighbor⟩, ⟨24923,.truncation 3⟩, ⟨25223,.neighbor⟩, ⟨29488,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22700,.truncation 4⟩, ⟨27061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24896,.truncation 3⟩, ⟨24898,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨25223,.neighbor⟩, ⟨29488,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage828

private def plans : List Plan := [⟨Stage827.overrides,Stage827.pieces⟩, ⟨Stage828.overrides,Stage828.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 828 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2427 (ordinaryHeadBands% 2427,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 826 Rebate800OrdinaryScanReads824To826.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 826<headSlot k) (high : headSlot k≤828) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 827 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 828 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 827=2427 by decide +kernel] at lower
  rw [show firstHeadScore 828=2428 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2427≤k := lower.trans starts
  have beforeEnd : k<2436 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 826 828
    Rebate800OrdinaryScanReads824To826.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads826To828

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads828To830

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage829

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22730,.truncation 4⟩, ⟨27648,.truncation 2⟩, ⟨31509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25220,.truncation 3⟩, ⟨29880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22717,.truncation 4⟩, ⟨27058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24918,.truncation 3⟩, ⟨24919,.neighbor⟩, ⟨24920,.truncation 3⟩, ⟨24922,.neighbor⟩, ⟨24923,.truncation 3⟩, ⟨25220,.neighbor⟩, ⟨29486,.truncation 1⟩, ⟨29880,.neighbor⟩, ⟨30077,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22705,.truncation 4⟩, ⟨27058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24918,.truncation 3⟩, ⟨24919,.neighbor⟩, ⟨24920,.truncation 3⟩, ⟨25220,.neighbor⟩, ⟨29486,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22693,.truncation 4⟩, ⟨27058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24889,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24891,.truncation 3⟩, ⟨24892,.neighbor⟩, ⟨24893,.truncation 3⟩, ⟨24894,.neighbor⟩, ⟨24895,.truncation 3⟩, ⟨25220,.neighbor⟩, ⟨29486,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage829

namespace Stage830

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22742,.truncation 4⟩, ⟨27646,.truncation 2⟩, ⟨31508,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25216,.truncation 3⟩, ⟨29878,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22732,.truncation 4⟩, ⟨27055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32308,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24918,.truncation 3⟩, ⟨25216,.neighbor⟩, ⟨29484,.truncation 1⟩, ⟨29878,.neighbor⟩, ⟨30075,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22723,.truncation 4⟩, ⟨27055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33108,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24909,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24912,.truncation 3⟩, ⟨24914,.neighbor⟩, ⟨24915,.truncation 3⟩, ⟨25216,.neighbor⟩, ⟨29484,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22714,.truncation 4⟩, ⟨27055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33908,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24888,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24891,.truncation 3⟩, ⟨25216,.neighbor⟩, ⟨29484,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage830

private def plans : List Plan := [⟨Stage829.overrides,Stage829.pieces⟩, ⟨Stage830.overrides,Stage830.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 830 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2429 (ordinaryHeadBands% 2429,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 828 Rebate800OrdinaryScanReads826To828.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 828<headSlot k) (high : headSlot k≤830) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 829 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 830 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 829=2429 by decide +kernel] at lower
  rw [show firstHeadScore 830=2430 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2429≤k := lower.trans starts
  have beforeEnd : k<2438 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 828 830
    Rebate800OrdinaryScanReads826To828.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads828To830

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads830To832

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage831

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22728,.truncation 4⟩, ⟨27643,.truncation 2⟩, ⟨31507,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25213,.truncation 3⟩, ⟨29876,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22717,.truncation 4⟩, ⟨27052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32307,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24909,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24912,.truncation 3⟩, ⟨25213,.neighbor⟩, ⟨29482,.truncation 1⟩, ⟨29876,.neighbor⟩, ⟨30074,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22706,.truncation 4⟩, ⟨27052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33107,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24909,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24912,.truncation 3⟩, ⟨25213,.neighbor⟩, ⟨29482,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22695,.truncation 4⟩, ⟨27052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33907,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24883,.truncation 3⟩, ⟨24884,.neighbor⟩, ⟨24885,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨24887,.truncation 3⟩, ⟨25213,.neighbor⟩, ⟨29482,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage831

namespace Stage832

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22725,.truncation 4⟩, ⟨27641,.truncation 2⟩, ⟨31506,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25209,.truncation 3⟩, ⟨29874,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22714,.truncation 4⟩, ⟨27049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32306,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24904,.truncation 3⟩, ⟨24905,.neighbor⟩, ⟨24907,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24912,.truncation 3⟩, ⟨25209,.neighbor⟩, ⟨29480,.truncation 1⟩, ⟨29874,.neighbor⟩, ⟨30072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22704,.truncation 4⟩, ⟨27049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33106,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24904,.truncation 3⟩, ⟨24905,.neighbor⟩, ⟨24907,.truncation 3⟩, ⟨24910,.neighbor⟩, ⟨24911,.truncation 3⟩, ⟨25209,.neighbor⟩, ⟨29480,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22694,.truncation 4⟩, ⟨27049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24880,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨24883,.truncation 3⟩, ⟨25209,.neighbor⟩, ⟨29480,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage832

private def plans : List Plan := [⟨Stage831.overrides,Stage831.pieces⟩, ⟨Stage832.overrides,Stage832.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 832 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2431 (ordinaryHeadBands% 2431,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 830 Rebate800OrdinaryScanReads828To830.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 830<headSlot k) (high : headSlot k≤832) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 831 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 832 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 831=2431 by decide +kernel] at lower
  rw [show firstHeadScore 832=2432 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2431≤k := lower.trans starts
  have beforeEnd : k<2440 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 830 832
    Rebate800OrdinaryScanReads828To830.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads830To832

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads832To834

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage833

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22723,.truncation 4⟩, ⟨27639,.truncation 2⟩, ⟨31505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25206,.truncation 3⟩, ⟨29872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22713,.truncation 4⟩, ⟨27046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24904,.truncation 3⟩, ⟨24905,.neighbor⟩, ⟨24907,.truncation 3⟩, ⟨25206,.neighbor⟩, ⟨29478,.truncation 1⟩, ⟨29872,.neighbor⟩, ⟨30071,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22703,.truncation 4⟩, ⟨27046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24903,.truncation 3⟩, ⟨24906,.neighbor⟩, ⟨24907,.truncation 3⟩, ⟨25206,.neighbor⟩, ⟨29478,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22693,.truncation 4⟩, ⟨27046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24880,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨24883,.truncation 3⟩, ⟨25206,.neighbor⟩, ⟨29478,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage833

namespace Stage834

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22707,.truncation 4⟩, ⟨27636,.truncation 2⟩, ⟨31504,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25203,.truncation 3⟩, ⟨29870,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22695,.truncation 4⟩, ⟨27043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32304,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24896,.truncation 3⟩, ⟨24897,.neighbor⟩, ⟨24903,.truncation 3⟩, ⟨25202,.neighbor⟩, ⟨29476,.truncation 1⟩, ⟨29870,.neighbor⟩, ⟨30070,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22682,.truncation 4⟩, ⟨27043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33104,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24896,.truncation 3⟩, ⟨24897,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨24901,.neighbor⟩, ⟨24903,.truncation 3⟩, ⟨25202,.neighbor⟩, ⟨29476,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22670,.truncation 4⟩, ⟨27043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33904,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24876,.truncation 3⟩, ⟨24877,.neighbor⟩, ⟨24878,.truncation 3⟩, ⟨24879,.neighbor⟩, ⟨24880,.truncation 3⟩, ⟨25202,.neighbor⟩, ⟨29476,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage834

private def plans : List Plan := [⟨Stage833.overrides,Stage833.pieces⟩, ⟨Stage834.overrides,Stage834.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 834 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2433 (ordinaryHeadBands% 2433,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 832 Rebate800OrdinaryScanReads830To832.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 832<headSlot k) (high : headSlot k≤834) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 833 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 834 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 833=2433 by decide +kernel] at lower
  rw [show firstHeadScore 834=2434 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2433≤k := lower.trans starts
  have beforeEnd : k<2442 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 832 834
    Rebate800OrdinaryScanReads830To832.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads832To834

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads834To836

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage835

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22711,.truncation 4⟩, ⟨27634,.truncation 2⟩, ⟨31503,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25199,.truncation 3⟩, ⟨29868,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22700,.truncation 4⟩, ⟨27040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32303,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24896,.truncation 3⟩, ⟨24898,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨24902,.neighbor⟩, ⟨24903,.truncation 3⟩, ⟨25199,.neighbor⟩, ⟨29474,.truncation 1⟩, ⟨29868,.neighbor⟩, ⟨30068,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22689,.truncation 4⟩, ⟨27040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33103,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24896,.truncation 3⟩, ⟨24898,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨25199,.neighbor⟩, ⟨29474,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22678,.truncation 4⟩, ⟨27040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33903,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24871,.truncation 3⟩, ⟨25199,.neighbor⟩, ⟨29474,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage835

namespace Stage836

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22694,.truncation 4⟩, ⟨27632,.truncation 2⟩, ⟨31502,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25196,.truncation 3⟩, ⟨29866,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22681,.truncation 4⟩, ⟨27037,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32302,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24896,.truncation 3⟩, ⟨24898,.neighbor⟩, ⟨24899,.truncation 3⟩, ⟨25196,.neighbor⟩, ⟨29472,.truncation 1⟩, ⟨29866,.neighbor⟩, ⟨30067,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22668,.truncation 4⟩, ⟨27037,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33102,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24895,.truncation 3⟩, ⟨25196,.neighbor⟩, ⟨29472,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22654,.truncation 4⟩, ⟨27037,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24869,.truncation 3⟩, ⟨24870,.neighbor⟩, ⟨24871,.truncation 3⟩, ⟨25196,.neighbor⟩, ⟨29472,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage836

private def plans : List Plan := [⟨Stage835.overrides,Stage835.pieces⟩, ⟨Stage836.overrides,Stage836.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 836 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2435 (ordinaryHeadBands% 2435,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 834 Rebate800OrdinaryScanReads832To834.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 834<headSlot k) (high : headSlot k≤836) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 835 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 836 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 835=2435 by decide +kernel] at lower
  rw [show firstHeadScore 836=2436 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2435≤k := lower.trans starts
  have beforeEnd : k<2444 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 834 836
    Rebate800OrdinaryScanReads832To834.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads834To836

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads836To838

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage837

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22703,.truncation 4⟩, ⟨27629,.truncation 2⟩, ⟨31501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25193,.truncation 3⟩, ⟨29864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22692,.truncation 4⟩, ⟨27034,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24889,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24895,.truncation 3⟩, ⟨25193,.neighbor⟩, ⟨29470,.truncation 1⟩, ⟨29864,.neighbor⟩, ⟨30066,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22681,.truncation 4⟩, ⟨27034,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24889,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24891,.truncation 3⟩, ⟨25193,.neighbor⟩, ⟨29470,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22670,.truncation 4⟩, ⟨27034,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24867,.truncation 3⟩, ⟨25193,.neighbor⟩, ⟨29470,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage837

namespace Stage838

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22692,.truncation 4⟩, ⟨27627,.truncation 2⟩, ⟨31500,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25189,.truncation 3⟩, ⟨29862,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22680,.truncation 4⟩, ⟨27031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32300,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24889,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24891,.truncation 3⟩, ⟨25189,.neighbor⟩, ⟨29468,.truncation 1⟩, ⟨29862,.neighbor⟩, ⟨30064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22668,.truncation 4⟩, ⟨27031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33100,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24888,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24891,.truncation 3⟩, ⟨25189,.neighbor⟩, ⟨29468,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22656,.truncation 4⟩, ⟨27031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33900,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24863,.truncation 3⟩, ⟨24865,.neighbor⟩, ⟨24866,.truncation 3⟩, ⟨25189,.neighbor⟩, ⟨29468,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage838

private def plans : List Plan := [⟨Stage837.overrides,Stage837.pieces⟩, ⟨Stage838.overrides,Stage838.pieces⟩]

def packed := Rebate800OrdinaryBoundary838.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2437 (ordinaryHeadBands% 2437,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 836 Rebate800OrdinaryScanReads834To836.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 836<headSlot k) (high : headSlot k≤838) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 837 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 838 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 837=2437 by decide +kernel] at lower
  rw [show firstHeadScore 838=2438 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2437≤k := lower.trans starts
  have beforeEnd : k<2446 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 836 838
    Rebate800OrdinaryScanReads834To836.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads836To838

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch806To838

theorem certified : Rebate800StageReads.CertifiedBlock 25000 806 838 Rebate800OrdinaryBoundary806.packed Rebate800OrdinaryBoundary838.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads806To808.block).append Rebate800OrdinaryScanReads808To810.block).append Rebate800OrdinaryScanReads810To812.block).append Rebate800OrdinaryScanReads812To814.block).append Rebate800OrdinaryScanReads814To816.block).append Rebate800OrdinaryScanReads816To818.block).append Rebate800OrdinaryScanReads818To820.block).append Rebate800OrdinaryScanReads820To822.block).append Rebate800OrdinaryScanReads822To824.block).append Rebate800OrdinaryScanReads824To826.block).append Rebate800OrdinaryScanReads826To828.block).append Rebate800OrdinaryScanReads828To830.block).append Rebate800OrdinaryScanReads830To832.block).append Rebate800OrdinaryScanReads832To834.block).append Rebate800OrdinaryScanReads834To836.block).append Rebate800OrdinaryScanReads836To838.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch806To838
