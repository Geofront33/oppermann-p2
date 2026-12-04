import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary838
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary870

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads838To840

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage839

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22692,.truncation 4⟩, ⟨27625,.truncation 2⟩, ⟨31499,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25186,.truncation 3⟩, ⟨29860,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22680,.truncation 4⟩, ⟨27028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32299,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24885,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨24888,.truncation 3⟩, ⟨24890,.neighbor⟩, ⟨24891,.truncation 3⟩, ⟨25186,.neighbor⟩, ⟨29466,.truncation 1⟩, ⟨29860,.neighbor⟩, ⟨30063,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22669,.truncation 4⟩, ⟨27028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33099,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24885,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨24887,.truncation 3⟩, ⟨25186,.neighbor⟩, ⟨29466,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22658,.truncation 4⟩, ⟨27028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33899,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24856,.truncation 3⟩, ⟨24857,.neighbor⟩, ⟨24860,.truncation 3⟩, ⟨25186,.neighbor⟩, ⟨29466,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage839

namespace Stage840

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22678,.truncation 4⟩, ⟨27622,.truncation 2⟩, ⟨31498,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25183,.truncation 3⟩, ⟨29858,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22664,.truncation 4⟩, ⟨27026,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32298,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24883,.truncation 3⟩, ⟨24884,.neighbor⟩, ⟨24885,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨24887,.truncation 3⟩, ⟨25183,.neighbor⟩, ⟨29465,.truncation 1⟩, ⟨29858,.neighbor⟩, ⟨30062,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22651,.truncation 4⟩, ⟨27026,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33098,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24880,.truncation 3⟩, ⟨24881,.neighbor⟩, ⟨24883,.truncation 3⟩, ⟨25183,.neighbor⟩, ⟨29465,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22638,.truncation 4⟩, ⟨27026,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24853,.truncation 3⟩, ⟨24854,.neighbor⟩, ⟨24856,.truncation 3⟩, ⟨24857,.neighbor⟩, ⟨24860,.truncation 3⟩, ⟨25183,.neighbor⟩, ⟨29465,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage840

private def plans : List Plan := [⟨Stage839.overrides,Stage839.pieces⟩, ⟨Stage840.overrides,Stage840.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 840 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2439 (ordinaryHeadBands% 2439,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 838 Rebate800OrdinaryBoundary838.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 838<headSlot k) (high : headSlot k≤840) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 839 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 840 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 839=2439 by decide +kernel] at lower
  rw [show firstHeadScore 840=2440 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2439≤k := lower.trans starts
  have beforeEnd : k<2448 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 838 840
    Rebate800OrdinaryBoundary838.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads838To840

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads840To842

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage841

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22686,.truncation 4⟩, ⟨27620,.truncation 2⟩, ⟨31497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25179,.truncation 3⟩, ⟨29856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22675,.truncation 4⟩, ⟨27023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24880,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨24883,.truncation 3⟩, ⟨25179,.neighbor⟩, ⟨29463,.truncation 1⟩, ⟨29856,.neighbor⟩, ⟨30060,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22664,.truncation 4⟩, ⟨27023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24880,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨24883,.truncation 3⟩, ⟨25179,.neighbor⟩, ⟨29463,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22653,.truncation 4⟩, ⟨27023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24847,.truncation 3⟩, ⟨24848,.neighbor⟩, ⟨24851,.truncation 3⟩, ⟨24855,.neighbor⟩, ⟨24856,.truncation 3⟩, ⟨25179,.neighbor⟩, ⟨29463,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage841

namespace Stage842

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22676,.truncation 4⟩, ⟨27618,.truncation 2⟩, ⟨31496,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25176,.truncation 3⟩, ⟨29854,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22664,.truncation 4⟩, ⟨27020,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32296,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24880,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨29461,.truncation 1⟩, ⟨29854,.neighbor⟩, ⟨30059,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22653,.truncation 4⟩, ⟨27020,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33096,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24880,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨29461,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22641,.truncation 4⟩, ⟨27020,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33896,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24846,.truncation 3⟩, ⟨24848,.neighbor⟩, ⟨24849,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨29461,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage842

private def plans : List Plan := [⟨Stage841.overrides,Stage841.pieces⟩, ⟨Stage842.overrides,Stage842.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 842 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2441 (ordinaryHeadBands% 2441,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 840 Rebate800OrdinaryScanReads838To840.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 840<headSlot k) (high : headSlot k≤842) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 841 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 842 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 841=2441 by decide +kernel] at lower
  rw [show firstHeadScore 842=2442 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2441≤k := lower.trans starts
  have beforeEnd : k<2450 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 840 842
    Rebate800OrdinaryScanReads838To840.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads840To842

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads842To844

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage843

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22667,.truncation 4⟩, ⟨27616,.truncation 2⟩, ⟨31495,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25173,.truncation 3⟩, ⟨29852,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22654,.truncation 4⟩, ⟨27017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32295,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24876,.truncation 3⟩, ⟨24877,.neighbor⟩, ⟨24878,.truncation 3⟩, ⟨24879,.neighbor⟩, ⟨24880,.truncation 3⟩, ⟨25173,.neighbor⟩, ⟨29459,.truncation 1⟩, ⟨29852,.neighbor⟩, ⟨30058,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22641,.truncation 4⟩, ⟨27017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33095,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24872,.truncation 3⟩, ⟨24877,.neighbor⟩, ⟨24878,.truncation 3⟩, ⟨25173,.neighbor⟩, ⟨29459,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22629,.truncation 4⟩, ⟨27017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33895,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24842,.truncation 3⟩, ⟨24843,.neighbor⟩, ⟨24844,.truncation 3⟩, ⟨25173,.neighbor⟩, ⟨29459,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage843

namespace Stage844

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22669,.truncation 4⟩, ⟨27613,.truncation 2⟩, ⟨31494,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25170,.truncation 3⟩, ⟨29850,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22657,.truncation 4⟩, ⟨27014,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32294,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24871,.truncation 3⟩, ⟨25170,.neighbor⟩, ⟨29457,.truncation 1⟩, ⟨29850,.neighbor⟩, ⟨30057,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22646,.truncation 4⟩, ⟨27014,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33094,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24871,.truncation 3⟩, ⟨25170,.neighbor⟩, ⟨29457,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22634,.truncation 4⟩, ⟨27014,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24841,.truncation 3⟩, ⟨25170,.neighbor⟩, ⟨29457,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage844

private def plans : List Plan := [⟨Stage843.overrides,Stage843.pieces⟩, ⟨Stage844.overrides,Stage844.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 844 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2443 (ordinaryHeadBands% 2443,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 842 Rebate800OrdinaryScanReads840To842.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 842<headSlot k) (high : headSlot k≤844) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 843 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 844 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 843=2443 by decide +kernel] at lower
  rw [show firstHeadScore 844=2444 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2443≤k := lower.trans starts
  have beforeEnd : k<2452 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 842 844
    Rebate800OrdinaryScanReads840To842.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads842To844

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads844To846

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage845

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22666,.truncation 4⟩, ⟨27611,.truncation 2⟩, ⟨31493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25166,.truncation 3⟩, ⟨29848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22655,.truncation 4⟩, ⟨27011,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24869,.truncation 3⟩, ⟨24870,.neighbor⟩, ⟨24871,.truncation 3⟩, ⟨25166,.neighbor⟩, ⟨29455,.truncation 1⟩, ⟨29848,.neighbor⟩, ⟨30055,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22644,.truncation 4⟩, ⟨27011,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24867,.truncation 3⟩, ⟨25166,.neighbor⟩, ⟨29455,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22633,.truncation 4⟩, ⟨27011,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24841,.truncation 3⟩, ⟨25166,.neighbor⟩, ⟨29455,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage845

namespace Stage846

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22664,.truncation 4⟩, ⟨27609,.truncation 2⟩, ⟨31492,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25163,.truncation 3⟩, ⟨29846,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22654,.truncation 4⟩, ⟨27008,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32292,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24864,.truncation 3⟩, ⟨24865,.neighbor⟩, ⟨24867,.truncation 3⟩, ⟨25163,.neighbor⟩, ⟨29453,.truncation 1⟩, ⟨29846,.neighbor⟩, ⟨30054,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22643,.truncation 4⟩, ⟨27008,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33092,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24864,.truncation 3⟩, ⟨24865,.neighbor⟩, ⟨24866,.truncation 3⟩, ⟨25163,.neighbor⟩, ⟨29453,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22633,.truncation 4⟩, ⟨27008,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33892,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24832,.truncation 3⟩, ⟨24833,.neighbor⟩, ⟨24834,.truncation 3⟩, ⟨24836,.neighbor⟩, ⟨24837,.truncation 3⟩, ⟨25163,.neighbor⟩, ⟨29453,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage846

private def plans : List Plan := [⟨Stage845.overrides,Stage845.pieces⟩, ⟨Stage846.overrides,Stage846.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 846 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2445 (ordinaryHeadBands% 2445,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 844 Rebate800OrdinaryScanReads842To844.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 844<headSlot k) (high : headSlot k≤846) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 845 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 846 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 845=2445 by decide +kernel] at lower
  rw [show firstHeadScore 846=2446 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2445≤k := lower.trans starts
  have beforeEnd : k<2454 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 844 846
    Rebate800OrdinaryScanReads842To844.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads844To846

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads846To848

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage847

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22645,.truncation 4⟩, ⟨27606,.truncation 2⟩, ⟨31491,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25160,.truncation 3⟩, ⟨29844,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22631,.truncation 4⟩, ⟨27005,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32291,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24863,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨29451,.truncation 1⟩, ⟨29844,.neighbor⟩, ⟨30053,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22617,.truncation 4⟩, ⟨27005,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33091,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24863,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨29451,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22604,.truncation 4⟩, ⟨27005,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33891,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24828,.truncation 3⟩, ⟨24830,.neighbor⟩, ⟨24832,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨29451,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage847

namespace Stage848

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22656,.truncation 4⟩, ⟨27604,.truncation 2⟩, ⟨31490,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25156,.truncation 3⟩, ⟨29842,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22646,.truncation 4⟩, ⟨27002,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32290,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24856,.truncation 3⟩, ⟨24857,.neighbor⟩, ⟨24860,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨29449,.truncation 1⟩, ⟨29842,.neighbor⟩, ⟨30051,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22635,.truncation 4⟩, ⟨27002,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33090,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24853,.truncation 3⟩, ⟨24854,.neighbor⟩, ⟨24856,.truncation 3⟩, ⟨24857,.neighbor⟩, ⟨24860,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨29449,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22625,.truncation 4⟩, ⟨27002,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24828,.truncation 3⟩, ⟨24831,.neighbor⟩, ⟨24832,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨29449,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage848

private def plans : List Plan := [⟨Stage847.overrides,Stage847.pieces⟩, ⟨Stage848.overrides,Stage848.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 848 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2447 (ordinaryHeadBands% 2447,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 846 Rebate800OrdinaryScanReads844To846.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 846<headSlot k) (high : headSlot k≤848) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 847 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 848 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 847=2447 by decide +kernel] at lower
  rw [show firstHeadScore 848=2448 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2447≤k := lower.trans starts
  have beforeEnd : k<2456 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 846 848
    Rebate800OrdinaryScanReads844To846.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads846To848

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads848To850

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage849

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22651,.truncation 4⟩, ⟨27602,.truncation 2⟩, ⟨31489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25153,.truncation 3⟩, ⟨29840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22641,.truncation 4⟩, ⟨26999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24853,.truncation 3⟩, ⟨24854,.neighbor⟩, ⟨24856,.truncation 3⟩, ⟨24857,.neighbor⟩, ⟨24859,.truncation 3⟩, ⟨25153,.neighbor⟩, ⟨29447,.truncation 1⟩, ⟨29840,.neighbor⟩, ⟨30050,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22630,.truncation 4⟩, ⟨26999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24852,.truncation 3⟩, ⟨24855,.neighbor⟩, ⟨24856,.truncation 3⟩, ⟨24858,.neighbor⟩, ⟨24859,.truncation 3⟩, ⟨25153,.neighbor⟩, ⟨29447,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22619,.truncation 4⟩, ⟨26999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24824,.truncation 3⟩, ⟨25153,.neighbor⟩, ⟨29447,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage849

namespace Stage850

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22646,.truncation 4⟩, ⟨27599,.truncation 2⟩, ⟨31488,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25149,.truncation 3⟩, ⟨29838,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22634,.truncation 4⟩, ⟨26996,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32288,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24847,.truncation 3⟩, ⟨24848,.neighbor⟩, ⟨24851,.truncation 3⟩, ⟨25149,.neighbor⟩, ⟨29445,.truncation 1⟩, ⟨29838,.neighbor⟩, ⟨30049,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22624,.truncation 4⟩, ⟨26996,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33088,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24847,.truncation 3⟩, ⟨24848,.neighbor⟩, ⟨24849,.truncation 3⟩, ⟨24850,.neighbor⟩, ⟨24851,.truncation 3⟩, ⟨25149,.neighbor⟩, ⟨29445,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22613,.truncation 4⟩, ⟨26996,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33888,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24824,.truncation 3⟩, ⟨25149,.neighbor⟩, ⟨29445,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage850

private def plans : List Plan := [⟨Stage849.overrides,Stage849.pieces⟩, ⟨Stage850.overrides,Stage850.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 850 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2449 (ordinaryHeadBands% 2449,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 848 Rebate800OrdinaryScanReads846To848.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 848<headSlot k) (high : headSlot k≤850) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 849 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 850 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 849=2449 by decide +kernel] at lower
  rw [show firstHeadScore 850=2450 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2449≤k := lower.trans starts
  have beforeEnd : k<2458 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 848 850
    Rebate800OrdinaryScanReads846To848.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads848To850

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads850To852

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage851

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22638,.truncation 4⟩, ⟨27597,.truncation 2⟩, ⟨31487,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25146,.truncation 3⟩, ⟨29836,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22626,.truncation 4⟩, ⟨26993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32287,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24846,.truncation 3⟩, ⟨24848,.neighbor⟩, ⟨24849,.truncation 3⟩, ⟨25146,.neighbor⟩, ⟨29443,.truncation 1⟩, ⟨29836,.neighbor⟩, ⟨30047,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22615,.truncation 4⟩, ⟨26993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33087,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24842,.truncation 3⟩, ⟨24843,.neighbor⟩, ⟨24844,.truncation 3⟩, ⟨25146,.neighbor⟩, ⟨29443,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22603,.truncation 4⟩, ⟨26993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33887,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24817,.truncation 3⟩, ⟨24819,.neighbor⟩, ⟨24820,.truncation 3⟩, ⟨25146,.neighbor⟩, ⟨29443,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage851

namespace Stage852

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22633,.truncation 4⟩, ⟨27594,.truncation 2⟩, ⟨31486,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25143,.truncation 3⟩, ⟨29834,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22621,.truncation 4⟩, ⟨26990,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32286,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24842,.truncation 3⟩, ⟨24843,.neighbor⟩, ⟨24844,.truncation 3⟩, ⟨25143,.neighbor⟩, ⟨29441,.truncation 1⟩, ⟨29834,.neighbor⟩, ⟨30046,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22609,.truncation 4⟩, ⟨26990,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33086,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24841,.truncation 3⟩, ⟨25143,.neighbor⟩, ⟨29441,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22598,.truncation 4⟩, ⟨26990,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24815,.truncation 3⟩, ⟨25143,.neighbor⟩, ⟨29441,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage852

private def plans : List Plan := [⟨Stage851.overrides,Stage851.pieces⟩, ⟨Stage852.overrides,Stage852.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 852 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2451 (ordinaryHeadBands% 2451,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 850 Rebate800OrdinaryScanReads848To850.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 850<headSlot k) (high : headSlot k≤852) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 851 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 852 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 851=2451 by decide +kernel] at lower
  rw [show firstHeadScore 852=2452 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2451≤k := lower.trans starts
  have beforeEnd : k<2460 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 850 852
    Rebate800OrdinaryScanReads848To850.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads850To852

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads852To854

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage853

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22639,.truncation 4⟩, ⟨27592,.truncation 2⟩, ⟨31485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25139,.truncation 3⟩, ⟨29832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22629,.truncation 4⟩, ⟨26987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24841,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨29439,.truncation 1⟩, ⟨29832,.neighbor⟩, ⟨30044,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22619,.truncation 4⟩, ⟨26987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24841,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨29439,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22609,.truncation 4⟩, ⟨26987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24812,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨29439,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage853

namespace Stage854

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22623,.truncation 4⟩, ⟨27590,.truncation 2⟩, ⟨31484,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25136,.truncation 3⟩, ⟨29830,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22611,.truncation 4⟩, ⟨26984,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32284,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24840,.truncation 3⟩, ⟨25136,.neighbor⟩, ⟨29437,.truncation 1⟩, ⟨29830,.neighbor⟩, ⟨30043,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22599,.truncation 4⟩, ⟨26984,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33084,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24834,.truncation 3⟩, ⟨24836,.neighbor⟩, ⟨24838,.truncation 3⟩, ⟨25136,.neighbor⟩, ⟨29437,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22587,.truncation 4⟩, ⟨26984,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33884,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24805,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨24807,.truncation 3⟩, ⟨25136,.neighbor⟩, ⟨29437,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage854

private def plans : List Plan := [⟨Stage853.overrides,Stage853.pieces⟩, ⟨Stage854.overrides,Stage854.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 854 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2453 (ordinaryHeadBands% 2453,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 852 Rebate800OrdinaryScanReads850To852.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 852<headSlot k) (high : headSlot k≤854) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 853 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 854 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 853=2453 by decide +kernel] at lower
  rw [show firstHeadScore 854=2454 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2453≤k := lower.trans starts
  have beforeEnd : k<2462 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 852 854
    Rebate800OrdinaryScanReads850To852.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads852To854

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads854To856

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage855

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22619,.truncation 4⟩, ⟨27587,.truncation 2⟩, ⟨31483,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25133,.truncation 3⟩, ⟨29828,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22607,.truncation 4⟩, ⟨26981,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32283,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24832,.truncation 3⟩, ⟨24833,.neighbor⟩, ⟨24834,.truncation 3⟩, ⟨24836,.neighbor⟩, ⟨24837,.truncation 3⟩, ⟨25133,.neighbor⟩, ⟨29435,.truncation 1⟩, ⟨29828,.neighbor⟩, ⟨30042,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22595,.truncation 4⟩, ⟨26981,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33083,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24829,.truncation 3⟩, ⟨24830,.neighbor⟩, ⟨24832,.truncation 3⟩, ⟨25133,.neighbor⟩, ⟨29435,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22584,.truncation 4⟩, ⟨26981,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33883,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24800,.truncation 3⟩, ⟨24801,.neighbor⟩, ⟨24802,.truncation 3⟩, ⟨24804,.neighbor⟩, ⟨24805,.truncation 3⟩, ⟨25132,.neighbor⟩, ⟨29435,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage855

namespace Stage856

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22620,.truncation 4⟩, ⟨27585,.truncation 2⟩, ⟨31482,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25129,.truncation 3⟩, ⟨29826,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22610,.truncation 4⟩, ⟨26978,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32282,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24828,.truncation 3⟩, ⟨24831,.neighbor⟩, ⟨24832,.truncation 3⟩, ⟨25129,.neighbor⟩, ⟨29433,.truncation 1⟩, ⟨29826,.neighbor⟩, ⟨30040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22599,.truncation 4⟩, ⟨26978,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33082,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24828,.truncation 3⟩, ⟨24831,.neighbor⟩, ⟨24832,.truncation 3⟩, ⟨25129,.neighbor⟩, ⟨29433,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22588,.truncation 4⟩, ⟨26978,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24799,.truncation 3⟩, ⟨25129,.neighbor⟩, ⟨29433,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage856

private def plans : List Plan := [⟨Stage855.overrides,Stage855.pieces⟩, ⟨Stage856.overrides,Stage856.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 856 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2455 (ordinaryHeadBands% 2455,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 854 Rebate800OrdinaryScanReads852To854.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 854<headSlot k) (high : headSlot k≤856) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 855 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 856 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 855=2455 by decide +kernel] at lower
  rw [show firstHeadScore 856=2456 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2455≤k := lower.trans starts
  have beforeEnd : k<2464 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 854 856
    Rebate800OrdinaryScanReads852To854.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads854To856

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads856To858

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage857

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22606,.truncation 4⟩, ⟨27583,.truncation 2⟩, ⟨31481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25126,.truncation 3⟩, ⟨29824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22593,.truncation 4⟩, ⟨26975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24826,.truncation 3⟩, ⟨24827,.neighbor⟩, ⟨24828,.truncation 3⟩, ⟨25126,.neighbor⟩, ⟨29431,.truncation 1⟩, ⟨29824,.neighbor⟩, ⟨30039,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22580,.truncation 4⟩, ⟨26975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24825,.truncation 3⟩, ⟨24827,.neighbor⟩, ⟨24828,.truncation 3⟩, ⟨25126,.neighbor⟩, ⟨29431,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22568,.truncation 4⟩, ⟨26975,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24796,.truncation 3⟩, ⟨24797,.neighbor⟩, ⟨24798,.truncation 3⟩, ⟨25126,.neighbor⟩, ⟨29431,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage857

namespace Stage858

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22609,.truncation 4⟩, ⟨27580,.truncation 2⟩, ⟨31480,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25122,.truncation 3⟩, ⟨29822,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22598,.truncation 4⟩, ⟨26972,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32280,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24824,.truncation 3⟩, ⟨25122,.neighbor⟩, ⟨29429,.truncation 1⟩, ⟨29822,.neighbor⟩, ⟨30038,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22586,.truncation 4⟩, ⟨26972,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33080,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24824,.truncation 3⟩, ⟨25122,.neighbor⟩, ⟨29429,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22575,.truncation 4⟩, ⟨26972,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33880,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24791,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨24794,.neighbor⟩, ⟨24796,.truncation 3⟩, ⟨25122,.neighbor⟩, ⟨29429,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage858

private def plans : List Plan := [⟨Stage857.overrides,Stage857.pieces⟩, ⟨Stage858.overrides,Stage858.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 858 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2457 (ordinaryHeadBands% 2457,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 856 Rebate800OrdinaryScanReads854To856.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 856<headSlot k) (high : headSlot k≤858) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 857 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 858 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 857=2457 by decide +kernel] at lower
  rw [show firstHeadScore 858=2458 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2457≤k := lower.trans starts
  have beforeEnd : k<2466 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 856 858
    Rebate800OrdinaryScanReads854To856.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads856To858

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads858To860

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage859

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22602,.truncation 4⟩, ⟨27578,.truncation 2⟩, ⟨31479,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25119,.truncation 3⟩, ⟨29820,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22591,.truncation 4⟩, ⟨26969,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32279,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24824,.truncation 3⟩, ⟨25119,.neighbor⟩, ⟨29427,.truncation 1⟩, ⟨29820,.neighbor⟩, ⟨30036,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22579,.truncation 4⟩, ⟨26969,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33079,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24821,.truncation 3⟩, ⟨24822,.neighbor⟩, ⟨24823,.truncation 3⟩, ⟨25119,.neighbor⟩, ⟨29427,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22567,.truncation 4⟩, ⟨26969,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33879,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24790,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨25119,.neighbor⟩, ⟨29427,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage859

namespace Stage860

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22603,.truncation 4⟩, ⟨27576,.truncation 2⟩, ⟨31478,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25116,.truncation 3⟩, ⟨29818,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22592,.truncation 4⟩, ⟨26966,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32278,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24817,.truncation 3⟩, ⟨24819,.neighbor⟩, ⟨24820,.truncation 3⟩, ⟨25116,.neighbor⟩, ⟨29425,.truncation 1⟩, ⟨29818,.neighbor⟩, ⟨30035,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22581,.truncation 4⟩, ⟨26966,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33078,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24817,.truncation 3⟩, ⟨25116,.neighbor⟩, ⟨29425,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22571,.truncation 4⟩, ⟨26966,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24785,.truncation 3⟩, ⟨25116,.neighbor⟩, ⟨29425,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage860

private def plans : List Plan := [⟨Stage859.overrides,Stage859.pieces⟩, ⟨Stage860.overrides,Stage860.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 860 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2459 (ordinaryHeadBands% 2459,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 858 Rebate800OrdinaryScanReads856To858.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 858<headSlot k) (high : headSlot k≤860) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 859 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 860 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 859=2459 by decide +kernel] at lower
  rw [show firstHeadScore 860=2460 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2459≤k := lower.trans starts
  have beforeEnd : k<2468 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 858 860
    Rebate800OrdinaryScanReads856To858.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads858To860

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads860To862

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage861

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22595,.truncation 4⟩, ⟨27573,.truncation 2⟩, ⟨31477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25112,.truncation 3⟩, ⟨29816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22583,.truncation 4⟩, ⟨26963,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24815,.truncation 3⟩, ⟨25112,.neighbor⟩, ⟨29423,.truncation 1⟩, ⟨29816,.neighbor⟩, ⟨30034,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22572,.truncation 4⟩, ⟨26963,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24813,.truncation 3⟩, ⟨25112,.neighbor⟩, ⟨29423,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22560,.truncation 4⟩, ⟨26963,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24785,.truncation 3⟩, ⟨25112,.neighbor⟩, ⟨29423,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage861

namespace Stage862

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22594,.truncation 4⟩, ⟨27571,.truncation 2⟩, ⟨31476,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25109,.truncation 3⟩, ⟨29814,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22583,.truncation 4⟩, ⟨26960,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32276,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24812,.truncation 3⟩, ⟨25109,.neighbor⟩, ⟨29421,.truncation 1⟩, ⟨29814,.neighbor⟩, ⟨30032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22572,.truncation 4⟩, ⟨26960,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33076,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24805,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨24808,.truncation 3⟩, ⟨24809,.neighbor⟩, ⟨24810,.truncation 3⟩, ⟨25109,.neighbor⟩, ⟨29421,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22561,.truncation 4⟩, ⟨26960,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33876,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24781,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨24785,.truncation 3⟩, ⟨25109,.neighbor⟩, ⟨29421,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage862

private def plans : List Plan := [⟨Stage861.overrides,Stage861.pieces⟩, ⟨Stage862.overrides,Stage862.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 862 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2461 (ordinaryHeadBands% 2461,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 860 Rebate800OrdinaryScanReads858To860.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 860<headSlot k) (high : headSlot k≤862) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 861 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 862 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 861=2461 by decide +kernel] at lower
  rw [show firstHeadScore 862=2462 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2461≤k := lower.trans starts
  have beforeEnd : k<2470 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 860 862
    Rebate800OrdinaryScanReads858To860.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads860To862

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads862To864

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage863

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22583,.truncation 4⟩, ⟨27569,.truncation 2⟩, ⟨31475,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25106,.truncation 3⟩, ⟨29812,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22571,.truncation 4⟩, ⟨26957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32275,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24805,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨24807,.truncation 3⟩, ⟨25106,.neighbor⟩, ⟨29419,.truncation 1⟩, ⟨29812,.neighbor⟩, ⟨30031,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22559,.truncation 4⟩, ⟨26957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33075,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24803,.truncation 3⟩, ⟨24804,.neighbor⟩, ⟨24805,.truncation 3⟩, ⟨24806,.neighbor⟩, ⟨24807,.truncation 3⟩, ⟨25106,.neighbor⟩, ⟨29419,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22547,.truncation 4⟩, ⟨26957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33875,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24777,.truncation 3⟩, ⟨24780,.neighbor⟩, ⟨24781,.truncation 3⟩, ⟨24783,.neighbor⟩, ⟨24784,.truncation 3⟩, ⟨25106,.neighbor⟩, ⟨29419,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage863

namespace Stage864

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22577,.truncation 4⟩, ⟨27566,.truncation 2⟩, ⟨31474,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25102,.truncation 3⟩, ⟨29810,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22565,.truncation 4⟩, ⟨26954,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32274,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24800,.truncation 3⟩, ⟨24801,.neighbor⟩, ⟨24802,.truncation 3⟩, ⟨24804,.neighbor⟩, ⟨24805,.truncation 3⟩, ⟨25102,.neighbor⟩, ⟨29417,.truncation 1⟩, ⟨29810,.neighbor⟩, ⟨30030,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22552,.truncation 4⟩, ⟨26954,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33074,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24800,.truncation 3⟩, ⟨24801,.neighbor⟩, ⟨24802,.truncation 3⟩, ⟨25102,.neighbor⟩, ⟨29417,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22540,.truncation 4⟩, ⟨26954,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24771,.truncation 3⟩, ⟨24772,.neighbor⟩, ⟨24774,.truncation 3⟩, ⟨24775,.neighbor⟩, ⟨24777,.truncation 3⟩, ⟨24780,.neighbor⟩, ⟨24781,.truncation 3⟩, ⟨25102,.neighbor⟩, ⟨29417,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage864

private def plans : List Plan := [⟨Stage863.overrides,Stage863.pieces⟩, ⟨Stage864.overrides,Stage864.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 864 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2463 (ordinaryHeadBands% 2463,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 862 Rebate800OrdinaryScanReads860To862.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 862<headSlot k) (high : headSlot k≤864) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 863 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 864 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 863=2463 by decide +kernel] at lower
  rw [show firstHeadScore 864=2464 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2463≤k := lower.trans starts
  have beforeEnd : k<2472 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 862 864
    Rebate800OrdinaryScanReads860To862.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads862To864

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads864To866

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage865

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22573,.truncation 4⟩, ⟨27564,.truncation 2⟩, ⟨31473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25099,.truncation 3⟩, ⟨29808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22561,.truncation 4⟩, ⟨26951,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24800,.truncation 3⟩, ⟨25099,.neighbor⟩, ⟨29415,.truncation 1⟩, ⟨29808,.neighbor⟩, ⟨30028,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22548,.truncation 4⟩, ⟨26951,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24799,.truncation 3⟩, ⟨25099,.neighbor⟩, ⟨29415,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22536,.truncation 4⟩, ⟨26951,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24771,.truncation 3⟩, ⟨24773,.neighbor⟩, ⟨24774,.truncation 3⟩, ⟨25099,.neighbor⟩, ⟨29415,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage865

namespace Stage866

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22563,.truncation 4⟩, ⟨27562,.truncation 2⟩, ⟨31472,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25096,.truncation 3⟩, ⟨29806,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22549,.truncation 4⟩, ⟨26948,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32272,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24798,.truncation 3⟩, ⟨25096,.neighbor⟩, ⟨29413,.truncation 1⟩, ⟨29806,.neighbor⟩, ⟨30027,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22536,.truncation 4⟩, ⟨26948,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33072,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24796,.truncation 3⟩, ⟨24797,.neighbor⟩, ⟨24798,.truncation 3⟩, ⟨25096,.neighbor⟩, ⟨29413,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22522,.truncation 4⟩, ⟨26948,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33872,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24768,.truncation 3⟩, ⟨25096,.neighbor⟩, ⟨29413,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage866

private def plans : List Plan := [⟨Stage865.overrides,Stage865.pieces⟩, ⟨Stage866.overrides,Stage866.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 866 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2465 (ordinaryHeadBands% 2465,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 864 Rebate800OrdinaryScanReads862To864.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 864<headSlot k) (high : headSlot k≤866) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 865 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 866 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 865=2465 by decide +kernel] at lower
  rw [show firstHeadScore 866=2466 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2465≤k := lower.trans starts
  have beforeEnd : k<2474 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 864 866
    Rebate800OrdinaryScanReads862To864.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads864To866

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads866To868

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage867

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22567,.truncation 4⟩, ⟨27559,.truncation 2⟩, ⟨31471,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25092,.truncation 3⟩, ⟨29804,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22555,.truncation 4⟩, ⟨26945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32271,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24791,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨24794,.neighbor⟩, ⟨24796,.truncation 3⟩, ⟨25092,.neighbor⟩, ⟨29411,.truncation 1⟩, ⟨29804,.neighbor⟩, ⟨30026,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22543,.truncation 4⟩, ⟨26945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33071,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24791,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨24794,.neighbor⟩, ⟨24796,.truncation 3⟩, ⟨25092,.neighbor⟩, ⟨29411,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22531,.truncation 4⟩, ⟨26945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33871,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24766,.truncation 3⟩, ⟨25092,.neighbor⟩, ⟨29411,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage867

namespace Stage868

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22567,.truncation 4⟩, ⟨27557,.truncation 2⟩, ⟨31470,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25089,.truncation 3⟩, ⟨29802,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22556,.truncation 4⟩, ⟨26942,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32270,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24791,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨24795,.neighbor⟩, ⟨24796,.truncation 3⟩, ⟨25089,.neighbor⟩, ⟨29409,.truncation 1⟩, ⟨29802,.neighbor⟩, ⟨30024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22544,.truncation 4⟩, ⟨26942,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33070,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24789,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨25089,.neighbor⟩, ⟨29409,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22534,.truncation 4⟩, ⟨26942,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24761,.truncation 3⟩, ⟨24763,.neighbor⟩, ⟨24764,.truncation 3⟩, ⟨24765,.neighbor⟩, ⟨24766,.truncation 3⟩, ⟨25089,.neighbor⟩, ⟨29409,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage868

private def plans : List Plan := [⟨Stage867.overrides,Stage867.pieces⟩, ⟨Stage868.overrides,Stage868.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 868 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2467 (ordinaryHeadBands% 2467,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 866 Rebate800OrdinaryScanReads864To866.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 866<headSlot k) (high : headSlot k≤868) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 867 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 868 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 867=2467 by decide +kernel] at lower
  rw [show firstHeadScore 868=2468 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2467≤k := lower.trans starts
  have beforeEnd : k<2476 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 866 868
    Rebate800OrdinaryScanReads864To866.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads866To868

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads868To870

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage869

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22545,.truncation 4⟩, ⟨27555,.truncation 2⟩, ⟨31469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25086,.truncation 3⟩, ⟨29800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22531,.truncation 4⟩, ⟨26939,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24788,.truncation 3⟩, ⟨24792,.neighbor⟩, ⟨24793,.truncation 3⟩, ⟨25086,.neighbor⟩, ⟨29407,.truncation 1⟩, ⟨29800,.neighbor⟩, ⟨30023,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22517,.truncation 4⟩, ⟨26939,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24785,.truncation 3⟩, ⟨24786,.neighbor⟩, ⟨24788,.truncation 3⟩, ⟨25086,.neighbor⟩, ⟨29407,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22503,.truncation 4⟩, ⟨26939,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24758,.truncation 3⟩, ⟨24759,.neighbor⟩, ⟨24761,.truncation 3⟩, ⟨25086,.neighbor⟩, ⟨29407,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage869

namespace Stage870

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22544,.truncation 4⟩, ⟨27553,.truncation 2⟩, ⟨31468,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25083,.truncation 3⟩, ⟨29798,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22531,.truncation 4⟩, ⟨26936,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32268,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24785,.truncation 3⟩, ⟨25083,.neighbor⟩, ⟨29405,.truncation 1⟩, ⟨29798,.neighbor⟩, ⟨30022,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22517,.truncation 4⟩, ⟨26936,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33068,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24785,.truncation 3⟩, ⟨25083,.neighbor⟩, ⟨29405,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22504,.truncation 4⟩, ⟨26936,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33868,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24756,.truncation 3⟩, ⟨24757,.neighbor⟩, ⟨24758,.truncation 3⟩, ⟨25083,.neighbor⟩, ⟨29405,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage870

private def plans : List Plan := [⟨Stage869.overrides,Stage869.pieces⟩, ⟨Stage870.overrides,Stage870.pieces⟩]

def packed := Rebate800OrdinaryBoundary870.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2469 (ordinaryHeadBands% 2469,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 868 Rebate800OrdinaryScanReads866To868.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 868<headSlot k) (high : headSlot k≤870) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 869 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 870 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 869=2469 by decide +kernel] at lower
  rw [show firstHeadScore 870=2470 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2469≤k := lower.trans starts
  have beforeEnd : k<2478 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 868 870
    Rebate800OrdinaryScanReads866To868.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads868To870

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch838To870

theorem certified : Rebate800StageReads.CertifiedBlock 25000 838 870 Rebate800OrdinaryBoundary838.packed Rebate800OrdinaryBoundary870.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads838To840.block).append Rebate800OrdinaryScanReads840To842.block).append Rebate800OrdinaryScanReads842To844.block).append Rebate800OrdinaryScanReads844To846.block).append Rebate800OrdinaryScanReads846To848.block).append Rebate800OrdinaryScanReads848To850.block).append Rebate800OrdinaryScanReads850To852.block).append Rebate800OrdinaryScanReads852To854.block).append Rebate800OrdinaryScanReads854To856.block).append Rebate800OrdinaryScanReads856To858.block).append Rebate800OrdinaryScanReads858To860.block).append Rebate800OrdinaryScanReads860To862.block).append Rebate800OrdinaryScanReads862To864.block).append Rebate800OrdinaryScanReads864To866.block).append Rebate800OrdinaryScanReads866To868.block).append Rebate800OrdinaryScanReads868To870.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch838To870
