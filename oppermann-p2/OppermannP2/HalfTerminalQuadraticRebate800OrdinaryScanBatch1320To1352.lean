import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1320
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1352

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1320To1322

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1321

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19313,.truncation 4⟩, ⟨25787,.truncation 2⟩, ⟨30701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22551,.truncation 3⟩, ⟨28264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19313,.truncation 4⟩, ⟨24644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21537,.truncation 3⟩, ⟨22551,.neighbor⟩, ⟨27877,.truncation 1⟩, ⟨28264,.neighbor⟩, ⟨29021,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19312,.truncation 4⟩, ⟨24644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21537,.truncation 3⟩, ⟨22551,.neighbor⟩, ⟨27877,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19312,.truncation 4⟩, ⟨24644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21492,.truncation 3⟩, ⟨21495,.neighbor⟩, ⟨21496,.truncation 3⟩, ⟨21498,.neighbor⟩, ⟨21500,.truncation 3⟩, ⟨21501,.neighbor⟩, ⟨21503,.truncation 3⟩, ⟨22551,.neighbor⟩, ⟨27877,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1321

namespace Stage1322

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19295,.truncation 4⟩, ⟨25777,.truncation 2⟩, ⟨30697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22536,.truncation 3⟩, ⟨28256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19295,.truncation 4⟩, ⟨24632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21521,.truncation 3⟩, ⟨22536,.neighbor⟩, ⟨27869,.truncation 1⟩, ⟨28256,.neighbor⟩, ⟨29017,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19295,.truncation 4⟩, ⟨24632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21521,.truncation 3⟩, ⟨22536,.neighbor⟩, ⟨27869,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19295,.truncation 4⟩, ⟨24632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21483,.truncation 3⟩, ⟨21485,.neighbor⟩, ⟨21487,.truncation 3⟩, ⟨22536,.neighbor⟩, ⟨27869,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1322

private def plans : List Plan := [⟨Stage1321.overrides,Stage1321.pieces⟩, ⟨Stage1322.overrides,Stage1322.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1322 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3237 (ordinaryHeadBands% 3237,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1320 Rebate800OrdinaryBoundary1320.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1320<headSlot k) (high : headSlot k≤1322) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1321 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1322 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1321=3237 by decide +kernel] at lower
  rw [show firstHeadScore 1322=3241 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3237≤k := lower.trans starts
  have beforeEnd : k<3249 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1320 1322
    Rebate800OrdinaryBoundary1320.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1320To1322

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1322To1324

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1323

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19279,.truncation 4⟩, ⟨25768,.truncation 2⟩, ⟨30693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22524,.truncation 3⟩, ⟨28248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19278,.truncation 4⟩, ⟨24620,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21506,.truncation 3⟩, ⟨22524,.neighbor⟩, ⟨27861,.truncation 1⟩, ⟨28248,.neighbor⟩, ⟨29010,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19277,.truncation 4⟩, ⟨24620,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21505,.truncation 3⟩, ⟨22524,.neighbor⟩, ⟨27861,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19277,.truncation 4⟩, ⟨24620,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21466,.truncation 3⟩, ⟨21467,.neighbor⟩, ⟨21472,.truncation 3⟩, ⟨22524,.neighbor⟩, ⟨27861,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1323

namespace Stage1324

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19262,.truncation 4⟩, ⟨25760,.truncation 2⟩, ⟨30689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22511,.truncation 3⟩, ⟨28240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19262,.truncation 4⟩, ⟨24608,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21489,.truncation 3⟩, ⟨22511,.neighbor⟩, ⟨27853,.truncation 1⟩, ⟨28240,.neighbor⟩, ⟨29006,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19261,.truncation 4⟩, ⟨24608,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21489,.truncation 3⟩, ⟨22511,.neighbor⟩, ⟨27853,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19260,.truncation 4⟩, ⟨24608,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21456,.truncation 3⟩, ⟨22511,.neighbor⟩, ⟨27853,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1324

private def plans : List Plan := [⟨Stage1323.overrides,Stage1323.pieces⟩, ⟨Stage1324.overrides,Stage1324.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1324 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3245 (ordinaryHeadBands% 3245,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1322 Rebate800OrdinaryScanReads1320To1322.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1322<headSlot k) (high : headSlot k≤1324) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1323 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1324 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1323=3245 by decide +kernel] at lower
  rw [show firstHeadScore 1324=3249 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3245≤k := lower.trans starts
  have beforeEnd : k<3257 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1322 1324
    Rebate800OrdinaryScanReads1320To1322.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1322To1324

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1324To1326

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1325

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19244,.truncation 4⟩, ⟨25750,.truncation 2⟩, ⟨30685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22497,.truncation 3⟩, ⟨28232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19243,.truncation 4⟩, ⟨24596,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21474,.truncation 3⟩, ⟨22497,.neighbor⟩, ⟨27845,.truncation 1⟩, ⟨28232,.neighbor⟩, ⟨29001,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19243,.truncation 4⟩, ⟨24596,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21473,.truncation 3⟩, ⟨22497,.neighbor⟩, ⟨27845,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19243,.truncation 4⟩, ⟨24596,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21440,.truncation 3⟩, ⟨22497,.neighbor⟩, ⟨27845,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1325

namespace Stage1326

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19227,.truncation 4⟩, ⟨25741,.truncation 2⟩, ⟨30681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22485,.truncation 3⟩, ⟨28224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19227,.truncation 4⟩, ⟨24584,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21458,.truncation 3⟩, ⟨22485,.neighbor⟩, ⟨27837,.truncation 1⟩, ⟨28224,.neighbor⟩, ⟨28995,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19226,.truncation 4⟩, ⟨24584,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21457,.truncation 3⟩, ⟨22485,.neighbor⟩, ⟨27837,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19226,.truncation 4⟩, ⟨24584,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21425,.truncation 3⟩, ⟨22485,.neighbor⟩, ⟨27837,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1326

private def plans : List Plan := [⟨Stage1325.overrides,Stage1325.pieces⟩, ⟨Stage1326.overrides,Stage1326.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1326 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3253 (ordinaryHeadBands% 3253,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1324 Rebate800OrdinaryScanReads1322To1324.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1324<headSlot k) (high : headSlot k≤1326) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1325 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1326 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1325=3253 by decide +kernel] at lower
  rw [show firstHeadScore 1326=3257 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3253≤k := lower.trans starts
  have beforeEnd : k<3265 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1324 1326
    Rebate800OrdinaryScanReads1322To1324.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1324To1326

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1326To1328

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1327

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19211,.truncation 4⟩, ⟨25733,.truncation 2⟩, ⟨30677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22472,.truncation 3⟩, ⟨28216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19210,.truncation 4⟩, ⟨24572,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21442,.truncation 3⟩, ⟨22472,.neighbor⟩, ⟨27829,.truncation 1⟩, ⟨28216,.neighbor⟩, ⟨28991,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19210,.truncation 4⟩, ⟨24572,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21442,.truncation 3⟩, ⟨22472,.neighbor⟩, ⟨27829,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19209,.truncation 4⟩, ⟨24572,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21409,.truncation 3⟩, ⟨22472,.neighbor⟩, ⟨27829,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1327

namespace Stage1328

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19193,.truncation 4⟩, ⟨25723,.truncation 2⟩, ⟨30673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22458,.truncation 3⟩, ⟨28208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19192,.truncation 4⟩, ⟨24560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21426,.truncation 3⟩, ⟨21431,.neighbor⟩, ⟨21432,.truncation 3⟩, ⟨22458,.neighbor⟩, ⟨27821,.truncation 1⟩, ⟨28208,.neighbor⟩, ⟨28986,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19191,.truncation 4⟩, ⟨24560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21426,.truncation 3⟩, ⟨22458,.neighbor⟩, ⟨27821,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19191,.truncation 4⟩, ⟨24560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21392,.truncation 3⟩, ⟨22458,.neighbor⟩, ⟨27821,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1328

private def plans : List Plan := [⟨Stage1327.overrides,Stage1327.pieces⟩, ⟨Stage1328.overrides,Stage1328.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1328 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3261 (ordinaryHeadBands% 3261,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1326 Rebate800OrdinaryScanReads1324To1326.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1326<headSlot k) (high : headSlot k≤1328) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1327 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1328 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1327=3261 by decide +kernel] at lower
  rw [show firstHeadScore 1328=3265 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3261≤k := lower.trans starts
  have beforeEnd : k<3273 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1326 1328
    Rebate800OrdinaryScanReads1324To1326.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1326To1328

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1328To1330

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1329

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19176,.truncation 4⟩, ⟨25714,.truncation 2⟩, ⟨30669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22445,.truncation 3⟩, ⟨28200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19175,.truncation 4⟩, ⟨24548,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21410,.truncation 3⟩, ⟨22445,.neighbor⟩, ⟨27813,.truncation 1⟩, ⟨28200,.neighbor⟩, ⟨28980,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19175,.truncation 4⟩, ⟨24548,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21410,.truncation 3⟩, ⟨22445,.neighbor⟩, ⟨27813,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19174,.truncation 4⟩, ⟨24548,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21376,.truncation 3⟩, ⟨22445,.neighbor⟩, ⟨27813,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1329

namespace Stage1330

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19159,.truncation 4⟩, ⟨25705,.truncation 2⟩, ⟨30665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22432,.truncation 3⟩, ⟨28192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19159,.truncation 4⟩, ⟨24536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21395,.truncation 3⟩, ⟨21400,.neighbor⟩, ⟨21402,.truncation 3⟩, ⟨21403,.neighbor⟩, ⟨21404,.truncation 3⟩, ⟨21407,.neighbor⟩, ⟨21408,.truncation 3⟩, ⟨22432,.neighbor⟩, ⟨27805,.truncation 1⟩, ⟨28192,.neighbor⟩, ⟨28976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19158,.truncation 4⟩, ⟨24536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21394,.truncation 3⟩, ⟨22432,.neighbor⟩, ⟨27805,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19158,.truncation 4⟩, ⟨24536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21361,.truncation 3⟩, ⟨22432,.neighbor⟩, ⟨27805,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1330

private def plans : List Plan := [⟨Stage1329.overrides,Stage1329.pieces⟩, ⟨Stage1330.overrides,Stage1330.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1330 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3269 (ordinaryHeadBands% 3269,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1328 Rebate800OrdinaryScanReads1326To1328.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1328<headSlot k) (high : headSlot k≤1330) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1329 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1330 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1329=3269 by decide +kernel] at lower
  rw [show firstHeadScore 1330=3273 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3269≤k := lower.trans starts
  have beforeEnd : k<3281 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1328 1330
    Rebate800OrdinaryScanReads1326To1328.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1328To1330

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1330To1332

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1331

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19141,.truncation 4⟩, ⟨25695,.truncation 2⟩, ⟨30661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22419,.truncation 3⟩, ⟨28184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19141,.truncation 4⟩, ⟨24524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21381,.truncation 3⟩, ⟨21382,.neighbor⟩, ⟨21383,.truncation 3⟩, ⟨21384,.neighbor⟩, ⟨21388,.truncation 3⟩, ⟨21389,.neighbor⟩, ⟨21392,.truncation 3⟩, ⟨22419,.neighbor⟩, ⟨27797,.truncation 1⟩, ⟨28184,.neighbor⟩, ⟨28970,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19140,.truncation 4⟩, ⟨24524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21378,.truncation 3⟩, ⟨22419,.neighbor⟩, ⟨27797,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19139,.truncation 4⟩, ⟨24524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21345,.truncation 3⟩, ⟨22419,.neighbor⟩, ⟨27797,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1331

namespace Stage1332

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19125,.truncation 4⟩, ⟨25687,.truncation 2⟩, ⟨30657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22406,.truncation 3⟩, ⟨28176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19124,.truncation 4⟩, ⟨24512,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21376,.truncation 3⟩, ⟨22406,.neighbor⟩, ⟨27788,.truncation 1⟩, ⟨28176,.neighbor⟩, ⟨28965,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19124,.truncation 4⟩, ⟨24512,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21363,.truncation 3⟩, ⟨21365,.neighbor⟩, ⟨21366,.truncation 3⟩, ⟨22406,.neighbor⟩, ⟨27788,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19123,.truncation 4⟩, ⟨24512,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21329,.truncation 3⟩, ⟨22406,.neighbor⟩, ⟨27788,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1332

private def plans : List Plan := [⟨Stage1331.overrides,Stage1331.pieces⟩, ⟨Stage1332.overrides,Stage1332.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1332 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3277 (ordinaryHeadBands% 3277,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1330 Rebate800OrdinaryScanReads1328To1330.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1330<headSlot k) (high : headSlot k≤1332) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1331 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1332 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1331=3277 by decide +kernel] at lower
  rw [show firstHeadScore 1332=3281 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3277≤k := lower.trans starts
  have beforeEnd : k<3289 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1330 1332
    Rebate800OrdinaryScanReads1328To1330.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1330To1332

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1332To1334

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1333

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19107,.truncation 4⟩, ⟨25677,.truncation 2⟩, ⟨30653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22392,.truncation 3⟩, ⟨28168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19107,.truncation 4⟩, ⟨24499,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21360,.truncation 3⟩, ⟨22392,.neighbor⟩, ⟨27780,.truncation 1⟩, ⟨28168,.neighbor⟩, ⟨28960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19107,.truncation 4⟩, ⟨24499,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21346,.truncation 3⟩, ⟨21354,.neighbor⟩, ⟨21355,.truncation 3⟩, ⟨22392,.neighbor⟩, ⟨27780,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19107,.truncation 4⟩, ⟨24499,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21313,.truncation 3⟩, ⟨22392,.neighbor⟩, ⟨27780,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1333

namespace Stage1334

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19090,.truncation 4⟩, ⟨25668,.truncation 2⟩, ⟨30649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22380,.truncation 3⟩, ⟨28160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19090,.truncation 4⟩, ⟨24487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21344,.truncation 3⟩, ⟨22380,.neighbor⟩, ⟨27772,.truncation 1⟩, ⟨28160,.neighbor⟩, ⟨28954,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19089,.truncation 4⟩, ⟨24487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21339,.truncation 3⟩, ⟨21340,.neighbor⟩, ⟨21341,.truncation 3⟩, ⟨22380,.neighbor⟩, ⟨27772,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19088,.truncation 4⟩, ⟨24487,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21297,.truncation 3⟩, ⟨22380,.neighbor⟩, ⟨27772,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1334

private def plans : List Plan := [⟨Stage1333.overrides,Stage1333.pieces⟩, ⟨Stage1334.overrides,Stage1334.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1334 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3285 (ordinaryHeadBands% 3285,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1332 Rebate800OrdinaryScanReads1330To1332.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1332<headSlot k) (high : headSlot k≤1334) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1333 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1334 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1333=3285 by decide +kernel] at lower
  rw [show firstHeadScore 1334=3289 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3285≤k := lower.trans starts
  have beforeEnd : k<3297 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1332 1334
    Rebate800OrdinaryScanReads1330To1332.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1332To1334

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1334To1336

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1335

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19074,.truncation 4⟩, ⟨25659,.truncation 2⟩, ⟨30645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22367,.truncation 3⟩, ⟨28152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19073,.truncation 4⟩, ⟨24475,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21328,.truncation 3⟩, ⟨22367,.neighbor⟩, ⟨27764,.truncation 1⟩, ⟨28152,.neighbor⟩, ⟨28950,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19072,.truncation 4⟩, ⟨24475,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21322,.truncation 3⟩, ⟨21323,.neighbor⟩, ⟨21326,.truncation 3⟩, ⟨21327,.neighbor⟩, ⟨21328,.truncation 3⟩, ⟨22367,.neighbor⟩, ⟨27764,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19072,.truncation 4⟩, ⟨24475,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21281,.truncation 3⟩, ⟨22367,.neighbor⟩, ⟨27764,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1335

namespace Stage1336

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19055,.truncation 4⟩, ⟨25647,.truncation 2⟩, ⟨25648,.quadratic (2816640207713462)⟩, ⟨25649,.quadratic (2816567093220714)⟩, ⟨30641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22353,.truncation 3⟩, ⟨28144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19055,.truncation 4⟩, ⟨24463,.truncation 2⟩, ⟨25647,.neighbor⟩, ⟨25649,.truncation 2⟩, ⟨31441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21313,.truncation 3⟩, ⟨22353,.neighbor⟩, ⟨27756,.truncation 1⟩, ⟨28144,.neighbor⟩, ⟨28944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19055,.truncation 4⟩, ⟨24463,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21312,.truncation 3⟩, ⟨22353,.neighbor⟩, ⟨27756,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19055,.truncation 4⟩, ⟨24463,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21265,.truncation 3⟩, ⟨22353,.neighbor⟩, ⟨27756,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1336

private def plans : List Plan := [⟨Stage1335.overrides,Stage1335.pieces⟩, ⟨Stage1336.overrides,Stage1336.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1336 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3293 (ordinaryHeadBands% 3293,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1334 Rebate800OrdinaryScanReads1332To1334.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1334<headSlot k) (high : headSlot k≤1336) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1335 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1336 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1335=3293 by decide +kernel] at lower
  rw [show firstHeadScore 1336=3297 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3293≤k := lower.trans starts
  have beforeEnd : k<3305 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1334 1336
    Rebate800OrdinaryScanReads1332To1334.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1334To1336

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1336To1338

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1337

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19039,.truncation 4⟩, ⟨25635,.truncation 2⟩, ⟨25636,.quadratic (2817341411659936)⟩, ⟨25637,.quadratic (2817268160693512)⟩, ⟨25638,.quadratic (2817217235886281)⟩, ⟨25639,.quadratic (2817180678122848)⟩, ⟨30637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22340,.truncation 3⟩, ⟨28136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19038,.truncation 4⟩, ⟨24451,.truncation 2⟩, ⟨25635,.neighbor⟩, ⟨25640,.truncation 2⟩, ⟨31437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21297,.truncation 3⟩, ⟨22340,.neighbor⟩, ⟨27748,.truncation 1⟩, ⟨28136,.neighbor⟩, ⟨28936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19038,.truncation 4⟩, ⟨24451,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21297,.truncation 3⟩, ⟨22340,.neighbor⟩, ⟨27748,.truncation 1⟩, ⟨28936,.neighbor⟩, ⟨28938,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19037,.truncation 4⟩, ⟨24451,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21249,.truncation 3⟩, ⟨22340,.neighbor⟩, ⟨27748,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1337

namespace Stage1338

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19021,.truncation 4⟩, ⟨25623,.truncation 2⟩, ⟨25624,.quadratic (2818041725183775)⟩, ⟨25625,.quadratic (2817968337927358)⟩, ⟨25626,.quadratic (2817917183373447)⟩, ⟨25627,.quadratic (2817880332482163)⟩, ⟨25628,.quadratic (2817807255170374)⟩, ⟨25629,.quadratic (2817734291716737)⟩, ⟨25630,.quadratic (2817684173050881)⟩, ⟨25631,.quadratic (2817646057370487)⟩, ⟨30633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22326,.truncation 3⟩, ⟨28128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19021,.truncation 4⟩, ⟨24439,.truncation 2⟩, ⟨25623,.neighbor⟩, ⟨25631,.truncation 2⟩, ⟨31433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21281,.truncation 3⟩, ⟨22326,.neighbor⟩, ⟨27740,.truncation 1⟩, ⟨28128,.neighbor⟩, ⟨28928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19021,.truncation 4⟩, ⟨24439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21280,.truncation 3⟩, ⟨22326,.neighbor⟩, ⟨27740,.truncation 1⟩, ⟨28928,.neighbor⟩, ⟨28932,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19021,.truncation 4⟩, ⟨24439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21233,.truncation 3⟩, ⟨22326,.neighbor⟩, ⟨27740,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1338

private def plans : List Plan := [⟨Stage1337.overrides,Stage1337.pieces⟩, ⟨Stage1338.overrides,Stage1338.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1338 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3301 (ordinaryHeadBands% 3301,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1336 Rebate800OrdinaryScanReads1334To1336.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1336<headSlot k) (high : headSlot k≤1338) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1337 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1338 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1337=3301 by decide +kernel] at lower
  rw [show firstHeadScore 1338=3305 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3301≤k := lower.trans starts
  have beforeEnd : k<3313 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1336 1338
    Rebate800OrdinaryScanReads1334To1336.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1336To1338

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1338To1340

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1339

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19003,.truncation 4⟩, ⟨25611,.truncation 2⟩, ⟨25612,.quadratic (2818741135904634)⟩, ⟨25613,.quadratic (2818667613465750)⟩, ⟨25614,.quadratic (2818617948182649)⟩, ⟨25615,.quadratic (2818579072771450)⟩, ⟨25616,.quadratic (2818505862207191)⟩, ⟨25617,.quadratic (2818432762415322)⟩, ⟨25618,.quadratic (2818382405911261)⟩, ⟨25619,.quadratic (2818344018524357)⟩, ⟨25620,.quadratic (2818272464634575)⟩, ⟨25621,.quadratic (2818199787850723)⟩, ⟨30629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22312,.truncation 3⟩, ⟨28120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19003,.truncation 4⟩, ⟨24427,.truncation 2⟩, ⟨25611,.neighbor⟩, ⟨25621,.truncation 2⟩, ⟨31429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21265,.truncation 3⟩, ⟨22312,.neighbor⟩, ⟨27732,.truncation 1⟩, ⟨28120,.neighbor⟩, ⟨28920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19003,.truncation 4⟩, ⟨24427,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21265,.truncation 3⟩, ⟨22312,.neighbor⟩, ⟨27732,.truncation 1⟩, ⟨28920,.neighbor⟩, ⟨28928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19002,.truncation 4⟩, ⟨24427,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21218,.truncation 3⟩, ⟨22312,.neighbor⟩, ⟨27732,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1339

namespace Stage1340

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18986,.truncation 4⟩, ⟨25599,.truncation 2⟩, ⟨25600,.quadratic (2819439673403243)⟩, ⟨25601,.quadratic (2819366013920994)⟩, ⟨25602,.quadratic (2819316105439669)⟩, ⟨25603,.quadratic (2819276958225815)⟩, ⟨25604,.quadratic (2819203613083940)⟩, ⟨25605,.quadratic (2819130375036995)⟩, ⟨25606,.quadratic (2819081499446178)⟩, ⟨25607,.quadratic (2819041085936963)⟩, ⟨25608,.quadratic (2818969390374362)⟩, ⟨25609,.quadratic (2818896574541256)⟩, ⟨25610,.quadratic (2818847540860540)⟩, ⟨30625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22299,.truncation 3⟩, ⟨28112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18985,.truncation 4⟩, ⟨24415,.truncation 2⟩, ⟨25599,.neighbor⟩, ⟨25611,.truncation 2⟩, ⟨31425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21250,.truncation 3⟩, ⟨22299,.neighbor⟩, ⟨27724,.truncation 1⟩, ⟨28112,.neighbor⟩, ⟨28912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18984,.truncation 4⟩, ⟨24415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21249,.truncation 3⟩, ⟨22299,.neighbor⟩, ⟨27724,.truncation 1⟩, ⟨28912,.neighbor⟩, ⟨28922,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18984,.truncation 4⟩, ⟨24415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21202,.truncation 3⟩, ⟨22299,.neighbor⟩, ⟨27724,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1340

private def plans : List Plan := [⟨Stage1339.overrides,Stage1339.pieces⟩, ⟨Stage1340.overrides,Stage1340.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1340 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3309 (ordinaryHeadBands% 3309,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1338 Rebate800OrdinaryScanReads1336To1338.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1338<headSlot k) (high : headSlot k≤1340) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1339 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1340 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1339=3309 by decide +kernel] at lower
  rw [show firstHeadScore 1340=3313 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3309≤k := lower.trans starts
  have beforeEnd : k<3321 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1338 1340
    Rebate800OrdinaryScanReads1336To1338.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1338To1340

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1340To1342

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1341

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18969,.truncation 4⟩, ⟨25587,.truncation 2⟩, ⟨25588,.quadratic (2820137324010166)⟩, ⟨25589,.quadratic (2820063531311758)⟩, ⟨25590,.quadratic (2820015096646847)⟩, ⟨25591,.quadratic (2819973935734525)⟩, ⟨25592,.quadratic (2819900456768202)⟩, ⟨25593,.quadratic (2819827082784239)⟩, ⟨25594,.quadratic (2819777948041176)⟩, ⟨25595,.quadratic (2819737292084503)⟩, ⟨25596,.quadratic (2819665456209014)⟩, ⟨25597,.quadratic (2819592502156476)⟩, ⟨25598,.quadratic (2819544943566862)⟩, ⟨25599,.quadratic (2819504520877417)⟩, ⟨25600,.quadratic (2819438197793747)⟩, ⟨25601,.quadratic (2819365151016771)⟩, ⟨25602,.quadratic (2819315852160787)⟩, ⟨30621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22286,.truncation 3⟩, ⟨28104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18969,.truncation 4⟩, ⟨24403,.truncation 2⟩, ⟨25587,.neighbor⟩, ⟨25602,.truncation 2⟩, ⟨31421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21233,.truncation 3⟩, ⟨22286,.neighbor⟩, ⟨27716,.truncation 1⟩, ⟨28104,.neighbor⟩, ⟨28904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18968,.truncation 4⟩, ⟨24403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21233,.truncation 3⟩, ⟨22286,.neighbor⟩, ⟨27716,.truncation 1⟩, ⟨28904,.neighbor⟩, ⟨28915,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18967,.truncation 4⟩, ⟨24403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21186,.truncation 3⟩, ⟨22286,.neighbor⟩, ⟨27716,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1341

namespace Stage1342

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18951,.truncation 4⟩, ⟨25575,.truncation 2⟩, ⟨25576,.quadratic (2820834061838349)⟩, ⟨25577,.quadratic (2820760137023510)⟩, ⟨25578,.quadratic (2820711453187753)⟩, ⟨25579,.quadratic (2820670046681586)⟩, ⟨25580,.quadratic (2820596433272041)⟩, ⟨25581,.quadratic (2820522925159201)⟩, ⟨25582,.quadratic (2820475263602527)⟩, ⟨25583,.quadratic (2820432607670180)⟩, ⟨25584,.quadratic (2820360630245598)⟩, ⟨25585,.quadratic (2820287539942368)⟩, ⟨25586,.quadratic (2820239734229438)⟩, ⟨25587,.quadratic (2820199046113765)⟩, ⟨25588,.quadratic (2820133658592114)⟩, ⟨25589,.quadratic (2820060476018819)⟩, ⟨25590,.quadratic (2820012648670214)⟩, ⟨25591,.quadratic (2819972098872283)⟩, ⟨25592,.quadratic (2819900450532987)⟩, ⟨30617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22272,.truncation 3⟩, ⟨28096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18950,.truncation 4⟩, ⟨24391,.truncation 2⟩, ⟨25575,.neighbor⟩, ⟨25592,.truncation 2⟩, ⟨31417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21218,.truncation 3⟩, ⟨22272,.neighbor⟩, ⟨27708,.truncation 1⟩, ⟨28096,.neighbor⟩, ⟨28896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18950,.truncation 4⟩, ⟨24391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21217,.truncation 3⟩, ⟨22272,.neighbor⟩, ⟨27708,.truncation 1⟩, ⟨28896,.neighbor⟩, ⟨28911,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18949,.truncation 4⟩, ⟨24391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21170,.truncation 3⟩, ⟨22272,.neighbor⟩, ⟨27708,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1342

private def plans : List Plan := [⟨Stage1341.overrides,Stage1341.pieces⟩, ⟨Stage1342.overrides,Stage1342.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1342 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3317 (ordinaryHeadBands% 3317,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1340 Rebate800OrdinaryScanReads1338To1340.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1340<headSlot k) (high : headSlot k≤1342) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1341 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1342 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1341=3317 by decide +kernel] at lower
  rw [show firstHeadScore 1342=3321 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3317≤k := lower.trans starts
  have beforeEnd : k<3329 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1340 1342
    Rebate800OrdinaryScanReads1338To1340.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1340To1342

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1342To1344

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1343

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18933,.truncation 4⟩, ⟨25563,.truncation 2⟩, ⟨25564,.quadratic (2821529904088448)⟩, ⟨25565,.quadratic (2821455850544673)⟩, ⟨25566,.quadratic (2821408628131419)⟩, ⟨25567,.quadratic (2821365234096218)⟩, ⟨25568,.quadratic (2821291488647817)⟩, ⟨25569,.quadratic (2821217850376913)⟩, ⟨25570,.quadratic (2821169941288607)⟩, ⟨25571,.quadratic (2821127042804328)⟩, ⟨25572,.quadratic (2821054926761029)⟩, ⟨25573,.quadratic (2820981704374796)⟩, ⟨25574,.quadratic (2820935358346500)⟩, ⟨25575,.quadratic (2820892687262444)⟩, ⟨25576,.quadratic (2820828231541544)⟩, ⟨25577,.quadratic (2820754914801626)⟩, ⟨25578,.quadratic (2820706835651768)⟩, ⟨25579,.quadratic (2820666038217201)⟩, ⟨25580,.quadratic (2820594248078816)⟩, ⟨25581,.quadratic (2820521349273429)⟩, ⟨30613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22258,.truncation 3⟩, ⟨28088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18932,.truncation 4⟩, ⟨24379,.truncation 2⟩, ⟨25563,.neighbor⟩, ⟨25582,.truncation 2⟩, ⟨31413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21202,.truncation 3⟩, ⟨22258,.neighbor⟩, ⟨27700,.truncation 1⟩, ⟨28088,.neighbor⟩, ⟨28888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18931,.truncation 4⟩, ⟨24379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21201,.truncation 3⟩, ⟨22258,.neighbor⟩, ⟨27700,.truncation 1⟩, ⟨28888,.neighbor⟩, ⟨28905,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18931,.truncation 4⟩, ⟨24379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21154,.truncation 3⟩, ⟨22258,.neighbor⟩, ⟨27700,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1343

namespace Stage1344

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18916,.truncation 4⟩, ⟨25551,.truncation 2⟩, ⟨25552,.quadratic (2822224833826945)⟩, ⟨25553,.quadratic (2822150652517746)⟩, ⟨25554,.quadratic (2822103188343811)⟩, ⟨25555,.quadratic (2822059551345605)⟩, ⟨25556,.quadratic (2821985674401803)⟩, ⟨25557,.quadratic (2821911906202285)⟩, ⟨25558,.quadratic (2821865461835828)⟩, ⟨25559,.quadratic (2821820573124464)⟩, ⟨25560,.quadratic (2821748318589407)⟩, ⟨25561,.quadratic (2821674964840195)⟩, ⟨25562,.quadratic (2821628363699616)⟩, ⟨25563,.quadratic (2821585442673457)⟩, ⟨25564,.quadratic (2821521914332357)⟩, ⟨25565,.quadratic (2821448467223811)⟩, ⟨25566,.quadratic (2821401848321557)⟩, ⟨25567,.quadratic (2821359060848122)⟩, ⟨25568,.quadratic (2821287131604976)⟩, ⟨25569,.quadratic (2821214100876254)⟩, ⟨25570,.quadratic (2821167942406837)⟩, ⟨25571,.quadratic (2821125652721333)⟩, ⟨25572,.quadratic (2821054141271714)⟩, ⟨25573,.quadratic (2820981527504093)⟩, ⟨30609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22246,.truncation 3⟩, ⟨28080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18916,.truncation 4⟩, ⟨24367,.truncation 2⟩, ⟨25551,.neighbor⟩, ⟨25573,.truncation 2⟩, ⟨31409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21186,.truncation 3⟩, ⟨21193,.neighbor⟩, ⟨21194,.truncation 3⟩, ⟨21195,.neighbor⟩, ⟨21196,.truncation 3⟩, ⟨22246,.neighbor⟩, ⟨27692,.truncation 1⟩, ⟨28080,.neighbor⟩, ⟨28880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18915,.truncation 4⟩, ⟨24367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21186,.truncation 3⟩, ⟨22246,.neighbor⟩, ⟨27692,.truncation 1⟩, ⟨28880,.neighbor⟩, ⟨28898,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18914,.truncation 4⟩, ⟨24367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21138,.truncation 3⟩, ⟨22246,.neighbor⟩, ⟨27692,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1344

private def plans : List Plan := [⟨Stage1343.overrides,Stage1343.pieces⟩, ⟨Stage1344.overrides,Stage1344.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1344 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3325 (ordinaryHeadBands% 3325,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1342 Rebate800OrdinaryScanReads1340To1342.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1342<headSlot k) (high : headSlot k≤1344) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1343 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1344 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1343=3325 by decide +kernel] at lower
  rw [show firstHeadScore 1344=3329 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3325≤k := lower.trans starts
  have beforeEnd : k<3337 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1342 1344
    Rebate800OrdinaryScanReads1340To1342.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1342To1344

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1344To1346

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1345

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18898,.truncation 4⟩, ⟨25539,.truncation 2⟩, ⟨25540,.quadratic (2822918900122233)⟩, ⟨25541,.quadratic (2822844591151422)⟩, ⟨25542,.quadratic (2822798570508275)⟩, ⟨25543,.quadratic (2822752953554348)⟩, ⟨25544,.quadratic (2822678945017707)⟩, ⟨25545,.quadratic (2822605048156721)⟩, ⟨25546,.quadratic (2822558348471827)⟩, ⟨25547,.quadratic (2822513229727420)⟩, ⟨25548,.quadratic (2822440837121421)⟩, ⟨25549,.quadratic (2822367353171950)⟩, ⟨25550,.quadratic (2822322202168419)⟩, ⟨25551,.quadratic (2822277302782624)⟩, ⟨25552,.quadratic (2822214701972634)⟩, ⟨25553,.quadratic (2822141125130736)⟩, ⟨25554,.quadratic (2822094262638294)⟩, ⟨25555,.quadratic (2822051230486847)⟩, ⟨25556,.quadratic (2821979162672814)⟩, ⟨25557,.quadratic (2821906000096343)⟩, ⟨25558,.quadratic (2821861294033256)⟩, ⟨25559,.quadratic (2821817011787889)⟩, ⟨25560,.quadratic (2821745359708316)⟩, ⟨25561,.quadratic (2821672612533186)⟩, ⟨25562,.quadratic (2821626615020092)⟩, ⟨25563,.quadratic (2821584301310778)⟩, ⟨30605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22231,.truncation 3⟩, ⟨28072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18897,.truncation 4⟩, ⟨24355,.truncation 2⟩, ⟨25539,.neighbor⟩, ⟨25563,.truncation 2⟩, ⟨31405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21175,.truncation 3⟩, ⟨21176,.neighbor⟩, ⟨21179,.truncation 3⟩, ⟨21180,.neighbor⟩, ⟨21182,.truncation 3⟩, ⟨22231,.neighbor⟩, ⟨27684,.truncation 1⟩, ⟨28072,.neighbor⟩, ⟨28872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18897,.truncation 4⟩, ⟨24355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21170,.truncation 3⟩, ⟨22231,.neighbor⟩, ⟨27684,.truncation 1⟩, ⟨28872,.neighbor⟩, ⟨28894,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18897,.truncation 4⟩, ⟨24355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21122,.truncation 3⟩, ⟨21123,.neighbor⟩, ⟨21125,.truncation 3⟩, ⟨21135,.neighbor⟩, ⟨21136,.truncation 3⟩, ⟨22231,.neighbor⟩, ⟨27684,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1345

namespace Stage1346

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18879,.truncation 4⟩, ⟨25527,.truncation 2⟩, ⟨25528,.quadratic (2823612044653343)⟩, ⟨25529,.quadratic (2823537609245682)⟩, ⟨25530,.quadratic (2823491333934649)⟩, ⟨25531,.quadratic (2823445494419779)⟩, ⟨25532,.quadratic (2823371355781969)⟩, ⟨25533,.quadratic (2823297331433112)⟩, ⟨25534,.quadratic (2823252065932812)⟩, ⟨25535,.quadratic (2823204988749011)⟩, ⟨25536,.quadratic (2823132460020229)⟩, ⟨25537,.quadratic (2823058847435686)⟩, ⟨25538,.quadratic (2823013443994334)⟩, ⟨25539,.quadratic (2822968305937052)⟩, ⟨25540,.quadratic (2822906624931585)⟩, ⟨25541,.quadratic (2822832918474391)⟩, ⟨25542,.quadratic (2822787497492891)⟩, ⟨25543,.quadratic (2822742483712900)⟩, ⟨25544,.quadratic (2822670277607462)⟩, ⟨25545,.quadratic (2822596984663561)⟩, ⟨25546,.quadratic (2822552028368619)⟩, ⟨25547,.quadratic (2822507514163036)⟩, ⟨25548,.quadratic (2822435722703210)⟩, ⟨25549,.quadratic (2822362843635327)⟩, ⟨25550,.quadratic (2822318294536762)⟩, ⟨25551,.quadratic (2822274000376688)⟩, ⟨25552,.quadratic (2822213207240931)⟩, ⟨25553,.quadratic (2822140236168272)⟩, ⟨30601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22217,.truncation 3⟩, ⟨28064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18879,.truncation 4⟩, ⟨24343,.truncation 2⟩, ⟨25527,.neighbor⟩, ⟨25553,.truncation 2⟩, ⟨31401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21166,.truncation 3⟩, ⟨21167,.neighbor⟩, ⟨21168,.truncation 3⟩, ⟨22217,.neighbor⟩, ⟨27676,.truncation 1⟩, ⟨28064,.neighbor⟩, ⟨28864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18879,.truncation 4⟩, ⟨24343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21154,.truncation 3⟩, ⟨22217,.neighbor⟩, ⟨27676,.truncation 1⟩, ⟨28864,.neighbor⟩, ⟨28888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18879,.truncation 4⟩, ⟨24343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21107,.truncation 3⟩, ⟨21109,.neighbor⟩, ⟨21113,.truncation 3⟩, ⟨21116,.neighbor⟩, ⟨21117,.truncation 3⟩, ⟨22217,.neighbor⟩, ⟨27676,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1346

private def plans : List Plan := [⟨Stage1345.overrides,Stage1345.pieces⟩, ⟨Stage1346.overrides,Stage1346.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1346 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3333 (ordinaryHeadBands% 3333,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1344 Rebate800OrdinaryScanReads1342To1344.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1344<headSlot k) (high : headSlot k≤1346) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1345 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1346 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1345=3333 by decide +kernel] at lower
  rw [show firstHeadScore 1346=3337 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3333≤k := lower.trans starts
  have beforeEnd : k<3345 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1344 1346
    Rebate800OrdinaryScanReads1342To1344.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1344To1346

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1346To1348

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1347

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18863,.truncation 4⟩, ⟨25515,.truncation 2⟩, ⟨25516,.quadratic (2824304313744893)⟩, ⟨25517,.quadratic (2824229752949602)⟩, ⟨25518,.quadratic (2824184901245978)⟩, ⟨25519,.quadratic (2824137123120310)⟩, ⟨25520,.quadratic (2824062854275993)⟩, ⟨25521,.quadratic (2823988703072953)⟩, ⟨25522,.quadratic (2823943190542978)⟩, ⟨25523,.quadratic (2823895884192687)⟩, ⟨25524,.quadratic (2823823220127741)⟩, ⟨25525,.quadratic (2823749478980534)⟩, ⟨25526,.quadratic (2823705497062896)⟩, ⟨25527,.quadratic (2823658410355927)⟩, ⟨25528,.quadratic (2823597645397101)⟩, ⟨25529,.quadratic (2823523810930297)⟩, ⟨25530,.quadratic (2823478133612232)⟩, ⟨25531,.quadratic (2823432894850787)⟩, ⟨25532,.quadratic (2823360552259677)⟩, ⟨25533,.quadratic (2823287129598164)⟩, ⟨25534,.quadratic (2823243593321650)⟩, ⟨25535,.quadratic (2823197118537006)⟩, ⟨25536,.quadratic (2823125188944542)⟩, ⟨25537,.quadratic (2823052179433523)⟩, ⟨25538,.quadratic (2823007376010596)⟩, ⟨25539,.quadratic (2822962841246766)⟩, ⟨25540,.quadratic (2822902961355063)⟩, ⟨25541,.quadratic (2822829859220340)⟩, ⟨25542,.quadratic (2822786180475151)⟩, ⟨25543,.quadratic (2822741771604217)⟩, ⟨25544,.quadratic (2822670166615446)⟩, ⟨30597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22205,.truncation 3⟩, ⟨28056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18862,.truncation 4⟩, ⟨24331,.truncation 2⟩, ⟨25515,.neighbor⟩, ⟨25544,.truncation 2⟩, ⟨31397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21152,.truncation 3⟩, ⟨22205,.neighbor⟩, ⟨27668,.truncation 1⟩, ⟨28056,.neighbor⟩, ⟨28856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18862,.truncation 4⟩, ⟨24331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21138,.truncation 3⟩, ⟨22205,.neighbor⟩, ⟨27668,.truncation 1⟩, ⟨28856,.neighbor⟩, ⟨28882,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18861,.truncation 4⟩, ⟨24331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21095,.truncation 3⟩, ⟨21097,.neighbor⟩, ⟨21098,.truncation 3⟩, ⟨21101,.neighbor⟩, ⟨21102,.truncation 3⟩, ⟨22205,.neighbor⟩, ⟨27668,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1347

namespace Stage1348

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18845,.truncation 4⟩, ⟨25503,.truncation 2⟩, ⟨25504,.quadratic (2824995659246177)⟩, ⟨25505,.quadratic (2824920973212948)⟩, ⟨25506,.quadratic (2824875869760684)⟩, ⟨25507,.quadratic (2824827874655345)⟩, ⟨25508,.quadratic (2824753476587526)⟩, ⟨25509,.quadratic (2824679199411499)⟩, ⟨25510,.quadratic (2824635100655773)⟩, ⟨25511,.quadratic (2824585867403636)⟩, ⟨25512,.quadratic (2824513068088294)⟩, ⟨25513,.quadratic (2824439199967810)⟩, ⟨25514,.quadratic (2824394958615740)⟩, ⟨25515,.quadratic (2824347654287785)⟩, ⟨25516,.quadratic (2824287801871609)⟩, ⟨25517,.quadratic (2824213840237434)⟩, ⟨25518,.quadratic (2824169584504163)⟩, ⟨25519,.quadratic (2824122405333882)⟩, ⟨25520,.quadratic (2824049926344178)⟩, ⟨25521,.quadratic (2823976375075471)⟩, ⟨25522,.quadratic (2823932584790810)⟩, ⟨25523,.quadratic (2823885878742652)⟩, ⟨25524,.quadratic (2823813812202612)⟩, ⟨25525,.quadratic (2823740672099070)⟩, ⟨25526,.quadratic (2823697288270850)⟩, ⟨25527,.quadratic (2823650802517917)⟩, ⟨25528,.quadratic (2823591832268091)⟩, ⟨25529,.quadratic (2823518600047544)⟩, ⟨25530,.quadratic (2823474650956430)⟩, ⟨25531,.quadratic (2823430014713419)⟩, ⟨25532,.quadratic (2823358271381969)⟩, ⟨25533,.quadratic (2823285452198294)⟩, ⟨25534,.quadratic (2823242516155199)⟩, ⟨25535,.quadratic (2823196645034123)⟩, ⟨30593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22190,.truncation 3⟩, ⟨28048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18845,.truncation 4⟩, ⟨24319,.truncation 2⟩, ⟨25503,.neighbor⟩, ⟨25535,.truncation 2⟩, ⟨31393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21136,.truncation 3⟩, ⟨22190,.neighbor⟩, ⟨27660,.truncation 1⟩, ⟨28048,.neighbor⟩, ⟨28848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18845,.truncation 4⟩, ⟨24319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21122,.truncation 3⟩, ⟨21123,.neighbor⟩, ⟨21125,.truncation 3⟩, ⟨21127,.neighbor⟩, ⟨21128,.truncation 3⟩, ⟨21135,.neighbor⟩, ⟨21136,.truncation 3⟩, ⟨22190,.neighbor⟩, ⟨27660,.truncation 1⟩, ⟨28848,.neighbor⟩, ⟨28877,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18845,.truncation 4⟩, ⟨24319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21074,.truncation 3⟩, ⟨21075,.neighbor⟩, ⟨21078,.truncation 3⟩, ⟨21079,.neighbor⟩, ⟨21080,.truncation 3⟩, ⟨21082,.neighbor⟩, ⟨21083,.truncation 3⟩, ⟨21084,.neighbor⟩, ⟨21085,.truncation 3⟩, ⟨21086,.neighbor⟩, ⟨21087,.truncation 3⟩, ⟨22190,.neighbor⟩, ⟨27660,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1348

private def plans : List Plan := [⟨Stage1347.overrides,Stage1347.pieces⟩, ⟨Stage1348.overrides,Stage1348.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1348 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3341 (ordinaryHeadBands% 3341,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1346 Rebate800OrdinaryScanReads1344To1346.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1346<headSlot k) (high : headSlot k≤1348) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1347 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1348 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1347=3341 by decide +kernel] at lower
  rw [show firstHeadScore 1348=3345 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3341≤k := lower.trans starts
  have beforeEnd : k<3353 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1346 1348
    Rebate800OrdinaryScanReads1344To1346.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1346To1348

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1348To1350

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1349

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18827,.truncation 4⟩, ⟨25491,.truncation 2⟩, ⟨25492,.quadratic (2825686124804739)⟩, ⟨25493,.quadratic (2825611315079474)⟩, ⟨25494,.quadratic (2825567612185975)⟩, ⟨25495,.quadratic (2825517703638162)⟩, ⟨25496,.quadratic (2825443176670478)⟩, ⟨25497,.quadratic (2825368773986876)⟩, ⟨25498,.quadratic (2825324422185638)⟩, ⟨25499,.quadratic (2825274978213070)⟩, ⟨25500,.quadratic (2825202044523575)⟩, ⟨25501,.quadratic (2825128050588380)⟩, ⟨25502,.quadratic (2825085213899446)⟩, ⟨25503,.quadratic (2825035985904871)⟩, ⟨25504,.quadratic (2824977042376059)⟩, ⟨25505,.quadratic (2824902954612761)⟩, ⟨25506,.quadratic (2824858445705747)⟩, ⟨25507,.quadratic (2824811047984208)⟩, ⟨25508,.quadratic (2824738433657679)⟩, ⟨25509,.quadratic (2824664754917418)⟩, ⟨25510,.quadratic (2824622373166646)⟩, ⟨25511,.quadratic (2824573738631332)⟩, ⟨25512,.quadratic (2824501535437326)⟩, ⟨25513,.quadratic (2824428266322665)⟩, ⟨25514,.quadratic (2824384620958408)⟩, ⟨25515,.quadratic (2824337915698847)⟩, ⟨25516,.quadratic (2824279851600973)⟩, ⟨25517,.quadratic (2824206490004066)⟩, ⟨25518,.quadratic (2824163955267545)⟩, ⟨25519,.quadratic (2824117376599174)⟩, ⟨25520,.quadratic (2824045495230141)⟩, ⟨25521,.quadratic (2823972545562807)⟩, ⟨25522,.quadratic (2823929353722955)⟩, ⟨25523,.quadratic (2823883248748676)⟩, ⟨25524,.quadratic (2823812975610538)⟩, ⟨25525,.quadratic (2823740438156483)⟩, ⟨30589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22176,.truncation 3⟩, ⟨28040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18827,.truncation 4⟩, ⟨24307,.truncation 2⟩, ⟨25491,.neighbor⟩, ⟨25525,.truncation 2⟩, ⟨31389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21121,.truncation 3⟩, ⟨22176,.neighbor⟩, ⟨27652,.truncation 1⟩, ⟨28040,.neighbor⟩, ⟨28840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18827,.truncation 4⟩, ⟨24307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21107,.truncation 3⟩, ⟨21108,.neighbor⟩, ⟨21113,.truncation 3⟩, ⟨21114,.neighbor⟩, ⟨21115,.truncation 3⟩, ⟨21116,.neighbor⟩, ⟨21117,.truncation 3⟩, ⟨21119,.neighbor⟩, ⟨21120,.truncation 3⟩, ⟨22176,.neighbor⟩, ⟨27652,.truncation 1⟩, ⟨28840,.neighbor⟩, ⟨28872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18826,.truncation 4⟩, ⟨24307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21061,.truncation 3⟩, ⟨21062,.neighbor⟩, ⟨21064,.truncation 3⟩, ⟨21065,.neighbor⟩, ⟨21069,.truncation 3⟩, ⟨21070,.neighbor⟩, ⟨21072,.truncation 3⟩, ⟨22176,.neighbor⟩, ⟨27652,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1349

namespace Stage1350

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18810,.truncation 4⟩, ⟨25479,.truncation 2⟩, ⟨25480,.quadratic (2826375684416675)⟩, ⟨25481,.quadratic (2826300750770116)⟩, ⟨25482,.quadratic (2826256786584686)⟩, ⟨25483,.quadratic (2826206662815284)⟩, ⟨25484,.quadratic (2826132007056282)⟩, ⟨25485,.quadratic (2826057479603424)⟩, ⟨25486,.quadratic (2826014516197419)⟩, ⟨25487,.quadratic (2825963179478778)⟩, ⟨25488,.quadratic (2825890110760304)⟩, ⟨25489,.quadratic (2825815990049678)⟩, ⟨25490,.quadratic (2825772880115244)⟩, ⟨25491,.quadratic (2825723446773543)⟩, ⟨25492,.quadratic (2825665409695685)⟩, ⟨25493,.quadratic (2825591196920314)⟩, ⟨25494,.quadratic (2825548087985061)⟩, ⟨25495,.quadratic (2825498775856703)⟩, ⟨25496,.quadratic (2825426026776548)⟩, ⟨25497,.quadratic (2825352221454307)⟩, ⟨25498,.quadratic (2825309581565438)⟩, ⟨25499,.quadratic (2825260734781021)⟩, ⟨25500,.quadratic (2825188395813742)⟩, ⟨25501,.quadratic (2825114999570211)⟩, ⟨25502,.quadratic (2825072757206042)⟩, ⟨25503,.quadratic (2825024126521488)⟩, ⟨25504,.quadratic (2824966965048145)⟩, ⟨25505,.quadratic (2824893475565844)⟩, ⟨25506,.quadratic (2824850682341737)⟩, ⟨25507,.quadratic (2824803883449298)⟩, ⟨25508,.quadratic (2824731865134370)⟩, ⟨25509,.quadratic (2824658785502903)⟩, ⟨25510,.quadratic (2824616999836786)⟩, ⟨25511,.quadratic (2824568964569748)⟩, ⟨25512,.quadratic (2824498548366909)⟩, ⟨25513,.quadratic (2824425879846456)⟩, ⟨25514,.quadratic (2824383954491910)⟩, ⟨25515,.quadratic (2824337849853486)⟩, ⟨30585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22164,.truncation 3⟩, ⟨28032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18809,.truncation 4⟩, ⟨24295,.truncation 2⟩, ⟨25479,.neighbor⟩, ⟨25515,.truncation 2⟩, ⟨31385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21105,.truncation 3⟩, ⟨22164,.neighbor⟩, ⟨27644,.truncation 1⟩, ⟨28032,.neighbor⟩, ⟨28832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18809,.truncation 4⟩, ⟨24295,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21099,.truncation 3⟩, ⟨21101,.neighbor⟩, ⟨21104,.truncation 3⟩, ⟨22164,.neighbor⟩, ⟨27644,.truncation 1⟩, ⟨28832,.neighbor⟩, ⟨28866,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18808,.truncation 4⟩, ⟨24295,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21043,.truncation 3⟩, ⟨21044,.neighbor⟩, ⟨21056,.truncation 3⟩, ⟨22164,.neighbor⟩, ⟨27644,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1350

private def plans : List Plan := [⟨Stage1349.overrides,Stage1349.pieces⟩, ⟨Stage1350.overrides,Stage1350.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1350 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3349 (ordinaryHeadBands% 3349,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1348 Rebate800OrdinaryScanReads1346To1348.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1348<headSlot k) (high : headSlot k≤1350) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1349 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1350 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1349=3349 by decide +kernel] at lower
  rw [show firstHeadScore 1350=3353 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3349≤k := lower.trans starts
  have beforeEnd : k<3361 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1348 1350
    Rebate800OrdinaryScanReads1346To1348.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1348To1350

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1350To1352

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1351

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18793,.truncation 4⟩, ⟨25467,.truncation 2⟩, ⟨25468,.quadratic (2827064399284600)⟩, ⟨25469,.quadratic (2826989341097148)⟩, ⟨25470,.quadratic (2826946740969144)⟩, ⟨25471,.quadratic (2826894745879197)⟩, ⟨25472,.quadratic (2826819961338833)⟩, ⟨25473,.quadratic (2826745308018630)⟩, ⟨25474,.quadratic (2826702069771704)⟩, ⟨25475,.quadratic (2826650526767076)⟩, ⟨25476,.quadratic (2826577322598323)⟩, ⟨25477,.quadratic (2826503075385880)⟩, ⟨25478,.quadratic (2826461336899085)⟩, ⟨25479,.quadratic (2826410013815374)⟩, ⟨25480,.quadratic (2826352877994382)⟩, ⟨25481,.quadratic (2826278540200108)⟩, ⟨25482,.quadratic (2826235168528052)⟩, ⟨25483,.quadratic (2826185639981777)⟩, ⟨25484,.quadratic (2826112756387409)⟩, ⟨25485,.quadratic (2826038825194164)⟩, ⟨25486,.quadratic (2825997569184636)⟩, ⟨25487,.quadratic (2825946828610908)⟩, ⟨25488,.quadratic (2825874353426938)⟩, ⟨25489,.quadratic (2825800829143714)⟩, ⟨25490,.quadratic (2825758312568041)⟩, ⟨25491,.quadratic (2825709475456857)⟩, ⟨25492,.quadratic (2825653214389846)⟩, ⟨25493,.quadratic (2825579598399286)⟩, ⟨25494,.quadratic (2825538199823240)⟩, ⟨25495,.quadratic (2825489484808799)⟩, ⟨25496,.quadratic (2825417330184556)⟩, ⟨25497,.quadratic (2825344122399761)⟩, ⟨25498,.quadratic (2825302076853196)⟩, ⟨25499,.quadratic (2825253827491744)⟩, ⟨25500,.quadratic (2825183269055336)⟩, ⟨25501,.quadratic (2825110471195568)⟩, ⟨25502,.quadratic (2825069943274779)⟩, ⟨25503,.quadratic (2825021911618129)⟩, ⟨25504,.quadratic (2824965346251879)⟩, ⟨25505,.quadratic (2824892456434457)⟩, ⟨25506,.quadratic (2824850259649539)⟩, ⟨30581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22150,.truncation 3⟩, ⟨28024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18793,.truncation 4⟩, ⟨24283,.truncation 2⟩, ⟨25467,.neighbor⟩, ⟨25507,.truncation 2⟩, ⟨31381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21089,.truncation 3⟩, ⟨22150,.neighbor⟩, ⟨27636,.truncation 1⟩, ⟨28024,.neighbor⟩, ⟨28824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18792,.truncation 4⟩, ⟨24283,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21088,.truncation 3⟩, ⟨22150,.neighbor⟩, ⟨27636,.truncation 1⟩, ⟨28824,.neighbor⟩, ⟨28860,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18791,.truncation 4⟩, ⟨24283,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21040,.truncation 3⟩, ⟨22150,.neighbor⟩, ⟨27636,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1351

namespace Stage1352

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18775,.truncation 4⟩, ⟨25455,.truncation 2⟩, ⟨25456,.quadratic (2827752194793101)⟩, ⟨25457,.quadratic (2827677014339430)⟩, ⟨25458,.quadratic (2827634160331672)⟩, ⟨25459,.quadratic (2827581952190082)⟩, ⟨25460,.quadratic (2827507040401295)⟩, ⟨25461,.quadratic (2827432262970533)⟩, ⟨25462,.quadratic (2827390399378715)⟩, ⟨25463,.quadratic (2827336993120462)⟩, ⟨25464,.quadratic (2827263655199777)⟩, ⟨25465,.quadratic (2827189282413933)⟩, ⟨25466,.quadratic (2827147274167201)⟩, ⟨25467,.quadratic (2827095749491173)⟩, ⟨25468,.quadratic (2827039507526016)⟩, ⟨25469,.quadratic (2826965043824029)⟩, ⟨25470,.quadratic (2826923035441082)⟩, ⟨25471,.quadratic (2826871634314722)⟩, ⟨25472,.quadratic (2826798614959512)⟩, ⟨25473,.quadratic (2826724557044908)⟩, ⟨25474,.quadratic (2826683022975751)⟩, ⟨25475,.quadratic (2826632074985058)⟩, ⟨25476,.quadratic (2826559463166544)⟩, ⟨25477,.quadratic (2826485811505026)⟩, ⟨25478,.quadratic (2826444665248642)⟩, ⟨25479,.quadratic (2826393937086718)⟩, ⟨25480,.quadratic (2826338571575516)⟩, ⟨25481,.quadratic (2826264829519406)⟩, ⟨25482,.quadratic (2826223163318550)⟩, ⟨25483,.quadratic (2826174230728280)⟩, ⟨25484,.quadratic (2826101940204634)⟩, ⟨25485,.quadratic (2826028604863986)⟩, ⟨25486,.quadratic (2825987941993980)⟩, ⟨25487,.quadratic (2825937797576992)⟩, ⟨25488,.quadratic (2825867096730193)⟩, ⟨25489,.quadratic (2825794169078306)⟩, ⟨25490,.quadratic (2825753361549021)⟩, ⟨25491,.quadratic (2825705121663925)⟩, ⟨25492,.quadratic (2825649454944087)⟩, ⟨25493,.quadratic (2825576436593559)⟩, ⟨25494,.quadratic (2825535632456628)⟩, ⟨25495,.quadratic (2825487515064274)⟩, ⟨25496,.quadratic (2825417139654361)⟩, ⟨30577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22136,.truncation 3⟩, ⟨28016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18774,.truncation 4⟩, ⟨24271,.truncation 2⟩, ⟨25455,.neighbor⟩, ⟨25496,.truncation 2⟩, ⟨31377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21073,.truncation 3⟩, ⟨22136,.neighbor⟩, ⟨27628,.truncation 1⟩, ⟨28016,.neighbor⟩, ⟨28816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18774,.truncation 4⟩, ⟨24271,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21072,.truncation 3⟩, ⟨22136,.neighbor⟩, ⟨27628,.truncation 1⟩, ⟨28816,.neighbor⟩, ⟨28855,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18773,.truncation 4⟩, ⟨24271,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21024,.truncation 3⟩, ⟨22136,.neighbor⟩, ⟨27628,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1352

private def plans : List Plan := [⟨Stage1351.overrides,Stage1351.pieces⟩, ⟨Stage1352.overrides,Stage1352.pieces⟩]

def packed := Rebate800OrdinaryBoundary1352.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3357 (ordinaryHeadBands% 3357,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1350 Rebate800OrdinaryScanReads1348To1350.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1350<headSlot k) (high : headSlot k≤1352) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1351 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1352 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1351=3357 by decide +kernel] at lower
  rw [show firstHeadScore 1352=3361 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3357≤k := lower.trans starts
  have beforeEnd : k<3369 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1350 1352
    Rebate800OrdinaryScanReads1348To1350.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1350To1352

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1320To1352

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1320 1352 Rebate800OrdinaryBoundary1320.packed Rebate800OrdinaryBoundary1352.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1320To1322.block).append Rebate800OrdinaryScanReads1322To1324.block).append Rebate800OrdinaryScanReads1324To1326.block).append Rebate800OrdinaryScanReads1326To1328.block).append Rebate800OrdinaryScanReads1328To1330.block).append Rebate800OrdinaryScanReads1330To1332.block).append Rebate800OrdinaryScanReads1332To1334.block).append Rebate800OrdinaryScanReads1334To1336.block).append Rebate800OrdinaryScanReads1336To1338.block).append Rebate800OrdinaryScanReads1338To1340.block).append Rebate800OrdinaryScanReads1340To1342.block).append Rebate800OrdinaryScanReads1342To1344.block).append Rebate800OrdinaryScanReads1344To1346.block).append Rebate800OrdinaryScanReads1346To1348.block).append Rebate800OrdinaryScanReads1348To1350.block).append Rebate800OrdinaryScanReads1350To1352.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1320To1352
