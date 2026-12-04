import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1094
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1126

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1094To1096

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1095

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21563,.truncation 4⟩, ⟨27029,.truncation 2⟩, ⟨31243,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24334,.truncation 3⟩, ⟨29348,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21548,.truncation 4⟩, ⟨26265,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32043,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24103,.truncation 3⟩, ⟨24104,.neighbor⟩, ⟨24105,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨28959,.truncation 1⟩, ⟨29348,.neighbor⟩, ⟨29724,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21533,.truncation 4⟩, ⟨26265,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32843,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24099,.truncation 3⟩, ⟨24100,.neighbor⟩, ⟨24101,.truncation 3⟩, ⟨24102,.neighbor⟩, ⟨24103,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨28959,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21518,.truncation 4⟩, ⟨26265,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33643,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24045,.truncation 3⟩, ⟨24047,.neighbor⟩, ⟨24049,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨28959,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1095

namespace Stage1096

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21552,.truncation 4⟩, ⟨27027,.truncation 2⟩, ⟨31242,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24331,.truncation 3⟩, ⟨29346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21536,.truncation 4⟩, ⟨26262,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32042,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24099,.truncation 3⟩, ⟨24100,.neighbor⟩, ⟨24103,.truncation 3⟩, ⟨24331,.neighbor⟩, ⟨28957,.truncation 1⟩, ⟨29346,.neighbor⟩, ⟨29722,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21520,.truncation 4⟩, ⟨26262,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24098,.truncation 3⟩, ⟨24331,.neighbor⟩, ⟨28957,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21504,.truncation 4⟩, ⟨26262,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33642,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24041,.truncation 3⟩, ⟨24042,.neighbor⟩, ⟨24043,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24331,.neighbor⟩, ⟨28957,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1096

private def plans : List Plan := [⟨Stage1095.overrides,Stage1095.pieces⟩, ⟨Stage1096.overrides,Stage1096.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1096 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2695 (ordinaryHeadBands% 2695,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1094 Rebate800OrdinaryBoundary1094.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1094<headSlot k) (high : headSlot k≤1096) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1095 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1096 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1095=2695 by decide +kernel] at lower
  rw [show firstHeadScore 1096=2696 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2695≤k := lower.trans starts
  have beforeEnd : k<2704 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1094 1096
    Rebate800OrdinaryBoundary1094.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1094To1096

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1096To1098

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1097

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21545,.truncation 4⟩, ⟨27025,.truncation 2⟩, ⟨31241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24328,.truncation 3⟩, ⟨29344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21529,.truncation 4⟩, ⟨26259,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24099,.truncation 3⟩, ⟨24328,.neighbor⟩, ⟨28955,.truncation 1⟩, ⟨29344,.neighbor⟩, ⟨29721,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21512,.truncation 4⟩, ⟨26259,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24093,.truncation 3⟩, ⟨24094,.neighbor⟩, ⟨24096,.truncation 3⟩, ⟨24328,.neighbor⟩, ⟨28955,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21495,.truncation 4⟩, ⟨26259,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24041,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24328,.neighbor⟩, ⟨28955,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1097

namespace Stage1098

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21550,.truncation 4⟩, ⟨27022,.truncation 2⟩, ⟨31240,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24324,.truncation 3⟩, ⟨29342,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21535,.truncation 4⟩, ⟨26256,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32040,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24098,.truncation 3⟩, ⟨24324,.neighbor⟩, ⟨28953,.truncation 1⟩, ⟨29342,.neighbor⟩, ⟨29720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21520,.truncation 4⟩, ⟨26256,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32840,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24088,.truncation 3⟩, ⟨24089,.neighbor⟩, ⟨24090,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨24093,.truncation 3⟩, ⟨24095,.neighbor⟩, ⟨24096,.truncation 3⟩, ⟨24324,.neighbor⟩, ⟨28953,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21505,.truncation 4⟩, ⟨26256,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33640,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24033,.truncation 3⟩, ⟨24035,.neighbor⟩, ⟨24039,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24324,.neighbor⟩, ⟨28953,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1098

private def plans : List Plan := [⟨Stage1097.overrides,Stage1097.pieces⟩, ⟨Stage1098.overrides,Stage1098.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1098 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2697 (ordinaryHeadBands% 2697,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1096 Rebate800OrdinaryScanReads1094To1096.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1096<headSlot k) (high : headSlot k≤1098) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1097 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1098 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1097=2697 by decide +kernel] at lower
  rw [show firstHeadScore 1098=2698 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2697≤k := lower.trans starts
  have beforeEnd : k<2706 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1096 1098
    Rebate800OrdinaryScanReads1094To1096.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1096To1098

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1098To1100

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1099

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21537,.truncation 4⟩, ⟨27020,.truncation 2⟩, ⟨31239,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24321,.truncation 3⟩, ⟨29340,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21520,.truncation 4⟩, ⟨26253,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32039,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24091,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨24093,.truncation 3⟩, ⟨24095,.neighbor⟩, ⟨24096,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨28951,.truncation 1⟩, ⟨29340,.neighbor⟩, ⟨29718,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21503,.truncation 4⟩, ⟨26253,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32839,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24086,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨24093,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨28951,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21487,.truncation 4⟩, ⟨26253,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33639,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24032,.truncation 3⟩, ⟨24035,.neighbor⟩, ⟨24037,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨28951,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1099

namespace Stage1100

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21541,.truncation 4⟩, ⟨27018,.truncation 2⟩, ⟨31238,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24318,.truncation 3⟩, ⟨29338,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21526,.truncation 4⟩, ⟨26250,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32038,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24087,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨24093,.truncation 3⟩, ⟨24095,.neighbor⟩, ⟨24096,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨28949,.truncation 1⟩, ⟨29338,.neighbor⟩, ⟨29717,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21512,.truncation 4⟩, ⟨26250,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24084,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨28949,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21496,.truncation 4⟩, ⟨26250,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33638,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24032,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨28949,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1100

private def plans : List Plan := [⟨Stage1099.overrides,Stage1099.pieces⟩, ⟨Stage1100.overrides,Stage1100.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1100 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2699 (ordinaryHeadBands% 2699,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1098 Rebate800OrdinaryScanReads1096To1098.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1098<headSlot k) (high : headSlot k≤1100) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1099 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1100 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1099=2699 by decide +kernel] at lower
  rw [show firstHeadScore 1100=2700 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2699≤k := lower.trans starts
  have beforeEnd : k<2708 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1098 1100
    Rebate800OrdinaryScanReads1096To1098.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1098To1100

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1100To1102

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1101

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21532,.truncation 4⟩, ⟨27015,.truncation 2⟩, ⟨31237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24314,.truncation 3⟩, ⟨29336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21516,.truncation 4⟩, ⟨26247,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24086,.truncation 3⟩, ⟨24314,.neighbor⟩, ⟨28947,.truncation 1⟩, ⟨29336,.neighbor⟩, ⟨29716,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21500,.truncation 4⟩, ⟨26247,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24084,.truncation 3⟩, ⟨24314,.neighbor⟩, ⟨28947,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21484,.truncation 4⟩, ⟨26247,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24026,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24031,.truncation 3⟩, ⟨24314,.neighbor⟩, ⟨28947,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1101

namespace Stage1102

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21531,.truncation 4⟩, ⟨27013,.truncation 2⟩, ⟨31236,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24311,.truncation 3⟩, ⟨29334,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21515,.truncation 4⟩, ⟨26244,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32036,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24084,.truncation 3⟩, ⟨24311,.neighbor⟩, ⟨28945,.truncation 1⟩, ⟨29334,.neighbor⟩, ⟨29714,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21500,.truncation 4⟩, ⟨26244,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32836,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24081,.truncation 3⟩, ⟨24311,.neighbor⟩, ⟨28945,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21484,.truncation 4⟩, ⟨26244,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33636,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24025,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24028,.truncation 3⟩, ⟨24029,.neighbor⟩, ⟨24031,.truncation 3⟩, ⟨24311,.neighbor⟩, ⟨28945,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1102

private def plans : List Plan := [⟨Stage1101.overrides,Stage1101.pieces⟩, ⟨Stage1102.overrides,Stage1102.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1102 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2701 (ordinaryHeadBands% 2701,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1100 Rebate800OrdinaryScanReads1098To1100.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1100<headSlot k) (high : headSlot k≤1102) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1101 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1102 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1101=2701 by decide +kernel] at lower
  rw [show firstHeadScore 1102=2702 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2701≤k := lower.trans starts
  have beforeEnd : k<2710 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1100 1102
    Rebate800OrdinaryScanReads1098To1100.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1100To1102

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1102To1104

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1103

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21535,.truncation 4⟩, ⟨27011,.truncation 2⟩, ⟨31235,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24308,.truncation 3⟩, ⟨29332,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21521,.truncation 4⟩, ⟨26241,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32035,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24081,.truncation 3⟩, ⟨24308,.neighbor⟩, ⟨28943,.truncation 1⟩, ⟨29332,.neighbor⟩, ⟨29713,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21507,.truncation 4⟩, ⟨26241,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32835,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24077,.truncation 3⟩, ⟨24079,.neighbor⟩, ⟨24080,.truncation 3⟩, ⟨24308,.neighbor⟩, ⟨28943,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21493,.truncation 4⟩, ⟨26241,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33635,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24019,.truncation 3⟩, ⟨24020,.neighbor⟩, ⟨24021,.truncation 3⟩, ⟨24023,.neighbor⟩, ⟨24025,.truncation 3⟩, ⟨24308,.neighbor⟩, ⟨28943,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1103

namespace Stage1104

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21509,.truncation 4⟩, ⟨27008,.truncation 2⟩, ⟨31234,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24304,.truncation 3⟩, ⟨29330,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21491,.truncation 4⟩, ⟨26238,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32034,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24078,.truncation 3⟩, ⟨24079,.neighbor⟩, ⟨24080,.truncation 3⟩, ⟨24304,.neighbor⟩, ⟨28941,.truncation 1⟩, ⟨29330,.neighbor⟩, ⟨29712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21472,.truncation 4⟩, ⟨26238,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24074,.truncation 3⟩, ⟨24075,.neighbor⟩, ⟨24077,.truncation 3⟩, ⟨24304,.neighbor⟩, ⟨28941,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21454,.truncation 4⟩, ⟨26238,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33634,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24017,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24304,.neighbor⟩, ⟨28941,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1104

private def plans : List Plan := [⟨Stage1103.overrides,Stage1103.pieces⟩, ⟨Stage1104.overrides,Stage1104.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1104 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2703 (ordinaryHeadBands% 2703,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1102 Rebate800OrdinaryScanReads1100To1102.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1102<headSlot k) (high : headSlot k≤1104) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1103 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1104 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1103=2703 by decide +kernel] at lower
  rw [show firstHeadScore 1104=2704 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2703≤k := lower.trans starts
  have beforeEnd : k<2712 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1102 1104
    Rebate800OrdinaryScanReads1100To1102.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1102To1104

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1104To1106

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1105

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21517,.truncation 4⟩, ⟨27006,.truncation 2⟩, ⟨31233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24301,.truncation 3⟩, ⟨29328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21501,.truncation 4⟩, ⟨26235,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24074,.truncation 3⟩, ⟨24075,.neighbor⟩, ⟨24077,.truncation 3⟩, ⟨24301,.neighbor⟩, ⟨28939,.truncation 1⟩, ⟨29328,.neighbor⟩, ⟨29710,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21485,.truncation 4⟩, ⟨26235,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24072,.truncation 3⟩, ⟨24073,.neighbor⟩, ⟨24074,.truncation 3⟩, ⟨24076,.neighbor⟩, ⟨24077,.truncation 3⟩, ⟨24301,.neighbor⟩, ⟨28939,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21470,.truncation 4⟩, ⟨26235,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24016,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24301,.neighbor⟩, ⟨28939,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1105

namespace Stage1106

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21516,.truncation 4⟩, ⟨27004,.truncation 2⟩, ⟨31232,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24298,.truncation 3⟩, ⟨29326,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21502,.truncation 4⟩, ⟨26232,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32032,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24074,.truncation 3⟩, ⟨24076,.neighbor⟩, ⟨24077,.truncation 3⟩, ⟨24298,.neighbor⟩, ⟨28937,.truncation 1⟩, ⟨29326,.neighbor⟩, ⟨29709,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21487,.truncation 4⟩, ⟨26232,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32832,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24066,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24070,.neighbor⟩, ⟨24072,.truncation 3⟩, ⟨24298,.neighbor⟩, ⟨28937,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21472,.truncation 4⟩, ⟨26232,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33632,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24007,.truncation 3⟩, ⟨24008,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24015,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24298,.neighbor⟩, ⟨28937,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1106

private def plans : List Plan := [⟨Stage1105.overrides,Stage1105.pieces⟩, ⟨Stage1106.overrides,Stage1106.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1106 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2705 (ordinaryHeadBands% 2705,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1104 Rebate800OrdinaryScanReads1102To1104.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1104<headSlot k) (high : headSlot k≤1106) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1105 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1106 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1105=2705 by decide +kernel] at lower
  rw [show firstHeadScore 1106=2706 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2705≤k := lower.trans starts
  have beforeEnd : k<2714 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1104 1106
    Rebate800OrdinaryScanReads1102To1104.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1104To1106

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1106To1108

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1107

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21496,.truncation 4⟩, ⟨27002,.truncation 2⟩, ⟨31231,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24295,.truncation 3⟩, ⟨29324,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21478,.truncation 4⟩, ⟨26229,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32031,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24066,.truncation 3⟩, ⟨24067,.neighbor⟩, ⟨24072,.truncation 3⟩, ⟨24295,.neighbor⟩, ⟨28935,.truncation 1⟩, ⟨29324,.neighbor⟩, ⟨29708,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21459,.truncation 4⟩, ⟨26229,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32831,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24066,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24295,.neighbor⟩, ⟨28935,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21441,.truncation 4⟩, ⟨26229,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33631,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24005,.truncation 3⟩, ⟨24006,.neighbor⟩, ⟨24007,.truncation 3⟩, ⟨24008,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24015,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24295,.neighbor⟩, ⟨28935,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1107

namespace Stage1108

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21502,.truncation 4⟩, ⟨26999,.truncation 2⟩, ⟨31230,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24291,.truncation 3⟩, ⟨29322,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21487,.truncation 4⟩, ⟨26226,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32030,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24066,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24071,.neighbor⟩, ⟨24072,.truncation 3⟩, ⟨24291,.neighbor⟩, ⟨28933,.truncation 1⟩, ⟨29322,.neighbor⟩, ⟨29707,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21471,.truncation 4⟩, ⟨26226,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24065,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24291,.neighbor⟩, ⟨28933,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21455,.truncation 4⟩, ⟨26226,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33630,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24005,.truncation 3⟩, ⟨24006,.neighbor⟩, ⟨24007,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24291,.neighbor⟩, ⟨28933,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1108

private def plans : List Plan := [⟨Stage1107.overrides,Stage1107.pieces⟩, ⟨Stage1108.overrides,Stage1108.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1108 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2707 (ordinaryHeadBands% 2707,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1106 Rebate800OrdinaryScanReads1104To1106.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1106<headSlot k) (high : headSlot k≤1108) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1107 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1108 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1107=2707 by decide +kernel] at lower
  rw [show firstHeadScore 1108=2708 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2707≤k := lower.trans starts
  have beforeEnd : k<2716 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1106 1108
    Rebate800OrdinaryScanReads1104To1106.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1106To1108

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1108To1110

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1109

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21492,.truncation 4⟩, ⟨26997,.truncation 2⟩, ⟨31229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24288,.truncation 3⟩, ⟨29320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21475,.truncation 4⟩, ⟨26223,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24066,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24288,.neighbor⟩, ⟨28931,.truncation 1⟩, ⟨29320,.neighbor⟩, ⟨29706,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21458,.truncation 4⟩, ⟨26223,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24059,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24064,.truncation 3⟩, ⟨24288,.neighbor⟩, ⟨28931,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21441,.truncation 4⟩, ⟨26223,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24002,.neighbor⟩, ⟨24004,.truncation 3⟩, ⟨24288,.neighbor⟩, ⟨28931,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1109

namespace Stage1110

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21494,.truncation 4⟩, ⟨26995,.truncation 2⟩, ⟨31228,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24285,.truncation 3⟩, ⟨29318,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21478,.truncation 4⟩, ⟨26220,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32028,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24065,.truncation 3⟩, ⟨24285,.neighbor⟩, ⟨28929,.truncation 1⟩, ⟨29318,.neighbor⟩, ⟨29704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21462,.truncation 4⟩, ⟨26220,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32828,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24056,.truncation 3⟩, ⟨24057,.neighbor⟩, ⟨24058,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24061,.truncation 3⟩, ⟨24062,.neighbor⟩, ⟨24063,.truncation 3⟩, ⟨24285,.neighbor⟩, ⟨28929,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21446,.truncation 4⟩, ⟨26220,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33628,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24002,.neighbor⟩, ⟨24003,.truncation 3⟩, ⟨24285,.neighbor⟩, ⟨28929,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1110

private def plans : List Plan := [⟨Stage1109.overrides,Stage1109.pieces⟩, ⟨Stage1110.overrides,Stage1110.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1110 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2709 (ordinaryHeadBands% 2709,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1108 Rebate800OrdinaryScanReads1106To1108.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1108<headSlot k) (high : headSlot k≤1110) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1109 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1110 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1109=2709 by decide +kernel] at lower
  rw [show firstHeadScore 1110=2710 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2709≤k := lower.trans starts
  have beforeEnd : k<2718 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1108 1110
    Rebate800OrdinaryScanReads1106To1108.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1108To1110

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1110To1112

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1111

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21490,.truncation 4⟩, ⟨26993,.truncation 2⟩, ⟨31227,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24282,.truncation 3⟩, ⟨29316,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21474,.truncation 4⟩, ⟨26217,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32027,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24056,.truncation 3⟩, ⟨24057,.neighbor⟩, ⟨24059,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24063,.truncation 3⟩, ⟨24282,.neighbor⟩, ⟨28927,.truncation 1⟩, ⟨29316,.neighbor⟩, ⟨29703,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21458,.truncation 4⟩, ⟨26217,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32827,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24053,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24061,.truncation 3⟩, ⟨24282,.neighbor⟩, ⟨28927,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21442,.truncation 4⟩, ⟨26217,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33627,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24282,.neighbor⟩, ⟨28927,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1111

namespace Stage1112

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21488,.truncation 4⟩, ⟨26990,.truncation 2⟩, ⟨31226,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24278,.truncation 3⟩, ⟨29314,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21473,.truncation 4⟩, ⟨26214,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32026,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24053,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24056,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24061,.truncation 3⟩, ⟨24062,.neighbor⟩, ⟨24063,.truncation 3⟩, ⟨24278,.neighbor⟩, ⟨28925,.truncation 1⟩, ⟨29314,.neighbor⟩, ⟨29702,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21458,.truncation 4⟩, ⟨26214,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24049,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24278,.neighbor⟩, ⟨28925,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21443,.truncation 4⟩, ⟨26214,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33626,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24278,.neighbor⟩, ⟨28925,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1112

private def plans : List Plan := [⟨Stage1111.overrides,Stage1111.pieces⟩, ⟨Stage1112.overrides,Stage1112.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1112 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2711 (ordinaryHeadBands% 2711,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1110 Rebate800OrdinaryScanReads1108To1110.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1110<headSlot k) (high : headSlot k≤1112) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1111 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1112 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1111=2711 by decide +kernel] at lower
  rw [show firstHeadScore 1112=2712 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2711≤k := lower.trans starts
  have beforeEnd : k<2720 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1110 1112
    Rebate800OrdinaryScanReads1108To1110.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1110To1112

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1112To1114

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1113

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21481,.truncation 4⟩, ⟨26988,.truncation 2⟩, ⟨31225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24275,.truncation 3⟩, ⟨29312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21465,.truncation 4⟩, ⟨26211,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24052,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24275,.neighbor⟩, ⟨28923,.truncation 1⟩, ⟨29312,.neighbor⟩, ⟨29700,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21449,.truncation 4⟩, ⟨26211,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24049,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24275,.neighbor⟩, ⟨28923,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21433,.truncation 4⟩, ⟨26211,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23993,.truncation 3⟩, ⟨23994,.neighbor⟩, ⟨23995,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24275,.neighbor⟩, ⟨28923,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1113

namespace Stage1114

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21474,.truncation 4⟩, ⟨26986,.truncation 2⟩, ⟨31224,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24272,.truncation 3⟩, ⟨29310,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21458,.truncation 4⟩, ⟨26208,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32024,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24049,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24272,.neighbor⟩, ⟨28921,.truncation 1⟩, ⟨29310,.neighbor⟩, ⟨29699,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21442,.truncation 4⟩, ⟨26208,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32824,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24045,.truncation 3⟩, ⟨24047,.neighbor⟩, ⟨24049,.truncation 3⟩, ⟨24272,.neighbor⟩, ⟨28921,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21425,.truncation 4⟩, ⟨26208,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33624,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23985,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨23992,.truncation 3⟩, ⟨24272,.neighbor⟩, ⟨28921,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1114

private def plans : List Plan := [⟨Stage1113.overrides,Stage1113.pieces⟩, ⟨Stage1114.overrides,Stage1114.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1114 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2713 (ordinaryHeadBands% 2713,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1112 Rebate800OrdinaryScanReads1110To1112.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1112<headSlot k) (high : headSlot k≤1114) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1113 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1114 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1113=2713 by decide +kernel] at lower
  rw [show firstHeadScore 1114=2714 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2713≤k := lower.trans starts
  have beforeEnd : k<2722 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1112 1114
    Rebate800OrdinaryScanReads1110To1112.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1112To1114

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1114To1116

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1115

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21472,.truncation 4⟩, ⟨26983,.truncation 2⟩, ⟨31223,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24268,.truncation 3⟩, ⟨29308,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21457,.truncation 4⟩, ⟨26205,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32023,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24045,.truncation 3⟩, ⟨24047,.neighbor⟩, ⟨24049,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨28919,.truncation 1⟩, ⟨29308,.neighbor⟩, ⟨29698,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21441,.truncation 4⟩, ⟨26205,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32823,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24041,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨28919,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21425,.truncation 4⟩, ⟨26205,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33623,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23983,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨23991,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨28919,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1115

namespace Stage1116

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21461,.truncation 4⟩, ⟨26981,.truncation 2⟩, ⟨31222,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24265,.truncation 3⟩, ⟨29306,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21444,.truncation 4⟩, ⟨26202,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32022,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24041,.truncation 3⟩, ⟨24042,.neighbor⟩, ⟨24043,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24047,.neighbor⟩, ⟨24048,.truncation 3⟩, ⟨24265,.neighbor⟩, ⟨28917,.truncation 1⟩, ⟨29306,.neighbor⟩, ⟨29696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21426,.truncation 4⟩, ⟨26202,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24041,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24265,.neighbor⟩, ⟨28917,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21409,.truncation 4⟩, ⟨26202,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33622,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23978,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23982,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨23988,.neighbor⟩, ⟨23989,.truncation 3⟩, ⟨24265,.neighbor⟩, ⟨28917,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1116

private def plans : List Plan := [⟨Stage1115.overrides,Stage1115.pieces⟩, ⟨Stage1116.overrides,Stage1116.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1116 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2715 (ordinaryHeadBands% 2715,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1114 Rebate800OrdinaryScanReads1112To1114.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1114<headSlot k) (high : headSlot k≤1116) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1115 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1116 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1115=2715 by decide +kernel] at lower
  rw [show firstHeadScore 1116=2716 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2715≤k := lower.trans starts
  have beforeEnd : k<2724 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1114 1116
    Rebate800OrdinaryScanReads1112To1114.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1114To1116

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1116To1118

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1117

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21469,.truncation 4⟩, ⟨26979,.truncation 2⟩, ⟨31221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24262,.truncation 3⟩, ⟨29304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21454,.truncation 4⟩, ⟨26199,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24041,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨28915,.truncation 1⟩, ⟨29304,.neighbor⟩, ⟨29695,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21439,.truncation 4⟩, ⟨26199,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24033,.truncation 3⟩, ⟨24035,.neighbor⟩, ⟨24037,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨28915,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21424,.truncation 4⟩, ⟨26199,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23977,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23981,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨28915,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1117

namespace Stage1118

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21459,.truncation 4⟩, ⟨26976,.truncation 2⟩, ⟨31220,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24258,.truncation 3⟩, ⟨29302,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21444,.truncation 4⟩, ⟨26196,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32020,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24033,.truncation 3⟩, ⟨24034,.neighbor⟩, ⟨24039,.truncation 3⟩, ⟨24044,.neighbor⟩, ⟨24045,.truncation 3⟩, ⟨24258,.neighbor⟩, ⟨28913,.truncation 1⟩, ⟨29302,.neighbor⟩, ⟨29694,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21428,.truncation 4⟩, ⟨26196,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32820,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24032,.truncation 3⟩, ⟨24036,.neighbor⟩, ⟨24037,.truncation 3⟩, ⟨24258,.neighbor⟩, ⟨28913,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21412,.truncation 4⟩, ⟨26196,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33620,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23981,.truncation 3⟩, ⟨24258,.neighbor⟩, ⟨28913,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1118

private def plans : List Plan := [⟨Stage1117.overrides,Stage1117.pieces⟩, ⟨Stage1118.overrides,Stage1118.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1118 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2717 (ordinaryHeadBands% 2717,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1116 Rebate800OrdinaryScanReads1114To1116.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1116<headSlot k) (high : headSlot k≤1118) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1117 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1118 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1117=2717 by decide +kernel] at lower
  rw [show firstHeadScore 1118=2718 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2717≤k := lower.trans starts
  have beforeEnd : k<2726 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1116 1118
    Rebate800OrdinaryScanReads1114To1116.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1116To1118

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1118To1120

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1119

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21448,.truncation 4⟩, ⟨26974,.truncation 2⟩, ⟨31219,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24255,.truncation 3⟩, ⟨29300,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21431,.truncation 4⟩, ⟨26193,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32019,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24033,.truncation 3⟩, ⟨24036,.neighbor⟩, ⟨24037,.truncation 3⟩, ⟨24255,.neighbor⟩, ⟨28911,.truncation 1⟩, ⟨29300,.neighbor⟩, ⟨29692,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21413,.truncation 4⟩, ⟨26193,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32819,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24032,.truncation 3⟩, ⟨24255,.neighbor⟩, ⟨28911,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21396,.truncation 4⟩, ⟨26193,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33619,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨24255,.neighbor⟩, ⟨28911,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1119

namespace Stage1120

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21448,.truncation 4⟩, ⟨26972,.truncation 2⟩, ⟨31218,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24252,.truncation 3⟩, ⟨29298,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21432,.truncation 4⟩, ⟨26190,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32018,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24032,.truncation 3⟩, ⟨24252,.neighbor⟩, ⟨28909,.truncation 1⟩, ⟨29298,.neighbor⟩, ⟨29691,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21416,.truncation 4⟩, ⟨26190,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24026,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24031,.truncation 3⟩, ⟨24252,.neighbor⟩, ⟨28909,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21399,.truncation 4⟩, ⟨26190,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33618,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23966,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨23969,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨23971,.truncation 3⟩, ⟨23972,.neighbor⟩, ⟨23973,.truncation 3⟩, ⟨23975,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨24252,.neighbor⟩, ⟨28909,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1120

private def plans : List Plan := [⟨Stage1119.overrides,Stage1119.pieces⟩, ⟨Stage1120.overrides,Stage1120.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1120 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2719 (ordinaryHeadBands% 2719,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1118 Rebate800OrdinaryScanReads1116To1118.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1118<headSlot k) (high : headSlot k≤1120) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1119 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1120 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1119=2719 by decide +kernel] at lower
  rw [show firstHeadScore 1120=2720 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2719≤k := lower.trans starts
  have beforeEnd : k<2728 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1118 1120
    Rebate800OrdinaryScanReads1116To1118.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1118To1120

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1120To1122

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1121

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21448,.truncation 4⟩, ⟨26969,.truncation 2⟩, ⟨31217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24248,.truncation 3⟩, ⟨29296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21433,.truncation 4⟩, ⟨26187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24026,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24031,.truncation 3⟩, ⟨24248,.neighbor⟩, ⟨28907,.truncation 1⟩, ⟨29296,.neighbor⟩, ⟨29690,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21417,.truncation 4⟩, ⟨26187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24025,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24028,.truncation 3⟩, ⟨24029,.neighbor⟩, ⟨24031,.truncation 3⟩, ⟨24248,.neighbor⟩, ⟨28907,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21402,.truncation 4⟩, ⟨26187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23966,.truncation 3⟩, ⟨23968,.neighbor⟩, ⟨23969,.truncation 3⟩, ⟨24248,.neighbor⟩, ⟨28907,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1121

namespace Stage1122

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21438,.truncation 4⟩, ⟨26967,.truncation 2⟩, ⟨31216,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24245,.truncation 3⟩, ⟨29294,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21422,.truncation 4⟩, ⟨26184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32016,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24025,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24028,.truncation 3⟩, ⟨24029,.neighbor⟩, ⟨24031,.truncation 3⟩, ⟨24245,.neighbor⟩, ⟨28905,.truncation 1⟩, ⟨29294,.neighbor⟩, ⟨29688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21405,.truncation 4⟩, ⟨26184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32816,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24021,.truncation 3⟩, ⟨24022,.neighbor⟩, ⟨24025,.truncation 3⟩, ⟨24245,.neighbor⟩, ⟨28905,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21388,.truncation 4⟩, ⟨26184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33616,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23965,.truncation 3⟩, ⟨24245,.neighbor⟩, ⟨28905,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1122

private def plans : List Plan := [⟨Stage1121.overrides,Stage1121.pieces⟩, ⟨Stage1122.overrides,Stage1122.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1122 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2721 (ordinaryHeadBands% 2721,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1120 Rebate800OrdinaryScanReads1118To1120.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1120<headSlot k) (high : headSlot k≤1122) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1121 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1122 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1121=2721 by decide +kernel] at lower
  rw [show firstHeadScore 1122=2722 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2721≤k := lower.trans starts
  have beforeEnd : k<2730 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1120 1122
    Rebate800OrdinaryScanReads1118To1120.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1120To1122

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1122To1124

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1123

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21442,.truncation 4⟩, ⟨26965,.truncation 2⟩, ⟨31215,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24242,.truncation 3⟩, ⟨29292,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21427,.truncation 4⟩, ⟨26181,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32015,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24021,.truncation 3⟩, ⟨24022,.neighbor⟩, ⟨24025,.truncation 3⟩, ⟨24027,.neighbor⟩, ⟨24028,.truncation 3⟩, ⟨24242,.neighbor⟩, ⟨28903,.truncation 1⟩, ⟨29292,.neighbor⟩, ⟨29687,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21412,.truncation 4⟩, ⟨26181,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32815,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24019,.truncation 3⟩, ⟨24020,.neighbor⟩, ⟨24021,.truncation 3⟩, ⟨24242,.neighbor⟩, ⟨28903,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21397,.truncation 4⟩, ⟨26181,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33615,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23960,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23964,.truncation 3⟩, ⟨24242,.neighbor⟩, ⟨28903,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1123

namespace Stage1124

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21425,.truncation 4⟩, ⟨26962,.truncation 2⟩, ⟨31214,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24238,.truncation 3⟩, ⟨29290,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21407,.truncation 4⟩, ⟨26178,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32014,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24019,.truncation 3⟩, ⟨24020,.neighbor⟩, ⟨24021,.truncation 3⟩, ⟨24023,.neighbor⟩, ⟨24024,.truncation 3⟩, ⟨24238,.neighbor⟩, ⟨28901,.truncation 1⟩, ⟨29290,.neighbor⟩, ⟨29686,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21390,.truncation 4⟩, ⟨26178,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24016,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24238,.neighbor⟩, ⟨28901,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21372,.truncation 4⟩, ⟨26178,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33614,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23959,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23962,.truncation 3⟩, ⟨23963,.neighbor⟩, ⟨23964,.truncation 3⟩, ⟨24238,.neighbor⟩, ⟨28901,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1124

private def plans : List Plan := [⟨Stage1123.overrides,Stage1123.pieces⟩, ⟨Stage1124.overrides,Stage1124.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1124 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2723 (ordinaryHeadBands% 2723,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1122 Rebate800OrdinaryScanReads1120To1122.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1122<headSlot k) (high : headSlot k≤1124) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1123 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1124 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1123=2723 by decide +kernel] at lower
  rw [show firstHeadScore 1124=2724 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2723≤k := lower.trans starts
  have beforeEnd : k<2732 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1122 1124
    Rebate800OrdinaryScanReads1120To1122.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1122To1124

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1124To1126

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1125

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21430,.truncation 4⟩, ⟨26960,.truncation 2⟩, ⟨31213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24235,.truncation 3⟩, ⟨29288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21415,.truncation 4⟩, ⟨26175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24016,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24235,.neighbor⟩, ⟨28899,.truncation 1⟩, ⟨29288,.neighbor⟩, ⟨29684,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21399,.truncation 4⟩, ⟨26175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24007,.truncation 3⟩, ⟨24008,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24015,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24235,.neighbor⟩, ⟨28899,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21383,.truncation 4⟩, ⟨26175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23956,.truncation 3⟩, ⟨23958,.neighbor⟩, ⟨23959,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23962,.truncation 3⟩, ⟨24235,.neighbor⟩, ⟨28899,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1125

namespace Stage1126

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21425,.truncation 4⟩, ⟨26958,.truncation 2⟩, ⟨31212,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24232,.truncation 3⟩, ⟨29286,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21409,.truncation 4⟩, ⟨26172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32012,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24016,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24232,.neighbor⟩, ⟨28897,.truncation 1⟩, ⟨29286,.neighbor⟩, ⟨29683,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21393,.truncation 4⟩, ⟨26172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32812,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24007,.truncation 3⟩, ⟨24008,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24015,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24232,.neighbor⟩, ⟨28897,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21377,.truncation 4⟩, ⟨26172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33612,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23953,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨23956,.truncation 3⟩, ⟨23958,.neighbor⟩, ⟨23959,.truncation 3⟩, ⟨24232,.neighbor⟩, ⟨28897,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1126

private def plans : List Plan := [⟨Stage1125.overrides,Stage1125.pieces⟩, ⟨Stage1126.overrides,Stage1126.pieces⟩]

def packed := Rebate800OrdinaryBoundary1126.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2725 (ordinaryHeadBands% 2725,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1124 Rebate800OrdinaryScanReads1122To1124.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1124<headSlot k) (high : headSlot k≤1126) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1125 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1126 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1125=2725 by decide +kernel] at lower
  rw [show firstHeadScore 1126=2726 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2725≤k := lower.trans starts
  have beforeEnd : k<2734 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1124 1126
    Rebate800OrdinaryScanReads1122To1124.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1124To1126

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1094To1126

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1094 1126 Rebate800OrdinaryBoundary1094.packed Rebate800OrdinaryBoundary1126.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1094To1096.block).append Rebate800OrdinaryScanReads1096To1098.block).append Rebate800OrdinaryScanReads1098To1100.block).append Rebate800OrdinaryScanReads1100To1102.block).append Rebate800OrdinaryScanReads1102To1104.block).append Rebate800OrdinaryScanReads1104To1106.block).append Rebate800OrdinaryScanReads1106To1108.block).append Rebate800OrdinaryScanReads1108To1110.block).append Rebate800OrdinaryScanReads1110To1112.block).append Rebate800OrdinaryScanReads1112To1114.block).append Rebate800OrdinaryScanReads1114To1116.block).append Rebate800OrdinaryScanReads1116To1118.block).append Rebate800OrdinaryScanReads1118To1120.block).append Rebate800OrdinaryScanReads1120To1122.block).append Rebate800OrdinaryScanReads1122To1124.block).append Rebate800OrdinaryScanReads1124To1126.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1094To1126
