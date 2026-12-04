import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1480
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1512

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1480To1482

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1481

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16521,.truncation 4⟩, ⟨23907,.truncation 2⟩, ⟨24275,.fallback⟩, ⟨30061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20398,.truncation 3⟩, ⟨26984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16520,.truncation 4⟩, ⟨22725,.truncation 2⟩, ⟨23907,.neighbor⟩, ⟨24275,.truncation 2⟩, ⟨30861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19187,.truncation 3⟩, ⟨19190,.neighbor⟩, ⟨19193,.truncation 3⟩, ⟨19194,.neighbor⟩, ⟨19199,.truncation 3⟩, ⟨20398,.neighbor⟩, ⟨26598,.truncation 1⟩, ⟨26984,.neighbor⟩, ⟨27784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16518,.truncation 4⟩, ⟨22725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19185,.truncation 3⟩, ⟨20398,.neighbor⟩, ⟨26598,.truncation 1⟩, ⟨27784,.neighbor⟩, ⟨28150,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16517,.truncation 4⟩, ⟨22725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19057,.truncation 3⟩, ⟨20398,.neighbor⟩, ⟨26598,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23907,24275)]
  | _, _ => []

end Stage1481

namespace Stage1482

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16501,.truncation 4⟩, ⟨23895,.truncation 2⟩, ⟨24264,.fallback⟩, ⟨30057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20385,.truncation 3⟩, ⟨26976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16501,.truncation 4⟩, ⟨22713,.truncation 2⟩, ⟨23895,.neighbor⟩, ⟨24265,.truncation 2⟩, ⟨30857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19173,.truncation 3⟩, ⟨19174,.neighbor⟩, ⟨19182,.truncation 3⟩, ⟨20385,.neighbor⟩, ⟨26590,.truncation 1⟩, ⟨26976,.neighbor⟩, ⟨27776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16501,.truncation 4⟩, ⟨22713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19170,.truncation 3⟩, ⟨20385,.neighbor⟩, ⟨26590,.truncation 1⟩, ⟨27776,.neighbor⟩, ⟨28144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16501,.truncation 4⟩, ⟨22713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19041,.truncation 3⟩, ⟨20385,.neighbor⟩, ⟨26590,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23895,24264)]
  | _, _ => []

end Stage1482

private def plans : List QuadraticPlan := [⟨⟨Stage1481.overrides,Stage1481.pieces⟩,Stage1481.quadraticRuns⟩, ⟨⟨Stage1482.overrides,Stage1482.pieces⟩,Stage1482.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1482 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3877 (ordinaryHeadBands% 3877,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1480 Rebate800OrdinaryBoundary1480.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1480<headSlot k) (high : headSlot k≤1482) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1481 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1482 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1481=3877 by decide +kernel] at lower
  rw [show firstHeadScore 1482=3881 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3877≤k := lower.trans starts
  have beforeEnd : k<3889 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1480 1482
    Rebate800OrdinaryBoundary1480.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1480To1482

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1482To1484

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1483

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16485,.truncation 4⟩, ⟨23883,.truncation 2⟩, ⟨24256,.fallback⟩, ⟨30053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20373,.truncation 3⟩, ⟨26968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16484,.truncation 4⟩, ⟨22701,.truncation 2⟩, ⟨23883,.neighbor⟩, ⟨24256,.truncation 2⟩, ⟨30853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19170,.truncation 3⟩, ⟨20373,.neighbor⟩, ⟨26582,.truncation 1⟩, ⟨26968,.neighbor⟩, ⟨27768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16483,.truncation 4⟩, ⟨22701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19154,.truncation 3⟩, ⟨20373,.neighbor⟩, ⟨26582,.truncation 1⟩, ⟨27768,.neighbor⟩, ⟨28138,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16482,.truncation 4⟩, ⟨22701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19026,.truncation 3⟩, ⟨20373,.neighbor⟩, ⟨26582,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23883,24256)]
  | _, _ => []

end Stage1483

namespace Stage1484

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16468,.truncation 4⟩, ⟨23871,.truncation 2⟩, ⟨24247,.fallback⟩, ⟨30049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20358,.truncation 3⟩, ⟨26960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16467,.truncation 4⟩, ⟨22689,.truncation 2⟩, ⟨23871,.neighbor⟩, ⟨24247,.truncation 2⟩, ⟨30849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19153,.truncation 3⟩, ⟨20358,.neighbor⟩, ⟨26574,.truncation 1⟩, ⟨26960,.neighbor⟩, ⟨27760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16466,.truncation 4⟩, ⟨22689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19138,.truncation 3⟩, ⟨20358,.neighbor⟩, ⟨26574,.truncation 1⟩, ⟨27760,.neighbor⟩, ⟨28133,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16465,.truncation 4⟩, ⟨22689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19010,.truncation 3⟩, ⟨20358,.neighbor⟩, ⟨26574,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23871,24247)]
  | _, _ => []

end Stage1484

private def plans : List QuadraticPlan := [⟨⟨Stage1483.overrides,Stage1483.pieces⟩,Stage1483.quadraticRuns⟩, ⟨⟨Stage1484.overrides,Stage1484.pieces⟩,Stage1484.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1484 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3885 (ordinaryHeadBands% 3885,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1482 Rebate800OrdinaryScanReads1480To1482.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1482<headSlot k) (high : headSlot k≤1484) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1483 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1484 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1483=3885 by decide +kernel] at lower
  rw [show firstHeadScore 1484=3889 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3885≤k := lower.trans starts
  have beforeEnd : k<3897 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1482 1484
    Rebate800OrdinaryScanReads1480To1482.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1482To1484

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1484To1486

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1485

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16449,.truncation 4⟩, ⟨23859,.truncation 2⟩, ⟨24236,.fallback⟩, ⟨30045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20345,.truncation 3⟩, ⟨26952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16449,.truncation 4⟩, ⟨22677,.truncation 2⟩, ⟨23859,.neighbor⟩, ⟨24237,.truncation 2⟩, ⟨30845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19138,.truncation 3⟩, ⟨20345,.neighbor⟩, ⟨26566,.truncation 1⟩, ⟨26952,.neighbor⟩, ⟨27752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16449,.truncation 4⟩, ⟨22677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19123,.truncation 3⟩, ⟨20345,.neighbor⟩, ⟨26566,.truncation 1⟩, ⟨27752,.neighbor⟩, ⟨28128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16449,.truncation 4⟩, ⟨22677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18994,.truncation 3⟩, ⟨20345,.neighbor⟩, ⟨26566,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23859,24236)]
  | _, _ => []

end Stage1485

namespace Stage1486

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16432,.truncation 4⟩, ⟨23847,.truncation 2⟩, ⟨24228,.fallback⟩, ⟨30041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20333,.truncation 3⟩, ⟨26944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16431,.truncation 4⟩, ⟨22665,.truncation 2⟩, ⟨23847,.neighbor⟩, ⟨24228,.truncation 2⟩, ⟨30841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19123,.truncation 3⟩, ⟨20333,.neighbor⟩, ⟨26558,.truncation 1⟩, ⟨26944,.neighbor⟩, ⟨27744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16430,.truncation 4⟩, ⟨22665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19107,.truncation 3⟩, ⟨20333,.neighbor⟩, ⟨26558,.truncation 1⟩, ⟨27744,.neighbor⟩, ⟨28122,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16429,.truncation 4⟩, ⟨22665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18978,.truncation 3⟩, ⟨20333,.neighbor⟩, ⟨26558,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23847,24228)]
  | _, _ => []

end Stage1486

private def plans : List QuadraticPlan := [⟨⟨Stage1485.overrides,Stage1485.pieces⟩,Stage1485.quadraticRuns⟩, ⟨⟨Stage1486.overrides,Stage1486.pieces⟩,Stage1486.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1486 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3893 (ordinaryHeadBands% 3893,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1484 Rebate800OrdinaryScanReads1482To1484.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1484<headSlot k) (high : headSlot k≤1486) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1485 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1486 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1485=3893 by decide +kernel] at lower
  rw [show firstHeadScore 1486=3897 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3893≤k := lower.trans starts
  have beforeEnd : k<3905 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1484 1486
    Rebate800OrdinaryScanReads1482To1484.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1484To1486

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1486To1488

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1487

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16416,.truncation 4⟩, ⟨23835,.truncation 2⟩, ⟨24219,.fallback⟩, ⟨30037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20318,.truncation 3⟩, ⟨26936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16415,.truncation 4⟩, ⟨22653,.truncation 2⟩, ⟨23835,.neighbor⟩, ⟨24219,.truncation 2⟩, ⟨30837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19106,.truncation 3⟩, ⟨20318,.neighbor⟩, ⟨26550,.truncation 1⟩, ⟨26936,.neighbor⟩, ⟨27736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16414,.truncation 4⟩, ⟨22653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19091,.truncation 3⟩, ⟨20318,.neighbor⟩, ⟨26550,.truncation 1⟩, ⟨27736,.neighbor⟩, ⟨28117,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16413,.truncation 4⟩, ⟨22653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18963,.truncation 3⟩, ⟨20318,.neighbor⟩, ⟨26550,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23835,24219)]
  | _, _ => []

end Stage1487

namespace Stage1488

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16397,.truncation 4⟩, ⟨23823,.truncation 2⟩, ⟨24208,.fallback⟩, ⟨30033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20305,.truncation 3⟩, ⟨26928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16397,.truncation 4⟩, ⟨22641,.truncation 2⟩, ⟨23823,.neighbor⟩, ⟨24209,.truncation 2⟩, ⟨30833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19091,.truncation 3⟩, ⟨20305,.neighbor⟩, ⟨26542,.truncation 1⟩, ⟨26928,.neighbor⟩, ⟨27728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16397,.truncation 4⟩, ⟨22641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19075,.truncation 3⟩, ⟨19076,.neighbor⟩, ⟨19077,.truncation 3⟩, ⟨19081,.neighbor⟩, ⟨19082,.truncation 3⟩, ⟨19084,.neighbor⟩, ⟨19085,.truncation 3⟩, ⟨20305,.neighbor⟩, ⟨26542,.truncation 1⟩, ⟨27728,.neighbor⟩, ⟨28112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16397,.truncation 4⟩, ⟨22641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18947,.truncation 3⟩, ⟨20305,.neighbor⟩, ⟨26542,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23823,24208)]
  | _, _ => []

end Stage1488

private def plans : List QuadraticPlan := [⟨⟨Stage1487.overrides,Stage1487.pieces⟩,Stage1487.quadraticRuns⟩, ⟨⟨Stage1488.overrides,Stage1488.pieces⟩,Stage1488.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1488 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3901 (ordinaryHeadBands% 3901,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1486 Rebate800OrdinaryScanReads1484To1486.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1486<headSlot k) (high : headSlot k≤1488) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1487 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1488 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1487=3901 by decide +kernel] at lower
  rw [show firstHeadScore 1488=3905 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3901≤k := lower.trans starts
  have beforeEnd : k<3913 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1486 1488
    Rebate800OrdinaryScanReads1484To1486.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1486To1488

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1488To1490

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1489

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16380,.truncation 4⟩, ⟨23811,.truncation 2⟩, ⟨24199,.fallback⟩, ⟨30029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20292,.truncation 3⟩, ⟨26920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16379,.truncation 4⟩, ⟨22629,.truncation 2⟩, ⟨23811,.neighbor⟩, ⟨24200,.truncation 2⟩, ⟨30829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19075,.truncation 3⟩, ⟨19076,.neighbor⟩, ⟨19077,.truncation 3⟩, ⟨19081,.neighbor⟩, ⟨19082,.truncation 3⟩, ⟨19084,.neighbor⟩, ⟨19085,.truncation 3⟩, ⟨20292,.neighbor⟩, ⟨26534,.truncation 1⟩, ⟨26920,.neighbor⟩, ⟨27720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16378,.truncation 4⟩, ⟨22629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19064,.truncation 3⟩, ⟨19065,.neighbor⟩, ⟨19066,.truncation 3⟩, ⟨19068,.neighbor⟩, ⟨19071,.truncation 3⟩, ⟨20292,.neighbor⟩, ⟨26534,.truncation 1⟩, ⟨27720,.neighbor⟩, ⟨28105,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16377,.truncation 4⟩, ⟨22629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18931,.truncation 3⟩, ⟨20292,.neighbor⟩, ⟨26534,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23811,24199)]
  | _, _ => []

end Stage1489

namespace Stage1490

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16364,.truncation 4⟩, ⟨23799,.truncation 2⟩, ⟨24191,.fallback⟩, ⟨30025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20278,.truncation 3⟩, ⟨26912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16363,.truncation 4⟩, ⟨22617,.truncation 2⟩, ⟨23799,.neighbor⟩, ⟨24191,.truncation 2⟩, ⟨30825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19064,.truncation 3⟩, ⟨19065,.neighbor⟩, ⟨19066,.truncation 3⟩, ⟨19068,.neighbor⟩, ⟨19071,.truncation 3⟩, ⟨20278,.neighbor⟩, ⟨26526,.truncation 1⟩, ⟨26912,.neighbor⟩, ⟨27712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16362,.truncation 4⟩, ⟨22617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19048,.truncation 3⟩, ⟨19049,.neighbor⟩, ⟨19051,.truncation 3⟩, ⟨19052,.neighbor⟩, ⟨19055,.truncation 3⟩, ⟨20278,.neighbor⟩, ⟨26526,.truncation 1⟩, ⟨27712,.neighbor⟩, ⟨28101,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16361,.truncation 4⟩, ⟨22617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18915,.truncation 3⟩, ⟨20278,.neighbor⟩, ⟨26526,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23799,24191)]
  | _, _ => []

end Stage1490

private def plans : List QuadraticPlan := [⟨⟨Stage1489.overrides,Stage1489.pieces⟩,Stage1489.quadraticRuns⟩, ⟨⟨Stage1490.overrides,Stage1490.pieces⟩,Stage1490.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1490 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3909 (ordinaryHeadBands% 3909,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1488 Rebate800OrdinaryScanReads1486To1488.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1488<headSlot k) (high : headSlot k≤1490) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1489 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1490 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1489=3909 by decide +kernel] at lower
  rw [show firstHeadScore 1490=3913 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3909≤k := lower.trans starts
  have beforeEnd : k<3921 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1488 1490
    Rebate800OrdinaryScanReads1486To1488.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1488To1490

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1490To1492

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1491

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16345,.truncation 4⟩, ⟨23787,.truncation 2⟩, ⟨24180,.fallback⟩, ⟨30021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20265,.truncation 3⟩, ⟨26904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16345,.truncation 4⟩, ⟨22605,.truncation 2⟩, ⟨23787,.neighbor⟩, ⟨24180,.truncation 2⟩, ⟨30821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19048,.truncation 3⟩, ⟨19049,.neighbor⟩, ⟨19051,.truncation 3⟩, ⟨19052,.neighbor⟩, ⟨19055,.truncation 3⟩, ⟨19056,.neighbor⟩, ⟨19057,.truncation 3⟩, ⟨20265,.neighbor⟩, ⟨26518,.truncation 1⟩, ⟨26904,.neighbor⟩, ⟨27704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16345,.truncation 4⟩, ⟨22605,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19041,.truncation 3⟩, ⟨20265,.neighbor⟩, ⟨26518,.truncation 1⟩, ⟨27704,.neighbor⟩, ⟨28096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16344,.truncation 4⟩, ⟨22605,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18899,.truncation 3⟩, ⟨20265,.neighbor⟩, ⟨26518,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23787,24180)]
  | _, _ => []

end Stage1491

namespace Stage1492

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16328,.truncation 4⟩, ⟨23775,.truncation 2⟩, ⟨24171,.fallback⟩, ⟨30017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20252,.truncation 3⟩, ⟨26896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16327,.truncation 4⟩, ⟨22593,.truncation 2⟩, ⟨23775,.neighbor⟩, ⟨24172,.truncation 2⟩, ⟨30817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19041,.truncation 3⟩, ⟨20252,.neighbor⟩, ⟨26510,.truncation 1⟩, ⟨26896,.neighbor⟩, ⟨27696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16326,.truncation 4⟩, ⟨22593,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19026,.truncation 3⟩, ⟨20252,.neighbor⟩, ⟨26510,.truncation 1⟩, ⟨27696,.neighbor⟩, ⟨28089,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16325,.truncation 4⟩, ⟨22593,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18883,.truncation 3⟩, ⟨18889,.neighbor⟩, ⟨18890,.truncation 3⟩, ⟨18893,.neighbor⟩, ⟨18894,.truncation 3⟩, ⟨20252,.neighbor⟩, ⟨26510,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23775,24171)]
  | _, _ => []

end Stage1492

private def plans : List QuadraticPlan := [⟨⟨Stage1491.overrides,Stage1491.pieces⟩,Stage1491.quadraticRuns⟩, ⟨⟨Stage1492.overrides,Stage1492.pieces⟩,Stage1492.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1492 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3917 (ordinaryHeadBands% 3917,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1490 Rebate800OrdinaryScanReads1488To1490.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1490<headSlot k) (high : headSlot k≤1492) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1491 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1492 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1491=3917 by decide +kernel] at lower
  rw [show firstHeadScore 1492=3921 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3917≤k := lower.trans starts
  have beforeEnd : k<3929 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1490 1492
    Rebate800OrdinaryScanReads1488To1490.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1490To1492

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1492To1494

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1493

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16312,.truncation 4⟩, ⟨23763,.truncation 2⟩, ⟨24163,.fallback⟩, ⟨30013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20238,.truncation 3⟩, ⟨26888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16311,.truncation 4⟩, ⟨22581,.truncation 2⟩, ⟨23763,.neighbor⟩, ⟨24163,.truncation 2⟩, ⟨30813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19026,.truncation 3⟩, ⟨20238,.neighbor⟩, ⟨26502,.truncation 1⟩, ⟨26888,.neighbor⟩, ⟨27688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16310,.truncation 4⟩, ⟨22581,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19010,.truncation 3⟩, ⟨20238,.neighbor⟩, ⟨26502,.truncation 1⟩, ⟨27688,.neighbor⟩, ⟨28085,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16309,.truncation 4⟩, ⟨22581,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18872,.truncation 3⟩, ⟨18873,.neighbor⟩, ⟨18874,.truncation 3⟩, ⟨18875,.neighbor⟩, ⟨18878,.truncation 3⟩, ⟨20238,.neighbor⟩, ⟨26502,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23763,24163)]
  | _, _ => []

end Stage1493

namespace Stage1494

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16293,.truncation 4⟩, ⟨23751,.truncation 2⟩, ⟨24151,.fallback⟩, ⟨30009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20225,.truncation 3⟩, ⟨26880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16293,.truncation 4⟩, ⟨22569,.truncation 2⟩, ⟨23751,.neighbor⟩, ⟨24152,.truncation 2⟩, ⟨30809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19010,.truncation 3⟩, ⟨20225,.neighbor⟩, ⟨26494,.truncation 1⟩, ⟨26880,.neighbor⟩, ⟨27680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16293,.truncation 4⟩, ⟨22569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18994,.truncation 3⟩, ⟨20225,.neighbor⟩, ⟨26494,.truncation 1⟩, ⟨27680,.neighbor⟩, ⟨28080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16292,.truncation 4⟩, ⟨22569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18856,.truncation 3⟩, ⟨18857,.neighbor⟩, ⟨18858,.truncation 3⟩, ⟨18860,.neighbor⟩, ⟨18865,.truncation 3⟩, ⟨20225,.neighbor⟩, ⟨26494,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23751,24151)]
  | _, _ => []

end Stage1494

private def plans : List QuadraticPlan := [⟨⟨Stage1493.overrides,Stage1493.pieces⟩,Stage1493.quadraticRuns⟩, ⟨⟨Stage1494.overrides,Stage1494.pieces⟩,Stage1494.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1494 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3925 (ordinaryHeadBands% 3925,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1492 Rebate800OrdinaryScanReads1490To1492.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1492<headSlot k) (high : headSlot k≤1494) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1493 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1494 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1493=3925 by decide +kernel] at lower
  rw [show firstHeadScore 1494=3929 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3925≤k := lower.trans starts
  have beforeEnd : k<3937 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1492 1494
    Rebate800OrdinaryScanReads1490To1492.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1492To1494

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1494To1496

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1495

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16276,.truncation 4⟩, ⟨23739,.truncation 2⟩, ⟨24143,.fallback⟩, ⟨30005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20212,.truncation 3⟩, ⟨26872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16275,.truncation 4⟩, ⟨22557,.truncation 2⟩, ⟨23739,.neighbor⟩, ⟨24144,.truncation 2⟩, ⟨30805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18995,.truncation 3⟩, ⟨20212,.neighbor⟩, ⟨26486,.truncation 1⟩, ⟨26872,.neighbor⟩, ⟨27672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16274,.truncation 4⟩, ⟨22557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18978,.truncation 3⟩, ⟨20212,.neighbor⟩, ⟨26486,.truncation 1⟩, ⟨27672,.neighbor⟩, ⟨28073,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16273,.truncation 4⟩, ⟨22557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18850,.truncation 3⟩, ⟨20212,.neighbor⟩, ⟨26486,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23739,24143)]
  | _, _ => []

end Stage1495

namespace Stage1496

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16260,.truncation 4⟩, ⟨23727,.truncation 2⟩, ⟨24135,.fallback⟩, ⟨30001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20198,.truncation 3⟩, ⟨26864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16258,.truncation 4⟩, ⟨22545,.truncation 2⟩, ⟨23727,.neighbor⟩, ⟨24135,.truncation 2⟩, ⟨30801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18979,.truncation 3⟩, ⟨20198,.neighbor⟩, ⟨26478,.truncation 1⟩, ⟨26864,.neighbor⟩, ⟨27664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16257,.truncation 4⟩, ⟨22545,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18963,.truncation 3⟩, ⟨20198,.neighbor⟩, ⟨26478,.truncation 1⟩, ⟨27664,.neighbor⟩, ⟨28069,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16256,.truncation 4⟩, ⟨22545,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18834,.truncation 3⟩, ⟨20198,.neighbor⟩, ⟨26478,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23727,24135)]
  | _, _ => []

end Stage1496

private def plans : List QuadraticPlan := [⟨⟨Stage1495.overrides,Stage1495.pieces⟩,Stage1495.quadraticRuns⟩, ⟨⟨Stage1496.overrides,Stage1496.pieces⟩,Stage1496.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1496 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3933 (ordinaryHeadBands% 3933,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1494 Rebate800OrdinaryScanReads1492To1494.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1494<headSlot k) (high : headSlot k≤1496) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1495 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1496 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1495=3933 by decide +kernel] at lower
  rw [show firstHeadScore 1496=3937 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3933≤k := lower.trans starts
  have beforeEnd : k<3945 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1494 1496
    Rebate800OrdinaryScanReads1492To1494.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1494To1496

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1496To1498

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1497

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16241,.truncation 4⟩, ⟨23715,.truncation 2⟩, ⟨24123,.fallback⟩, ⟨29997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20184,.truncation 3⟩, ⟨26856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16241,.truncation 4⟩, ⟨22533,.truncation 2⟩, ⟨23715,.neighbor⟩, ⟨24124,.truncation 2⟩, ⟨30797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18963,.truncation 3⟩, ⟨20184,.neighbor⟩, ⟨26470,.truncation 1⟩, ⟨26856,.neighbor⟩, ⟨27656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16241,.truncation 4⟩, ⟨22533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18947,.truncation 3⟩, ⟨20184,.neighbor⟩, ⟨26470,.truncation 1⟩, ⟨27656,.neighbor⟩, ⟨28064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16240,.truncation 4⟩, ⟨22533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18818,.truncation 3⟩, ⟨20184,.neighbor⟩, ⟨26470,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23715,24123)]
  | _, _ => []

end Stage1497

namespace Stage1498

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16224,.truncation 4⟩, ⟨23703,.truncation 2⟩, ⟨24115,.fallback⟩, ⟨29993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20172,.truncation 3⟩, ⟨26848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16223,.truncation 4⟩, ⟨22521,.truncation 2⟩, ⟨23703,.neighbor⟩, ⟨24116,.truncation 2⟩, ⟨30793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18947,.truncation 3⟩, ⟨20172,.neighbor⟩, ⟨26462,.truncation 1⟩, ⟨26848,.neighbor⟩, ⟨27648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16222,.truncation 4⟩, ⟨22521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18932,.truncation 3⟩, ⟨18933,.neighbor⟩, ⟨18934,.truncation 3⟩, ⟨18936,.neighbor⟩, ⟨18939,.truncation 3⟩, ⟨18942,.neighbor⟩, ⟨18945,.truncation 3⟩, ⟨20172,.neighbor⟩, ⟨26462,.truncation 1⟩, ⟨27648,.neighbor⟩, ⟨28057,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16221,.truncation 4⟩, ⟨22521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18802,.truncation 3⟩, ⟨20172,.neighbor⟩, ⟨26462,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23703,24115)]
  | _, _ => []

end Stage1498

private def plans : List QuadraticPlan := [⟨⟨Stage1497.overrides,Stage1497.pieces⟩,Stage1497.quadraticRuns⟩, ⟨⟨Stage1498.overrides,Stage1498.pieces⟩,Stage1498.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1498 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3941 (ordinaryHeadBands% 3941,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1496 Rebate800OrdinaryScanReads1494To1496.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1496<headSlot k) (high : headSlot k≤1498) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1497 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1498 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1497=3941 by decide +kernel] at lower
  rw [show firstHeadScore 1498=3945 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3941≤k := lower.trans starts
  have beforeEnd : k<3953 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1496 1498
    Rebate800OrdinaryScanReads1494To1496.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1496To1498

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1498To1500

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1499

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16207,.truncation 4⟩, ⟨23691,.truncation 2⟩, ⟨24107,.fallback⟩, ⟨29989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20158,.truncation 3⟩, ⟨26840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16206,.truncation 4⟩, ⟨22509,.truncation 2⟩, ⟨23691,.neighbor⟩, ⟨24107,.truncation 2⟩, ⟨30789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18940,.truncation 3⟩, ⟨18941,.neighbor⟩, ⟨18945,.truncation 3⟩, ⟨20158,.neighbor⟩, ⟨26454,.truncation 1⟩, ⟨26840,.neighbor⟩, ⟨27640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16205,.truncation 4⟩, ⟨22509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18919,.truncation 3⟩, ⟨18920,.neighbor⟩, ⟨18922,.truncation 3⟩, ⟨18923,.neighbor⟩, ⟨18924,.truncation 3⟩, ⟨18927,.neighbor⟩, ⟨18929,.truncation 3⟩, ⟨20158,.neighbor⟩, ⟨26454,.truncation 1⟩, ⟨27640,.neighbor⟩, ⟨28053,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16204,.truncation 4⟩, ⟨22509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18786,.truncation 3⟩, ⟨20158,.neighbor⟩, ⟨26454,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23691,24107)]
  | _, _ => []

end Stage1499

namespace Stage1500

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16189,.truncation 4⟩, ⟨23679,.truncation 2⟩, ⟨24095,.fallback⟩, ⟨29985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20144,.truncation 3⟩, ⟨26832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16189,.truncation 4⟩, ⟨22497,.truncation 2⟩, ⟨23679,.neighbor⟩, ⟨24096,.truncation 2⟩, ⟨30785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18929,.truncation 3⟩, ⟨20144,.neighbor⟩, ⟨26446,.truncation 1⟩, ⟨26832,.neighbor⟩, ⟨27632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16189,.truncation 4⟩, ⟨22497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18914,.truncation 3⟩, ⟨20144,.neighbor⟩, ⟨26446,.truncation 1⟩, ⟨27632,.neighbor⟩, ⟨28048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16188,.truncation 4⟩, ⟨22497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18771,.truncation 3⟩, ⟨20144,.neighbor⟩, ⟨26446,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23679,24095)]
  | _, _ => []

end Stage1500

private def plans : List QuadraticPlan := [⟨⟨Stage1499.overrides,Stage1499.pieces⟩,Stage1499.quadraticRuns⟩, ⟨⟨Stage1500.overrides,Stage1500.pieces⟩,Stage1500.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1500 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3949 (ordinaryHeadBands% 3949,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1498 Rebate800OrdinaryScanReads1496To1498.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1498<headSlot k) (high : headSlot k≤1500) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1499 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1500 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1499=3949 by decide +kernel] at lower
  rw [show firstHeadScore 1500=3953 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3949≤k := lower.trans starts
  have beforeEnd : k<3961 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1498 1500
    Rebate800OrdinaryScanReads1496To1498.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1498To1500

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1500To1502

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1501

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16172,.truncation 4⟩, ⟨23667,.truncation 2⟩, ⟨24087,.fallback⟩, ⟨29981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20132,.truncation 3⟩, ⟨26824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16170,.truncation 4⟩, ⟨22485,.truncation 2⟩, ⟨23667,.neighbor⟩, ⟨24088,.truncation 2⟩, ⟨30781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18914,.truncation 3⟩, ⟨20132,.neighbor⟩, ⟨26438,.truncation 1⟩, ⟨26824,.neighbor⟩, ⟨27624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16169,.truncation 4⟩, ⟨22485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18897,.truncation 3⟩, ⟨20132,.neighbor⟩, ⟨26438,.truncation 1⟩, ⟨27624,.neighbor⟩, ⟨28041,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16169,.truncation 4⟩, ⟨22485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18754,.truncation 3⟩, ⟨20132,.neighbor⟩, ⟨26438,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23667,24087)]
  | _, _ => []

end Stage1501

namespace Stage1502

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16155,.truncation 4⟩, ⟨23655,.truncation 2⟩, ⟨24079,.fallback⟩, ⟨29977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20118,.truncation 3⟩, ⟨26816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16154,.truncation 4⟩, ⟨22473,.truncation 2⟩, ⟨23655,.neighbor⟩, ⟨24079,.truncation 2⟩, ⟨30777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18898,.truncation 3⟩, ⟨20118,.neighbor⟩, ⟨26430,.truncation 1⟩, ⟨26816,.neighbor⟩, ⟨27616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16153,.truncation 4⟩, ⟨22473,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18882,.truncation 3⟩, ⟨20118,.neighbor⟩, ⟨26430,.truncation 1⟩, ⟨27616,.neighbor⟩, ⟨28037,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16152,.truncation 4⟩, ⟨22473,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18739,.truncation 3⟩, ⟨20118,.neighbor⟩, ⟨26430,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23655,24079)]
  | _, _ => []

end Stage1502

private def plans : List QuadraticPlan := [⟨⟨Stage1501.overrides,Stage1501.pieces⟩,Stage1501.quadraticRuns⟩, ⟨⟨Stage1502.overrides,Stage1502.pieces⟩,Stage1502.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1502 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3957 (ordinaryHeadBands% 3957,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1500 Rebate800OrdinaryScanReads1498To1500.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1500<headSlot k) (high : headSlot k≤1502) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1501 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1502 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1501=3957 by decide +kernel] at lower
  rw [show firstHeadScore 1502=3961 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3957≤k := lower.trans starts
  have beforeEnd : k<3969 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1500 1502
    Rebate800OrdinaryScanReads1498To1500.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1500To1502

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1502To1504

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1503

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16137,.truncation 4⟩, ⟨23643,.truncation 2⟩, ⟨24067,.fallback⟩, ⟨29973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20104,.truncation 3⟩, ⟨26808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16137,.truncation 4⟩, ⟨22461,.truncation 2⟩, ⟨23643,.neighbor⟩, ⟨24068,.truncation 2⟩, ⟨30773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18882,.truncation 3⟩, ⟨20104,.neighbor⟩, ⟨26422,.truncation 1⟩, ⟨26808,.neighbor⟩, ⟨27608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16137,.truncation 4⟩, ⟨22461,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18867,.truncation 3⟩, ⟨20104,.neighbor⟩, ⟨26422,.truncation 1⟩, ⟨27608,.neighbor⟩, ⟨28032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16136,.truncation 4⟩, ⟨22461,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18723,.truncation 3⟩, ⟨20104,.neighbor⟩, ⟨26422,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23643,24067)]
  | _, _ => []

end Stage1503

namespace Stage1504

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16119,.truncation 4⟩, ⟨23631,.truncation 2⟩, ⟨24059,.fallback⟩, ⟨29969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20092,.truncation 3⟩, ⟨26800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16118,.truncation 4⟩, ⟨22449,.truncation 2⟩, ⟨23631,.neighbor⟩, ⟨24060,.truncation 2⟩, ⟨30769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18867,.truncation 3⟩, ⟨20092,.neighbor⟩, ⟨26414,.truncation 1⟩, ⟨26800,.neighbor⟩, ⟨27600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16117,.truncation 4⟩, ⟨22449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18851,.truncation 3⟩, ⟨20092,.neighbor⟩, ⟨26414,.truncation 1⟩, ⟨27600,.neighbor⟩, ⟨28025,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16117,.truncation 4⟩, ⟨22449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18707,.truncation 3⟩, ⟨20092,.neighbor⟩, ⟨26414,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23631,24059)]
  | _, _ => []

end Stage1504

private def plans : List QuadraticPlan := [⟨⟨Stage1503.overrides,Stage1503.pieces⟩,Stage1503.quadraticRuns⟩, ⟨⟨Stage1504.overrides,Stage1504.pieces⟩,Stage1504.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1504 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3965 (ordinaryHeadBands% 3965,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1502 Rebate800OrdinaryScanReads1500To1502.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1502<headSlot k) (high : headSlot k≤1504) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1503 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1504 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1503=3965 by decide +kernel] at lower
  rw [show firstHeadScore 1504=3969 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3965≤k := lower.trans starts
  have beforeEnd : k<3977 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1502 1504
    Rebate800OrdinaryScanReads1500To1502.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1502To1504

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1504To1506

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1505

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16103,.truncation 4⟩, ⟨23619,.truncation 2⟩, ⟨24051,.fallback⟩, ⟨29965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20078,.truncation 3⟩, ⟨26792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16102,.truncation 4⟩, ⟨22437,.truncation 2⟩, ⟨23619,.neighbor⟩, ⟨24051,.truncation 2⟩, ⟨30765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18852,.truncation 3⟩, ⟨20078,.neighbor⟩, ⟨26406,.truncation 1⟩, ⟨26792,.neighbor⟩, ⟨27592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16101,.truncation 4⟩, ⟨22437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18835,.truncation 3⟩, ⟨18842,.neighbor⟩, ⟨18843,.truncation 3⟩, ⟨20078,.neighbor⟩, ⟨26406,.truncation 1⟩, ⟨27592,.neighbor⟩, ⟨28021,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16100,.truncation 4⟩, ⟨22437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18692,.truncation 3⟩, ⟨18701,.neighbor⟩, ⟨18702,.truncation 3⟩, ⟨20078,.neighbor⟩, ⟨26406,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23619,24051)]
  | _, _ => []

end Stage1505

namespace Stage1506

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16085,.truncation 4⟩, ⟨23607,.truncation 2⟩, ⟨24039,.fallback⟩, ⟨29961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20064,.truncation 3⟩, ⟨26784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16085,.truncation 4⟩, ⟨22425,.truncation 2⟩, ⟨23607,.neighbor⟩, ⟨24040,.truncation 2⟩, ⟨30761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18837,.truncation 3⟩, ⟨18838,.neighbor⟩, ⟨18846,.truncation 3⟩, ⟨18847,.neighbor⟩, ⟨18848,.truncation 3⟩, ⟨20064,.neighbor⟩, ⟨26398,.truncation 1⟩, ⟨26784,.neighbor⟩, ⟨27584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16085,.truncation 4⟩, ⟨22425,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18820,.truncation 3⟩, ⟨18821,.neighbor⟩, ⟨18822,.truncation 3⟩, ⟨18827,.neighbor⟩, ⟨18828,.truncation 3⟩, ⟨20064,.neighbor⟩, ⟨26398,.truncation 1⟩, ⟨27584,.neighbor⟩, ⟨28016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16083,.truncation 4⟩, ⟨22425,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18677,.truncation 3⟩, ⟨18678,.neighbor⟩, ⟨18681,.truncation 3⟩, ⟨18682,.neighbor⟩, ⟨18683,.truncation 3⟩, ⟨18685,.neighbor⟩, ⟨18689,.truncation 3⟩, ⟨20064,.neighbor⟩, ⟨26398,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23607,24039)]
  | _, _ => []

end Stage1506

private def plans : List QuadraticPlan := [⟨⟨Stage1505.overrides,Stage1505.pieces⟩,Stage1505.quadraticRuns⟩, ⟨⟨Stage1506.overrides,Stage1506.pieces⟩,Stage1506.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1506 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3973 (ordinaryHeadBands% 3973,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1504 Rebate800OrdinaryScanReads1502To1504.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1504<headSlot k) (high : headSlot k≤1506) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1505 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1506 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1505=3973 by decide +kernel] at lower
  rw [show firstHeadScore 1506=3977 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3973≤k := lower.trans starts
  have beforeEnd : k<3985 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1504 1506
    Rebate800OrdinaryScanReads1502To1504.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1504To1506

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1506To1508

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1507

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16067,.truncation 4⟩, ⟨23595,.truncation 2⟩, ⟨24031,.fallback⟩, ⟨29957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20052,.truncation 3⟩, ⟨26776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16066,.truncation 4⟩, ⟨22413,.truncation 2⟩, ⟨23595,.neighbor⟩, ⟨24032,.truncation 2⟩, ⟨30757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18820,.truncation 3⟩, ⟨18821,.neighbor⟩, ⟨18822,.truncation 3⟩, ⟨18823,.neighbor⟩, ⟨18825,.truncation 3⟩, ⟨18826,.neighbor⟩, ⟨18830,.truncation 3⟩, ⟨20052,.neighbor⟩, ⟨26390,.truncation 1⟩, ⟨26776,.neighbor⟩, ⟨27576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16065,.truncation 4⟩, ⟨22413,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18808,.truncation 3⟩, ⟨18809,.neighbor⟩, ⟨18812,.truncation 3⟩, ⟨18813,.neighbor⟩, ⟨18817,.truncation 3⟩, ⟨20052,.neighbor⟩, ⟨26390,.truncation 1⟩, ⟨27576,.neighbor⟩, ⟨28009,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16065,.truncation 4⟩, ⟨22413,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18659,.truncation 3⟩, ⟨18660,.neighbor⟩, ⟨18664,.truncation 3⟩, ⟨18665,.neighbor⟩, ⟨18670,.truncation 3⟩, ⟨18671,.neighbor⟩, ⟨18674,.truncation 3⟩, ⟨20052,.neighbor⟩, ⟨26390,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23595,24031)]
  | _, _ => []

end Stage1507

namespace Stage1508

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16051,.truncation 4⟩, ⟨23583,.truncation 2⟩, ⟨24023,.fallback⟩, ⟨29953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20038,.truncation 3⟩, ⟨26768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16050,.truncation 4⟩, ⟨22401,.truncation 2⟩, ⟨23583,.neighbor⟩, ⟨24023,.truncation 2⟩, ⟨30753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18818,.truncation 3⟩, ⟨20038,.neighbor⟩, ⟨26382,.truncation 1⟩, ⟨26768,.neighbor⟩, ⟨27568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16049,.truncation 4⟩, ⟨22401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18797,.truncation 3⟩, ⟨18798,.neighbor⟩, ⟨18801,.truncation 3⟩, ⟨20038,.neighbor⟩, ⟨26382,.truncation 1⟩, ⟨27568,.neighbor⟩, ⟨28005,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16048,.truncation 4⟩, ⟨22401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18646,.truncation 3⟩, ⟨18647,.neighbor⟩, ⟨18653,.truncation 3⟩, ⟨20038,.neighbor⟩, ⟨26382,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23583,24023)]
  | _, _ => []

end Stage1508

private def plans : List QuadraticPlan := [⟨⟨Stage1507.overrides,Stage1507.pieces⟩,Stage1507.quadraticRuns⟩, ⟨⟨Stage1508.overrides,Stage1508.pieces⟩,Stage1508.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1508 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3981 (ordinaryHeadBands% 3981,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1506 Rebate800OrdinaryScanReads1504To1506.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1506<headSlot k) (high : headSlot k≤1508) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1507 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1508 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1507=3981 by decide +kernel] at lower
  rw [show firstHeadScore 1508=3985 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3981≤k := lower.trans starts
  have beforeEnd : k<3993 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1506 1508
    Rebate800OrdinaryScanReads1504To1506.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1506To1508

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1508To1510

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1509

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16033,.truncation 4⟩, ⟨23571,.truncation 2⟩, ⟨24011,.fallback⟩, ⟨29949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20024,.truncation 3⟩, ⟨26760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16033,.truncation 4⟩, ⟨22389,.truncation 2⟩, ⟨23571,.neighbor⟩, ⟨24012,.truncation 2⟩, ⟨30749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18802,.truncation 3⟩, ⟨20024,.neighbor⟩, ⟨26374,.truncation 1⟩, ⟨26760,.neighbor⟩, ⟨27560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16032,.truncation 4⟩, ⟨22389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18786,.truncation 3⟩, ⟨20024,.neighbor⟩, ⟨26374,.truncation 1⟩, ⟨27560,.neighbor⟩, ⟨28000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16031,.truncation 4⟩, ⟨22389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18634,.truncation 3⟩, ⟨18635,.neighbor⟩, ⟨18641,.truncation 3⟩, ⟨20024,.neighbor⟩, ⟨26374,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23571,24011)]
  | _, _ => []

end Stage1509

namespace Stage1510

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16015,.truncation 4⟩, ⟨23559,.truncation 2⟩, ⟨24003,.fallback⟩, ⟨29945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20012,.truncation 3⟩, ⟨26752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16014,.truncation 4⟩, ⟨22377,.truncation 2⟩, ⟨23559,.neighbor⟩, ⟨24004,.truncation 2⟩, ⟨30745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18787,.truncation 3⟩, ⟨20012,.neighbor⟩, ⟨26366,.truncation 1⟩, ⟨26752,.neighbor⟩, ⟨27552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16013,.truncation 4⟩, ⟨22377,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18770,.truncation 3⟩, ⟨20012,.neighbor⟩, ⟨26366,.truncation 1⟩, ⟨27552,.neighbor⟩, ⟨27993,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16013,.truncation 4⟩, ⟨22377,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18625,.truncation 3⟩, ⟨20012,.neighbor⟩, ⟨26366,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23559,24003)]
  | _, _ => []

end Stage1510

private def plans : List QuadraticPlan := [⟨⟨Stage1509.overrides,Stage1509.pieces⟩,Stage1509.quadraticRuns⟩, ⟨⟨Stage1510.overrides,Stage1510.pieces⟩,Stage1510.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1510 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3989 (ordinaryHeadBands% 3989,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1508 Rebate800OrdinaryScanReads1506To1508.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1508<headSlot k) (high : headSlot k≤1510) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1509 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1510 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1509=3989 by decide +kernel] at lower
  rw [show firstHeadScore 1510=3993 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3989≤k := lower.trans starts
  have beforeEnd : k<4001 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1508 1510
    Rebate800OrdinaryScanReads1506To1508.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1508To1510

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1510To1512

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1511

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15999,.truncation 4⟩, ⟨23547,.truncation 2⟩, ⟨23995,.fallback⟩, ⟨29941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19998,.truncation 3⟩, ⟨26744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15998,.truncation 4⟩, ⟨22365,.truncation 2⟩, ⟨23547,.neighbor⟩, ⟨23995,.truncation 2⟩, ⟨30741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18771,.truncation 3⟩, ⟨19998,.neighbor⟩, ⟨26358,.truncation 1⟩, ⟨26744,.neighbor⟩, ⟨27544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15997,.truncation 4⟩, ⟨22365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18754,.truncation 3⟩, ⟨19998,.neighbor⟩, ⟨26358,.truncation 1⟩, ⟨27544,.neighbor⟩, ⟨27989,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨15996,.truncation 4⟩, ⟨22365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18610,.truncation 3⟩, ⟨19998,.neighbor⟩, ⟨26358,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23547,23995)]
  | _, _ => []

end Stage1511

namespace Stage1512

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15981,.truncation 4⟩, ⟨23535,.truncation 2⟩, ⟨23983,.fallback⟩, ⟨29937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19984,.truncation 3⟩, ⟨26736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15981,.truncation 4⟩, ⟨22353,.truncation 2⟩, ⟨23535,.neighbor⟩, ⟨23984,.truncation 2⟩, ⟨30737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18755,.truncation 3⟩, ⟨19984,.neighbor⟩, ⟨26350,.truncation 1⟩, ⟨26736,.neighbor⟩, ⟨27536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15980,.truncation 4⟩, ⟨22353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18739,.truncation 3⟩, ⟨19984,.neighbor⟩, ⟨26350,.truncation 1⟩, ⟨27536,.neighbor⟩, ⟨27984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18594,.truncation 3⟩, ⟨19984,.neighbor⟩, ⟨26350,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23535,23983)]
  | _, _ => []

end Stage1512

private def plans : List QuadraticPlan := [⟨⟨Stage1511.overrides,Stage1511.pieces⟩,Stage1511.quadraticRuns⟩, ⟨⟨Stage1512.overrides,Stage1512.pieces⟩,Stage1512.quadraticRuns⟩]

def packed := Rebate800OrdinaryBoundary1512.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3997 (ordinaryHeadBands% 3997,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1510 Rebate800OrdinaryScanReads1508To1510.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1510<headSlot k) (high : headSlot k≤1512) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1511 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1512 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1511=3997 by decide +kernel] at lower
  rw [show firstHeadScore 1512=4001 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3997≤k := lower.trans starts
  have beforeEnd : k<4009 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1510 1512
    Rebate800OrdinaryScanReads1508To1510.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1510To1512

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1480To1512

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1480 1512 Rebate800OrdinaryBoundary1480.packed Rebate800OrdinaryBoundary1512.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1480To1482.block).append Rebate800OrdinaryScanReads1482To1484.block).append Rebate800OrdinaryScanReads1484To1486.block).append Rebate800OrdinaryScanReads1486To1488.block).append Rebate800OrdinaryScanReads1488To1490.block).append Rebate800OrdinaryScanReads1490To1492.block).append Rebate800OrdinaryScanReads1492To1494.block).append Rebate800OrdinaryScanReads1494To1496.block).append Rebate800OrdinaryScanReads1496To1498.block).append Rebate800OrdinaryScanReads1498To1500.block).append Rebate800OrdinaryScanReads1500To1502.block).append Rebate800OrdinaryScanReads1502To1504.block).append Rebate800OrdinaryScanReads1504To1506.block).append Rebate800OrdinaryScanReads1506To1508.block).append Rebate800OrdinaryScanReads1508To1510.block).append Rebate800OrdinaryScanReads1510To1512.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1480To1512
