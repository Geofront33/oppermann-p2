import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1512
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1544

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1512To1514

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1513

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15963,.truncation 4⟩, ⟨23523,.truncation 2⟩, ⟨23975,.fallback⟩, ⟨29933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19972,.truncation 3⟩, ⟨26728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15962,.truncation 4⟩, ⟨22341,.truncation 2⟩, ⟨23523,.neighbor⟩, ⟨23976,.truncation 2⟩, ⟨30733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18740,.truncation 3⟩, ⟨18741,.neighbor⟩, ⟨18745,.truncation 3⟩, ⟨18746,.neighbor⟩, ⟨18748,.truncation 3⟩, ⟨19972,.neighbor⟩, ⟨26342,.truncation 1⟩, ⟨26728,.neighbor⟩, ⟨27528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15961,.truncation 4⟩, ⟨22341,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18723,.truncation 3⟩, ⟨19972,.neighbor⟩, ⟨26342,.truncation 1⟩, ⟨27528,.neighbor⟩, ⟨27977,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22341,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18579,.truncation 3⟩, ⟨19972,.neighbor⟩, ⟨26342,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23523,23975)]
  | _, _ => []

end Stage1513

namespace Stage1514

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15947,.truncation 4⟩, ⟨23511,.truncation 2⟩, ⟨23967,.fallback⟩, ⟨29929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19958,.truncation 3⟩, ⟨26720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15946,.truncation 4⟩, ⟨22329,.truncation 2⟩, ⟨23511,.neighbor⟩, ⟨23967,.truncation 2⟩, ⟨30729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18723,.truncation 3⟩, ⟨18725,.neighbor⟩, ⟨18728,.truncation 3⟩, ⟨18730,.neighbor⟩, ⟨18732,.truncation 3⟩, ⟨18733,.neighbor⟩, ⟨18735,.truncation 3⟩, ⟨19958,.neighbor⟩, ⟨26334,.truncation 1⟩, ⟨26720,.neighbor⟩, ⟨27520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15945,.truncation 4⟩, ⟨22329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18708,.truncation 3⟩, ⟨18710,.neighbor⟩, ⟨18713,.truncation 3⟩, ⟨18715,.neighbor⟩, ⟨18716,.truncation 3⟩, ⟨19958,.neighbor⟩, ⟨26334,.truncation 1⟩, ⟨27520,.neighbor⟩, ⟨27973,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18563,.truncation 3⟩, ⟨19958,.neighbor⟩, ⟨26334,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23511,23967)]
  | _, _ => []

end Stage1514

private def plans : List QuadraticPlan := [⟨⟨Stage1513.overrides,Stage1513.pieces⟩,Stage1513.quadraticRuns⟩, ⟨⟨Stage1514.overrides,Stage1514.pieces⟩,Stage1514.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1514 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4005 (ordinaryHeadBands% 4005,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1512 Rebate800OrdinaryBoundary1512.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1512<headSlot k) (high : headSlot k≤1514) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1513 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1514 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1513=4005 by decide +kernel] at lower
  rw [show firstHeadScore 1514=4009 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4005≤k := lower.trans starts
  have beforeEnd : k<4017 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1512 1514
    Rebate800OrdinaryBoundary1512.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1512To1514

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1514To1516

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1515

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15929,.truncation 4⟩, ⟨23499,.truncation 2⟩, ⟨23955,.fallback⟩, ⟨29925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19944,.truncation 3⟩, ⟨26712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15929,.truncation 4⟩, ⟨22317,.truncation 2⟩, ⟨23499,.neighbor⟩, ⟨23956,.truncation 2⟩, ⟨30725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18720,.truncation 3⟩, ⟨19944,.neighbor⟩, ⟨26326,.truncation 1⟩, ⟨26712,.neighbor⟩, ⟨27512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15928,.truncation 4⟩, ⟨22317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18696,.truncation 3⟩, ⟨18697,.neighbor⟩, ⟨18698,.truncation 3⟩, ⟨18699,.neighbor⟩, ⟨18705,.truncation 3⟩, ⟨19944,.neighbor⟩, ⟨26326,.truncation 1⟩, ⟨27512,.neighbor⟩, ⟨27968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18547,.truncation 3⟩, ⟨19944,.neighbor⟩, ⟨26326,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23499,23955)]
  | _, _ => []

end Stage1515

namespace Stage1516

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15911,.truncation 4⟩, ⟨23487,.truncation 2⟩, ⟨23947,.fallback⟩, ⟨29921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19932,.truncation 3⟩, ⟨26704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15910,.truncation 4⟩, ⟨22305,.truncation 2⟩, ⟨23487,.neighbor⟩, ⟨23948,.truncation 2⟩, ⟨30721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18706,.truncation 3⟩, ⟨19932,.neighbor⟩, ⟨26318,.truncation 1⟩, ⟨26704,.neighbor⟩, ⟨27504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15909,.truncation 4⟩, ⟨22305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18690,.truncation 3⟩, ⟨19932,.neighbor⟩, ⟨26318,.truncation 1⟩, ⟨27504,.neighbor⟩, ⟨27961,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18531,.truncation 3⟩, ⟨19932,.neighbor⟩, ⟨26318,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23487,23947)]
  | _, _ => []

end Stage1516

private def plans : List QuadraticPlan := [⟨⟨Stage1515.overrides,Stage1515.pieces⟩,Stage1515.quadraticRuns⟩, ⟨⟨Stage1516.overrides,Stage1516.pieces⟩,Stage1516.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1516 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4013 (ordinaryHeadBands% 4013,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1514 Rebate800OrdinaryScanReads1512To1514.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1514<headSlot k) (high : headSlot k≤1516) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1515 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1516 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1515=4013 by decide +kernel] at lower
  rw [show firstHeadScore 1516=4017 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4013≤k := lower.trans starts
  have beforeEnd : k<4025 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1514 1516
    Rebate800OrdinaryScanReads1512To1514.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1514To1516

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1516To1518

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1517

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15895,.truncation 4⟩, ⟨23475,.truncation 2⟩, ⟨23939,.fallback⟩, ⟨29917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19918,.truncation 3⟩, ⟨26696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15894,.truncation 4⟩, ⟨22293,.truncation 2⟩, ⟨23475,.neighbor⟩, ⟨23939,.truncation 2⟩, ⟨30717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18690,.truncation 3⟩, ⟨19918,.neighbor⟩, ⟨26310,.truncation 1⟩, ⟨26696,.neighbor⟩, ⟨27496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15892,.truncation 4⟩, ⟨22293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18674,.truncation 3⟩, ⟨19918,.neighbor⟩, ⟨26310,.truncation 1⟩, ⟨27496,.neighbor⟩, ⟨27957,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18515,.truncation 3⟩, ⟨19918,.neighbor⟩, ⟨26310,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23475,23939)]
  | _, _ => []

end Stage1517

namespace Stage1518

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15877,.truncation 4⟩, ⟨23463,.truncation 2⟩, ⟨23927,.fallback⟩, ⟨29913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19904,.truncation 3⟩, ⟨26688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15877,.truncation 4⟩, ⟨22281,.truncation 2⟩, ⟨23463,.neighbor⟩, ⟨23928,.truncation 2⟩, ⟨30713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18675,.truncation 3⟩, ⟨19904,.neighbor⟩, ⟨26302,.truncation 1⟩, ⟨26688,.neighbor⟩, ⟨27488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15876,.truncation 4⟩, ⟨22281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18659,.truncation 3⟩, ⟨19904,.neighbor⟩, ⟨26302,.truncation 1⟩, ⟨27488,.neighbor⟩, ⟨27952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18500,.truncation 3⟩, ⟨19904,.neighbor⟩, ⟨26302,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23463,23927)]
  | _, _ => []

end Stage1518

private def plans : List QuadraticPlan := [⟨⟨Stage1517.overrides,Stage1517.pieces⟩,Stage1517.quadraticRuns⟩, ⟨⟨Stage1518.overrides,Stage1518.pieces⟩,Stage1518.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1518 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4021 (ordinaryHeadBands% 4021,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1516 Rebate800OrdinaryScanReads1514To1516.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1516<headSlot k) (high : headSlot k≤1518) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1517 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1518 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1517=4021 by decide +kernel] at lower
  rw [show firstHeadScore 1518=4025 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4021≤k := lower.trans starts
  have beforeEnd : k<4033 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1516 1518
    Rebate800OrdinaryScanReads1514To1516.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1516To1518

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1518To1520

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1519

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15859,.truncation 4⟩, ⟨23451,.truncation 2⟩, ⟨23919,.fallback⟩, ⟨29909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19892,.truncation 3⟩, ⟨26680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15858,.truncation 4⟩, ⟨22269,.truncation 2⟩, ⟨23451,.neighbor⟩, ⟨23920,.truncation 2⟩, ⟨30709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18659,.truncation 3⟩, ⟨19892,.neighbor⟩, ⟨26294,.truncation 1⟩, ⟨26680,.neighbor⟩, ⟨27480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15857,.truncation 4⟩, ⟨22269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18643,.truncation 3⟩, ⟨19892,.neighbor⟩, ⟨26294,.truncation 1⟩, ⟨27480,.neighbor⟩, ⟨27945,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18484,.truncation 3⟩, ⟨18491,.neighbor⟩, ⟨18494,.truncation 3⟩, ⟨19892,.neighbor⟩, ⟨26294,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23451,23919)]
  | _, _ => []

end Stage1519

namespace Stage1520

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15843,.truncation 4⟩, ⟨23439,.truncation 2⟩, ⟨23911,.fallback⟩, ⟨29905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19878,.truncation 3⟩, ⟨26672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15842,.truncation 4⟩, ⟨22257,.truncation 2⟩, ⟨23439,.neighbor⟩, ⟨23911,.truncation 2⟩, ⟨30705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18644,.truncation 3⟩, ⟨19878,.neighbor⟩, ⟨26286,.truncation 1⟩, ⟨26672,.neighbor⟩, ⟨27472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15840,.truncation 4⟩, ⟨22257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18627,.truncation 3⟩, ⟨19878,.neighbor⟩, ⟨26286,.truncation 1⟩, ⟨27472,.neighbor⟩, ⟨27941,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18468,.truncation 3⟩, ⟨18471,.neighbor⟩, ⟨18474,.truncation 3⟩, ⟨19878,.neighbor⟩, ⟨26286,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23439,23911)]
  | _, _ => []

end Stage1520

private def plans : List QuadraticPlan := [⟨⟨Stage1519.overrides,Stage1519.pieces⟩,Stage1519.quadraticRuns⟩, ⟨⟨Stage1520.overrides,Stage1520.pieces⟩,Stage1520.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1520 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4029 (ordinaryHeadBands% 4029,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1518 Rebate800OrdinaryScanReads1516To1518.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1518<headSlot k) (high : headSlot k≤1520) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1519 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1520 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1519=4029 by decide +kernel] at lower
  rw [show firstHeadScore 1520=4033 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4029≤k := lower.trans starts
  have beforeEnd : k<4041 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1518 1520
    Rebate800OrdinaryScanReads1516To1518.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1518To1520

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1520To1522

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1521

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15825,.truncation 4⟩, ⟨23427,.truncation 2⟩, ⟨23899,.fallback⟩, ⟨29901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19864,.truncation 3⟩, ⟨26664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15825,.truncation 4⟩, ⟨22245,.truncation 2⟩, ⟨23427,.neighbor⟩, ⟨23900,.truncation 2⟩, ⟨30701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18630,.truncation 3⟩, ⟨18640,.neighbor⟩, ⟨18641,.truncation 3⟩, ⟨19864,.neighbor⟩, ⟨26278,.truncation 1⟩, ⟨26664,.neighbor⟩, ⟨27464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15824,.truncation 4⟩, ⟨22245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18612,.truncation 3⟩, ⟨18614,.neighbor⟩, ⟨18615,.truncation 3⟩, ⟨19864,.neighbor⟩, ⟨26278,.truncation 1⟩, ⟨27464,.neighbor⟩, ⟨27936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18454,.truncation 3⟩, ⟨18455,.neighbor⟩, ⟨18456,.truncation 3⟩, ⟨18457,.neighbor⟩, ⟨18466,.truncation 3⟩, ⟨19864,.neighbor⟩, ⟨26278,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23427,23899)]
  | _, _ => []

end Stage1521

namespace Stage1522

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15807,.truncation 4⟩, ⟨23415,.truncation 2⟩, ⟨23891,.fallback⟩, ⟨29897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19852,.truncation 3⟩, ⟨26656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15806,.truncation 4⟩, ⟨22233,.truncation 2⟩, ⟨23415,.neighbor⟩, ⟨23892,.truncation 2⟩, ⟨30697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18615,.truncation 3⟩, ⟨18616,.neighbor⟩, ⟨18624,.truncation 3⟩, ⟨19852,.neighbor⟩, ⟨26270,.truncation 1⟩, ⟨26656,.neighbor⟩, ⟨27456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15805,.truncation 4⟩, ⟨22233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18599,.truncation 3⟩, ⟨18601,.neighbor⟩, ⟨18603,.truncation 3⟩, ⟨18607,.neighbor⟩, ⟨18608,.truncation 3⟩, ⟨19852,.neighbor⟩, ⟨26270,.truncation 1⟩, ⟨27456,.neighbor⟩, ⟨27929,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18439,.truncation 3⟩, ⟨18440,.neighbor⟩, ⟨18445,.truncation 3⟩, ⟨18447,.neighbor⟩, ⟨18448,.truncation 3⟩, ⟨18449,.neighbor⟩, ⟨18450,.truncation 3⟩, ⟨19852,.neighbor⟩, ⟨26270,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23415,23891)]
  | _, _ => []

end Stage1522

private def plans : List QuadraticPlan := [⟨⟨Stage1521.overrides,Stage1521.pieces⟩,Stage1521.quadraticRuns⟩, ⟨⟨Stage1522.overrides,Stage1522.pieces⟩,Stage1522.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1522 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4037 (ordinaryHeadBands% 4037,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1520 Rebate800OrdinaryScanReads1518To1520.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1520<headSlot k) (high : headSlot k≤1522) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1521 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1522 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1521=4037 by decide +kernel] at lower
  rw [show firstHeadScore 1522=4041 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4037≤k := lower.trans starts
  have beforeEnd : k<4049 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1520 1522
    Rebate800OrdinaryScanReads1518To1520.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1520To1522

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1522To1524

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1523

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15791,.truncation 4⟩, ⟨23403,.truncation 2⟩, ⟨23883,.fallback⟩, ⟨29893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19838,.truncation 3⟩, ⟨26648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15789,.truncation 4⟩, ⟨22221,.truncation 2⟩, ⟨23403,.neighbor⟩, ⟨23883,.truncation 2⟩, ⟨30693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18610,.truncation 3⟩, ⟨19838,.neighbor⟩, ⟨26262,.truncation 1⟩, ⟨26648,.neighbor⟩, ⟨27448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15788,.truncation 4⟩, ⟨22221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18589,.truncation 3⟩, ⟨18590,.neighbor⟩, ⟨18591,.truncation 3⟩, ⟨18592,.neighbor⟩, ⟨18594,.truncation 3⟩, ⟨19838,.neighbor⟩, ⟨26262,.truncation 1⟩, ⟨27448,.neighbor⟩, ⟨27925,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18434,.truncation 3⟩, ⟨19838,.neighbor⟩, ⟨26262,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23403,23883)]
  | _, _ => []

end Stage1523

namespace Stage1524

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15773,.truncation 4⟩, ⟨23391,.truncation 2⟩, ⟨23871,.fallback⟩, ⟨29889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19824,.truncation 3⟩, ⟨26640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15773,.truncation 4⟩, ⟨22209,.truncation 2⟩, ⟨23391,.neighbor⟩, ⟨23872,.truncation 2⟩, ⟨30689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18594,.truncation 3⟩, ⟨19824,.neighbor⟩, ⟨26254,.truncation 1⟩, ⟨26640,.neighbor⟩, ⟨27440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15772,.truncation 4⟩, ⟨22209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18578,.truncation 3⟩, ⟨19824,.neighbor⟩, ⟨26254,.truncation 1⟩, ⟨27440,.neighbor⟩, ⟨27920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18418,.truncation 3⟩, ⟨19824,.neighbor⟩, ⟨26254,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23391,23871)]
  | _, _ => []

end Stage1524

private def plans : List QuadraticPlan := [⟨⟨Stage1523.overrides,Stage1523.pieces⟩,Stage1523.quadraticRuns⟩, ⟨⟨Stage1524.overrides,Stage1524.pieces⟩,Stage1524.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1524 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4045 (ordinaryHeadBands% 4045,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1522 Rebate800OrdinaryScanReads1520To1522.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1522<headSlot k) (high : headSlot k≤1524) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1523 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1524 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1523=4045 by decide +kernel] at lower
  rw [show firstHeadScore 1524=4049 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4045≤k := lower.trans starts
  have beforeEnd : k<4057 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1522 1524
    Rebate800OrdinaryScanReads1520To1522.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1522To1524

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1524To1526

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1525

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15755,.truncation 4⟩, ⟨23379,.truncation 2⟩, ⟨23863,.fallback⟩, ⟨29885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19812,.truncation 3⟩, ⟨26632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15754,.truncation 4⟩, ⟨22197,.truncation 2⟩, ⟨23379,.neighbor⟩, ⟨23864,.truncation 2⟩, ⟨30685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18579,.truncation 3⟩, ⟨19812,.neighbor⟩, ⟨26246,.truncation 1⟩, ⟨26632,.neighbor⟩, ⟨27432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15753,.truncation 4⟩, ⟨22197,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18563,.truncation 3⟩, ⟨19812,.neighbor⟩, ⟨26246,.truncation 1⟩, ⟨27432,.neighbor⟩, ⟨27913,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22197,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18402,.truncation 3⟩, ⟨19812,.neighbor⟩, ⟨26246,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23379,23863)]
  | _, _ => []

end Stage1525

namespace Stage1526

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15739,.truncation 4⟩, ⟨23367,.truncation 2⟩, ⟨23855,.fallback⟩, ⟨29881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19798,.truncation 3⟩, ⟨26624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15737,.truncation 4⟩, ⟨22185,.truncation 2⟩, ⟨23367,.neighbor⟩, ⟨23855,.truncation 2⟩, ⟨30681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18563,.truncation 3⟩, ⟨19798,.neighbor⟩, ⟨26238,.truncation 1⟩, ⟨26624,.neighbor⟩, ⟨27424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15736,.truncation 4⟩, ⟨22185,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18547,.truncation 3⟩, ⟨19798,.neighbor⟩, ⟨26238,.truncation 1⟩, ⟨27424,.neighbor⟩, ⟨27909,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22185,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18387,.truncation 3⟩, ⟨19798,.neighbor⟩, ⟨26238,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23367,23855)]
  | _, _ => []

end Stage1526

private def plans : List QuadraticPlan := [⟨⟨Stage1525.overrides,Stage1525.pieces⟩,Stage1525.quadraticRuns⟩, ⟨⟨Stage1526.overrides,Stage1526.pieces⟩,Stage1526.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1526 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4053 (ordinaryHeadBands% 4053,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1524 Rebate800OrdinaryScanReads1522To1524.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1524<headSlot k) (high : headSlot k≤1526) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1525 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1526 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1525=4053 by decide +kernel] at lower
  rw [show firstHeadScore 1526=4057 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4053≤k := lower.trans starts
  have beforeEnd : k<4065 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1524 1526
    Rebate800OrdinaryScanReads1522To1524.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1524To1526

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1526To1528

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1527

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15721,.truncation 4⟩, ⟨23355,.truncation 2⟩, ⟨23843,.fallback⟩, ⟨29877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19784,.truncation 3⟩, ⟨26616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15721,.truncation 4⟩, ⟨22174,.truncation 2⟩, ⟨23355,.neighbor⟩, ⟨23844,.truncation 2⟩, ⟨30677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18547,.truncation 3⟩, ⟨19784,.neighbor⟩, ⟨26230,.truncation 1⟩, ⟨26616,.neighbor⟩, ⟨27416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15720,.truncation 4⟩, ⟨22174,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18531,.truncation 3⟩, ⟨19784,.neighbor⟩, ⟨26230,.truncation 1⟩, ⟨27416,.neighbor⟩, ⟨27904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22173,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18371,.truncation 3⟩, ⟨19784,.neighbor⟩, ⟨26230,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23355,23843)]
  | _, _ => []

end Stage1527

namespace Stage1528

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15703,.truncation 4⟩, ⟨23343,.truncation 2⟩, ⟨23835,.fallback⟩, ⟨29873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19772,.truncation 3⟩, ⟨26608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15702,.truncation 4⟩, ⟨22162,.truncation 2⟩, ⟨23343,.neighbor⟩, ⟨23836,.truncation 2⟩, ⟨30673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18533,.truncation 3⟩, ⟨19772,.neighbor⟩, ⟨26222,.truncation 1⟩, ⟨26608,.neighbor⟩, ⟨27408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15701,.truncation 4⟩, ⟨22162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18515,.truncation 3⟩, ⟨19772,.neighbor⟩, ⟨26222,.truncation 1⟩, ⟨27408,.neighbor⟩, ⟨27897,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22162,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18355,.truncation 3⟩, ⟨19772,.neighbor⟩, ⟨26222,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23343,23835)]
  | _, _ => []

end Stage1528

private def plans : List QuadraticPlan := [⟨⟨Stage1527.overrides,Stage1527.pieces⟩,Stage1527.quadraticRuns⟩, ⟨⟨Stage1528.overrides,Stage1528.pieces⟩,Stage1528.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1528 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4061 (ordinaryHeadBands% 4061,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1526 Rebate800OrdinaryScanReads1524To1526.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1526<headSlot k) (high : headSlot k≤1528) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1527 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1528 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1527=4061 by decide +kernel] at lower
  rw [show firstHeadScore 1528=4065 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4061≤k := lower.trans starts
  have beforeEnd : k<4073 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1526 1528
    Rebate800OrdinaryScanReads1524To1526.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1526To1528

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1528To1530

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1529

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15687,.truncation 4⟩, ⟨23331,.truncation 2⟩, ⟨23827,.fallback⟩, ⟨29869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19758,.truncation 3⟩, ⟨26600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15685,.truncation 4⟩, ⟨22150,.truncation 2⟩, ⟨23331,.neighbor⟩, ⟨23827,.truncation 2⟩, ⟨30669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18519,.truncation 3⟩, ⟨18520,.neighbor⟩, ⟨18525,.truncation 3⟩, ⟨18527,.neighbor⟩, ⟨18529,.truncation 3⟩, ⟨19758,.neighbor⟩, ⟨26215,.truncation 1⟩, ⟨26600,.neighbor⟩, ⟨27400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15684,.truncation 4⟩, ⟨22150,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18500,.truncation 3⟩, ⟨19758,.neighbor⟩, ⟨26215,.truncation 1⟩, ⟨27400,.neighbor⟩, ⟨27893,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22150,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18340,.truncation 3⟩, ⟨19758,.neighbor⟩, ⟨26215,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23331,23827)]
  | _, _ => []

end Stage1529

namespace Stage1530

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15669,.truncation 4⟩, ⟨23319,.truncation 2⟩, ⟨23815,.fallback⟩, ⟨29865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19744,.truncation 3⟩, ⟨26592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15669,.truncation 4⟩, ⟨22138,.truncation 2⟩, ⟨23319,.neighbor⟩, ⟨23816,.truncation 2⟩, ⟨30665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18512,.truncation 3⟩, ⟨19744,.neighbor⟩, ⟨26207,.truncation 1⟩, ⟨26592,.neighbor⟩, ⟨27392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15668,.truncation 4⟩, ⟨22138,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18494,.truncation 3⟩, ⟨18495,.neighbor⟩, ⟨18496,.truncation 3⟩, ⟨19744,.neighbor⟩, ⟨26207,.truncation 1⟩, ⟨27392,.neighbor⟩, ⟨27888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22138,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18323,.truncation 3⟩, ⟨19744,.neighbor⟩, ⟨26207,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23319,23815)]
  | _, _ => []

end Stage1530

private def plans : List QuadraticPlan := [⟨⟨Stage1529.overrides,Stage1529.pieces⟩,Stage1529.quadraticRuns⟩, ⟨⟨Stage1530.overrides,Stage1530.pieces⟩,Stage1530.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1530 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4069 (ordinaryHeadBands% 4069,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1528 Rebate800OrdinaryScanReads1526To1528.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1528<headSlot k) (high : headSlot k≤1530) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1529 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1530 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1529=4069 by decide +kernel] at lower
  rw [show firstHeadScore 1530=4073 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4069≤k := lower.trans starts
  have beforeEnd : k<4081 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1528 1530
    Rebate800OrdinaryScanReads1526To1528.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1528To1530

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1530To1532

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1531

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15651,.truncation 4⟩, ⟨23307,.truncation 2⟩, ⟨23807,.fallback⟩, ⟨29861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19732,.truncation 3⟩, ⟨26584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15650,.truncation 4⟩, ⟨22126,.truncation 2⟩, ⟨23307,.neighbor⟩, ⟨23808,.truncation 2⟩, ⟨30661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18498,.truncation 3⟩, ⟨19732,.neighbor⟩, ⟨26199,.truncation 1⟩, ⟨26584,.neighbor⟩, ⟨27384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15649,.truncation 4⟩, ⟨22126,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18482,.truncation 3⟩, ⟨19732,.neighbor⟩, ⟨26199,.truncation 1⟩, ⟨27384,.neighbor⟩, ⟨27881,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22126,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18307,.truncation 3⟩, ⟨19732,.neighbor⟩, ⟨26199,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23307,23807)]
  | _, _ => []

end Stage1531

namespace Stage1532

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15635,.truncation 4⟩, ⟨23295,.truncation 2⟩, ⟨23799,.fallback⟩, ⟨29857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19718,.truncation 3⟩, ⟨26576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15633,.truncation 4⟩, ⟨22114,.truncation 2⟩, ⟨23295,.neighbor⟩, ⟨23799,.truncation 2⟩, ⟨30657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18483,.truncation 3⟩, ⟨19718,.neighbor⟩, ⟨26191,.truncation 1⟩, ⟨26576,.neighbor⟩, ⟨27376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15632,.truncation 4⟩, ⟨22114,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18466,.truncation 3⟩, ⟨19718,.neighbor⟩, ⟨26191,.truncation 1⟩, ⟨27376,.neighbor⟩, ⟨27877,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22114,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18292,.truncation 3⟩, ⟨18295,.neighbor⟩, ⟨18296,.truncation 3⟩, ⟨19718,.neighbor⟩, ⟨26191,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23295,23799)]
  | _, _ => []

end Stage1532

private def plans : List QuadraticPlan := [⟨⟨Stage1531.overrides,Stage1531.pieces⟩,Stage1531.quadraticRuns⟩, ⟨⟨Stage1532.overrides,Stage1532.pieces⟩,Stage1532.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1532 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4077 (ordinaryHeadBands% 4077,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1530 Rebate800OrdinaryScanReads1528To1530.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1530<headSlot k) (high : headSlot k≤1532) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1531 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1532 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1531=4077 by decide +kernel] at lower
  rw [show firstHeadScore 1532=4081 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4077≤k := lower.trans starts
  have beforeEnd : k<4089 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1530 1532
    Rebate800OrdinaryScanReads1528To1530.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1530To1532

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1532To1534

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1533

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15617,.truncation 4⟩, ⟨23283,.truncation 2⟩, ⟨23787,.fallback⟩, ⟨29853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19704,.truncation 3⟩, ⟨26568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15617,.truncation 4⟩, ⟨22102,.truncation 2⟩, ⟨23283,.neighbor⟩, ⟨23788,.truncation 2⟩, ⟨30653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18467,.truncation 3⟩, ⟨19704,.neighbor⟩, ⟨26183,.truncation 1⟩, ⟨26568,.neighbor⟩, ⟨27368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15616,.truncation 4⟩, ⟨22102,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18451,.truncation 3⟩, ⟨19704,.neighbor⟩, ⟨26183,.truncation 1⟩, ⟨27368,.neighbor⟩, ⟨27872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22102,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18276,.truncation 3⟩, ⟨18286,.neighbor⟩, ⟨18287,.truncation 3⟩, ⟨19704,.neighbor⟩, ⟨26183,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23283,23787)]
  | _, _ => []

end Stage1533

namespace Stage1534

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15599,.truncation 4⟩, ⟨23271,.truncation 2⟩, ⟨23779,.fallback⟩, ⟨29849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19692,.truncation 3⟩, ⟨26560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15598,.truncation 4⟩, ⟨22090,.truncation 2⟩, ⟨23271,.neighbor⟩, ⟨23780,.truncation 2⟩, ⟨30649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18452,.truncation 3⟩, ⟨18460,.neighbor⟩, ⟨18461,.truncation 3⟩, ⟨18462,.neighbor⟩, ⟨18463,.truncation 3⟩, ⟨19692,.neighbor⟩, ⟨26175,.truncation 1⟩, ⟨26560,.neighbor⟩, ⟨27360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15597,.truncation 4⟩, ⟨22090,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18435,.truncation 3⟩, ⟨19692,.neighbor⟩, ⟨26175,.truncation 1⟩, ⟨27360,.neighbor⟩, ⟨27865,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22090,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18273,.truncation 3⟩, ⟨19692,.neighbor⟩, ⟨26175,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23271,23779)]
  | _, _ => []

end Stage1534

private def plans : List QuadraticPlan := [⟨⟨Stage1533.overrides,Stage1533.pieces⟩,Stage1533.quadraticRuns⟩, ⟨⟨Stage1534.overrides,Stage1534.pieces⟩,Stage1534.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1534 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4085 (ordinaryHeadBands% 4085,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1532 Rebate800OrdinaryScanReads1530To1532.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1532<headSlot k) (high : headSlot k≤1534) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1533 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1534 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1533=4085 by decide +kernel] at lower
  rw [show firstHeadScore 1534=4089 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4085≤k := lower.trans starts
  have beforeEnd : k<4097 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1532 1534
    Rebate800OrdinaryScanReads1530To1532.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1532To1534

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1534To1536

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1535

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15583,.truncation 4⟩, ⟨23259,.truncation 2⟩, ⟨23771,.fallback⟩, ⟨29845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19678,.truncation 3⟩, ⟨26552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15581,.truncation 4⟩, ⟨22078,.truncation 2⟩, ⟨23259,.neighbor⟩, ⟨23771,.truncation 2⟩, ⟨30645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18436,.truncation 3⟩, ⟨18437,.neighbor⟩, ⟨18439,.truncation 3⟩, ⟨18444,.neighbor⟩, ⟨18445,.truncation 3⟩, ⟨19678,.neighbor⟩, ⟨26167,.truncation 1⟩, ⟨26552,.neighbor⟩, ⟨27352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15580,.truncation 4⟩, ⟨22078,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18420,.truncation 3⟩, ⟨19678,.neighbor⟩, ⟨26167,.truncation 1⟩, ⟨27352,.neighbor⟩, ⟨27861,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22078,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18258,.truncation 3⟩, ⟨19678,.neighbor⟩, ⟨26167,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23259,23771)]
  | _, _ => []

end Stage1535

namespace Stage1536

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15565,.truncation 4⟩, ⟨23247,.truncation 2⟩, ⟨23759,.fallback⟩, ⟨29841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19664,.truncation 3⟩, ⟨26544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15565,.truncation 4⟩, ⟨22066,.truncation 2⟩, ⟨23247,.neighbor⟩, ⟨23760,.truncation 2⟩, ⟨30641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18428,.truncation 3⟩, ⟨18429,.neighbor⟩, ⟨18432,.truncation 3⟩, ⟨19664,.neighbor⟩, ⟨26159,.truncation 1⟩, ⟨26544,.neighbor⟩, ⟨27344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15564,.truncation 4⟩, ⟨22066,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18404,.truncation 3⟩, ⟨18405,.neighbor⟩, ⟨18407,.truncation 3⟩, ⟨19664,.neighbor⟩, ⟨26159,.truncation 1⟩, ⟨27344,.neighbor⟩, ⟨27856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22066,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18240,.truncation 3⟩, ⟨19664,.neighbor⟩, ⟨26159,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23247,23759)]
  | _, _ => []

end Stage1536

private def plans : List QuadraticPlan := [⟨⟨Stage1535.overrides,Stage1535.pieces⟩,Stage1535.quadraticRuns⟩, ⟨⟨Stage1536.overrides,Stage1536.pieces⟩,Stage1536.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1536 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4093 (ordinaryHeadBands% 4093,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1534 Rebate800OrdinaryScanReads1532To1534.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1534<headSlot k) (high : headSlot k≤1536) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1535 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1536 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1535=4093 by decide +kernel] at lower
  rw [show firstHeadScore 1536=4097 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4093≤k := lower.trans starts
  have beforeEnd : k<4105 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1534 1536
    Rebate800OrdinaryScanReads1532To1534.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1534To1536

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1536To1538

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1537

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15547,.truncation 4⟩, ⟨23235,.truncation 2⟩, ⟨23751,.fallback⟩, ⟨29837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19652,.truncation 3⟩, ⟨26536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15546,.truncation 4⟩, ⟨22054,.truncation 2⟩, ⟨23235,.neighbor⟩, ⟨23752,.truncation 2⟩, ⟨30637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18418,.truncation 3⟩, ⟨19652,.neighbor⟩, ⟨26151,.truncation 1⟩, ⟨26536,.neighbor⟩, ⟨27336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15545,.truncation 4⟩, ⟨22054,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18393,.truncation 3⟩, ⟨18398,.neighbor⟩, ⟨18399,.truncation 3⟩, ⟨19652,.neighbor⟩, ⟨26151,.truncation 1⟩, ⟨27336,.neighbor⟩, ⟨27849,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22054,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18227,.truncation 3⟩, ⟨19652,.neighbor⟩, ⟨26151,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23235,23751)]
  | _, _ => []

end Stage1537

namespace Stage1538

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15531,.truncation 4⟩, ⟨23223,.truncation 2⟩, ⟨23743,.fallback⟩, ⟨29833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19638,.truncation 3⟩, ⟨26528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15529,.truncation 4⟩, ⟨22042,.truncation 2⟩, ⟨23223,.neighbor⟩, ⟨23743,.truncation 2⟩, ⟨30633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18403,.truncation 3⟩, ⟨19638,.neighbor⟩, ⟨26143,.truncation 1⟩, ⟨26528,.neighbor⟩, ⟨27328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15528,.truncation 4⟩, ⟨22042,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18386,.truncation 3⟩, ⟨19638,.neighbor⟩, ⟨26143,.truncation 1⟩, ⟨27328,.neighbor⟩, ⟨27845,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22042,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18211,.truncation 3⟩, ⟨19638,.neighbor⟩, ⟨26143,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23223,23743)]
  | _, _ => []

end Stage1538

private def plans : List QuadraticPlan := [⟨⟨Stage1537.overrides,Stage1537.pieces⟩,Stage1537.quadraticRuns⟩, ⟨⟨Stage1538.overrides,Stage1538.pieces⟩,Stage1538.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1538 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4101 (ordinaryHeadBands% 4101,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1536 Rebate800OrdinaryScanReads1534To1536.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1536<headSlot k) (high : headSlot k≤1538) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1537 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1538 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1537=4101 by decide +kernel] at lower
  rw [show firstHeadScore 1538=4105 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4101≤k := lower.trans starts
  have beforeEnd : k<4113 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1536 1538
    Rebate800OrdinaryScanReads1534To1536.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1536To1538

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1538To1540

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1539

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15513,.truncation 4⟩, ⟨23211,.truncation 2⟩, ⟨23731,.fallback⟩, ⟨29829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19625,.truncation 3⟩, ⟨26520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15513,.truncation 4⟩, ⟨22030,.truncation 2⟩, ⟨23211,.neighbor⟩, ⟨23732,.truncation 2⟩, ⟨30629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18387,.truncation 3⟩, ⟨19625,.neighbor⟩, ⟨26135,.truncation 1⟩, ⟨26520,.neighbor⟩, ⟨27320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15512,.truncation 4⟩, ⟨22030,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18370,.truncation 3⟩, ⟨19625,.neighbor⟩, ⟨26135,.truncation 1⟩, ⟨27320,.neighbor⟩, ⟨27840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22030,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18195,.truncation 3⟩, ⟨19625,.neighbor⟩, ⟨26135,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23211,23731)]
  | _, _ => []

end Stage1539

namespace Stage1540

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15495,.truncation 4⟩, ⟨23199,.truncation 2⟩, ⟨23723,.fallback⟩, ⟨29825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19612,.truncation 3⟩, ⟨26512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15494,.truncation 4⟩, ⟨22018,.truncation 2⟩, ⟨23199,.neighbor⟩, ⟨23724,.truncation 2⟩, ⟨30625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18372,.truncation 3⟩, ⟨19612,.neighbor⟩, ⟨26127,.truncation 1⟩, ⟨26512,.neighbor⟩, ⟨27312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15493,.truncation 4⟩, ⟨22018,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18355,.truncation 3⟩, ⟨19612,.neighbor⟩, ⟨26127,.truncation 1⟩, ⟨27312,.neighbor⟩, ⟨27833,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22018,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18179,.truncation 3⟩, ⟨19612,.neighbor⟩, ⟨26127,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23199,23723)]
  | _, _ => []

end Stage1540

private def plans : List QuadraticPlan := [⟨⟨Stage1539.overrides,Stage1539.pieces⟩,Stage1539.quadraticRuns⟩, ⟨⟨Stage1540.overrides,Stage1540.pieces⟩,Stage1540.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1540 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4109 (ordinaryHeadBands% 4109,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1538 Rebate800OrdinaryScanReads1536To1538.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1538<headSlot k) (high : headSlot k≤1540) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1539 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1540 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1539=4109 by decide +kernel] at lower
  rw [show firstHeadScore 1540=4113 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4109≤k := lower.trans starts
  have beforeEnd : k<4121 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1538 1540
    Rebate800OrdinaryScanReads1536To1538.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1538To1540

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1540To1542

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1541

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15479,.truncation 4⟩, ⟨23187,.truncation 2⟩, ⟨23715,.fallback⟩, ⟨29821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19598,.truncation 3⟩, ⟨26504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15477,.truncation 4⟩, ⟨22006,.truncation 2⟩, ⟨23187,.neighbor⟩, ⟨23715,.truncation 2⟩, ⟨30621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18357,.truncation 3⟩, ⟨19598,.neighbor⟩, ⟨26119,.truncation 1⟩, ⟨26504,.neighbor⟩, ⟨27304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15476,.truncation 4⟩, ⟨22006,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18339,.truncation 3⟩, ⟨19598,.neighbor⟩, ⟨26119,.truncation 1⟩, ⟨27304,.neighbor⟩, ⟨27829,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22006,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18163,.truncation 3⟩, ⟨19598,.neighbor⟩, ⟨26119,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23187,23715)]
  | _, _ => []

end Stage1541

namespace Stage1542

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15461,.truncation 4⟩, ⟨23175,.truncation 2⟩, ⟨23704,.fallback⟩, ⟨29817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19585,.truncation 3⟩, ⟨26496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15461,.truncation 4⟩, ⟨21994,.truncation 2⟩, ⟨23175,.neighbor⟩, ⟨23704,.truncation 2⟩, ⟨30617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18345,.truncation 3⟩, ⟨18347,.neighbor⟩, ⟨18349,.truncation 3⟩, ⟨18352,.neighbor⟩, ⟨18354,.truncation 3⟩, ⟨19585,.neighbor⟩, ⟨26111,.truncation 1⟩, ⟨26496,.neighbor⟩, ⟨27296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15460,.truncation 4⟩, ⟨21994,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18323,.truncation 3⟩, ⟨19585,.neighbor⟩, ⟨26111,.truncation 1⟩, ⟨27296,.neighbor⟩, ⟨27824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21994,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18147,.truncation 3⟩, ⟨19585,.neighbor⟩, ⟨26111,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23175,23704)]
  | _, _ => []

end Stage1542

private def plans : List QuadraticPlan := [⟨⟨Stage1541.overrides,Stage1541.pieces⟩,Stage1541.quadraticRuns⟩, ⟨⟨Stage1542.overrides,Stage1542.pieces⟩,Stage1542.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1542 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4117 (ordinaryHeadBands% 4117,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1540 Rebate800OrdinaryScanReads1538To1540.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1540<headSlot k) (high : headSlot k≤1542) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1541 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1542 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1541=4117 by decide +kernel] at lower
  rw [show firstHeadScore 1542=4121 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4117≤k := lower.trans starts
  have beforeEnd : k<4129 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1540 1542
    Rebate800OrdinaryScanReads1538To1540.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1540To1542

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1542To1544

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1543

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15443,.truncation 4⟩, ⟨23163,.truncation 2⟩, ⟨23695,.fallback⟩, ⟨29813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19572,.truncation 3⟩, ⟨26488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15442,.truncation 4⟩, ⟨21982,.truncation 2⟩, ⟨23163,.neighbor⟩, ⟨23696,.truncation 2⟩, ⟨30613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18333,.truncation 3⟩, ⟨18334,.neighbor⟩, ⟨18338,.truncation 3⟩, ⟨19572,.neighbor⟩, ⟨26103,.truncation 1⟩, ⟨26488,.neighbor⟩, ⟨27288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15441,.truncation 4⟩, ⟨21982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18308,.truncation 3⟩, ⟨18312,.neighbor⟩, ⟨18314,.truncation 3⟩, ⟨19572,.neighbor⟩, ⟨26103,.truncation 1⟩, ⟨27288,.neighbor⟩, ⟨27818,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18132,.truncation 3⟩, ⟨19572,.neighbor⟩, ⟨26103,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23163,23695)]
  | _, _ => []

end Stage1543

namespace Stage1544

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15427,.truncation 4⟩, ⟨23151,.truncation 2⟩, ⟨23687,.fallback⟩, ⟨29809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19558,.truncation 3⟩, ⟨26480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15425,.truncation 4⟩, ⟨21970,.truncation 2⟩, ⟨23151,.neighbor⟩, ⟨23687,.truncation 2⟩, ⟨30609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18323,.truncation 3⟩, ⟨19558,.neighbor⟩, ⟨26095,.truncation 1⟩, ⟨26480,.neighbor⟩, ⟨27280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15424,.truncation 4⟩, ⟨21970,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18293,.truncation 3⟩, ⟨18295,.neighbor⟩, ⟨18297,.truncation 3⟩, ⟨18299,.neighbor⟩, ⟨18301,.truncation 3⟩, ⟨18302,.neighbor⟩, ⟨18303,.truncation 3⟩, ⟨19558,.neighbor⟩, ⟨26095,.truncation 1⟩, ⟨27280,.neighbor⟩, ⟨27813,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21970,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18116,.truncation 3⟩, ⟨18117,.neighbor⟩, ⟨18118,.truncation 3⟩, ⟨18128,.neighbor⟩, ⟨18129,.truncation 3⟩, ⟨19558,.neighbor⟩, ⟨26095,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23151,23687)]
  | _, _ => []

end Stage1544

private def plans : List QuadraticPlan := [⟨⟨Stage1543.overrides,Stage1543.pieces⟩,Stage1543.quadraticRuns⟩, ⟨⟨Stage1544.overrides,Stage1544.pieces⟩,Stage1544.quadraticRuns⟩]

def packed := Rebate800OrdinaryBoundary1544.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4125 (ordinaryHeadBands% 4125,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1542 Rebate800OrdinaryScanReads1540To1542.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1542<headSlot k) (high : headSlot k≤1544) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1543 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1544 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1543=4125 by decide +kernel] at lower
  rw [show firstHeadScore 1544=4129 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4125≤k := lower.trans starts
  have beforeEnd : k<4137 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1542 1544
    Rebate800OrdinaryScanReads1540To1542.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1542To1544

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1512To1544

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1512 1544 Rebate800OrdinaryBoundary1512.packed Rebate800OrdinaryBoundary1544.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1512To1514.block).append Rebate800OrdinaryScanReads1514To1516.block).append Rebate800OrdinaryScanReads1516To1518.block).append Rebate800OrdinaryScanReads1518To1520.block).append Rebate800OrdinaryScanReads1520To1522.block).append Rebate800OrdinaryScanReads1522To1524.block).append Rebate800OrdinaryScanReads1524To1526.block).append Rebate800OrdinaryScanReads1526To1528.block).append Rebate800OrdinaryScanReads1528To1530.block).append Rebate800OrdinaryScanReads1530To1532.block).append Rebate800OrdinaryScanReads1532To1534.block).append Rebate800OrdinaryScanReads1534To1536.block).append Rebate800OrdinaryScanReads1536To1538.block).append Rebate800OrdinaryScanReads1538To1540.block).append Rebate800OrdinaryScanReads1540To1542.block).append Rebate800OrdinaryScanReads1542To1544.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1512To1544
