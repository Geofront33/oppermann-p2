import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1544
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1576

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1544To1546

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1545

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15409,.truncation 4⟩, ⟨23139,.truncation 2⟩, ⟨23676,.fallback⟩, ⟨29805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19545,.truncation 3⟩, ⟨26472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15409,.truncation 4⟩, ⟨21958,.truncation 2⟩, ⟨23139,.neighbor⟩, ⟨23677,.truncation 2⟩, ⟨30605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18307,.truncation 3⟩, ⟨19545,.neighbor⟩, ⟨26087,.truncation 1⟩, ⟨26472,.neighbor⟩, ⟨27272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15408,.truncation 4⟩, ⟨21958,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18280,.truncation 3⟩, ⟨18281,.neighbor⟩, ⟨18290,.truncation 3⟩, ⟨19545,.neighbor⟩, ⟨26087,.truncation 1⟩, ⟨27272,.neighbor⟩, ⟨27808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21958,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18103,.truncation 3⟩, ⟨18105,.neighbor⟩, ⟨18108,.truncation 3⟩, ⟨18109,.neighbor⟩, ⟨18111,.truncation 3⟩, ⟨19545,.neighbor⟩, ⟨26087,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23139,23676)]
  | _, _ => []

end Stage1545

namespace Stage1546

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15391,.truncation 4⟩, ⟨23127,.truncation 2⟩, ⟨23667,.fallback⟩, ⟨29801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19533,.truncation 3⟩, ⟨26464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15390,.truncation 4⟩, ⟨21946,.truncation 2⟩, ⟨23127,.neighbor⟩, ⟨23668,.truncation 2⟩, ⟨30601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18292,.truncation 3⟩, ⟨19533,.neighbor⟩, ⟨26079,.truncation 1⟩, ⟨26464,.neighbor⟩, ⟨27264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15389,.truncation 4⟩, ⟨21946,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18274,.truncation 3⟩, ⟨19533,.neighbor⟩, ⟨26079,.truncation 1⟩, ⟨27264,.neighbor⟩, ⟨27802,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21946,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18098,.truncation 3⟩, ⟨19533,.neighbor⟩, ⟨26079,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23127,23667)]
  | _, _ => []

end Stage1546

private def plans : List QuadraticPlan := [⟨⟨Stage1545.overrides,Stage1545.pieces⟩,Stage1545.quadraticRuns⟩, ⟨⟨Stage1546.overrides,Stage1546.pieces⟩,Stage1546.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1546 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4133 (ordinaryHeadBands% 4133,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1544 Rebate800OrdinaryBoundary1544.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1544<headSlot k) (high : headSlot k≤1546) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1545 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1546 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1545=4133 by decide +kernel] at lower
  rw [show firstHeadScore 1546=4137 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4133≤k := lower.trans starts
  have beforeEnd : k<4145 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1544 1546
    Rebate800OrdinaryBoundary1544.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1544To1546

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1546To1548

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1547

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15375,.truncation 4⟩, ⟨23115,.truncation 2⟩, ⟨23659,.fallback⟩, ⟨29797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19518,.truncation 3⟩, ⟨26456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15373,.truncation 4⟩, ⟨21934,.truncation 2⟩, ⟨23115,.neighbor⟩, ⟨23659,.truncation 2⟩, ⟨30597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18276,.truncation 3⟩, ⟨19518,.neighbor⟩, ⟨26071,.truncation 1⟩, ⟨26456,.neighbor⟩, ⟨27256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15372,.truncation 4⟩, ⟨21934,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18259,.truncation 3⟩, ⟨19518,.neighbor⟩, ⟨26071,.truncation 1⟩, ⟨27256,.neighbor⟩, ⟨27797,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21934,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18070,.truncation 3⟩, ⟨18071,.neighbor⟩, ⟨18080,.truncation 3⟩, ⟨18081,.neighbor⟩, ⟨18082,.truncation 3⟩, ⟨19518,.neighbor⟩, ⟨26071,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23115,23659)]
  | _, _ => []

end Stage1547

namespace Stage1548

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15357,.truncation 4⟩, ⟨23103,.truncation 2⟩, ⟨23648,.fallback⟩, ⟨29793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19505,.truncation 3⟩, ⟨26448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15357,.truncation 4⟩, ⟨21922,.truncation 2⟩, ⟨23103,.neighbor⟩, ⟨23649,.truncation 2⟩, ⟨30593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18260,.truncation 3⟩, ⟨18261,.neighbor⟩, ⟨18262,.truncation 3⟩, ⟨18263,.neighbor⟩, ⟨18264,.truncation 3⟩, ⟨18271,.neighbor⟩, ⟨18272,.truncation 3⟩, ⟨19505,.neighbor⟩, ⟨26063,.truncation 1⟩, ⟨26448,.neighbor⟩, ⟨27248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15356,.truncation 4⟩, ⟨21922,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18244,.truncation 3⟩, ⟨19505,.neighbor⟩, ⟨26063,.truncation 1⟩, ⟨27248,.neighbor⟩, ⟨27792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21922,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18063,.truncation 3⟩, ⟨18064,.neighbor⟩, ⟨18067,.truncation 3⟩, ⟨19505,.neighbor⟩, ⟨26063,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23103,23648)]
  | _, _ => []

end Stage1548

private def plans : List QuadraticPlan := [⟨⟨Stage1547.overrides,Stage1547.pieces⟩,Stage1547.quadraticRuns⟩, ⟨⟨Stage1548.overrides,Stage1548.pieces⟩,Stage1548.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1548 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4141 (ordinaryHeadBands% 4141,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1546 Rebate800OrdinaryScanReads1544To1546.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1546<headSlot k) (high : headSlot k≤1548) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1547 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1548 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1547=4141 by decide +kernel] at lower
  rw [show firstHeadScore 1548=4145 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4141≤k := lower.trans starts
  have beforeEnd : k<4153 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1546 1548
    Rebate800OrdinaryScanReads1544To1546.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1546To1548

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1548To1550

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1549

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15339,.truncation 4⟩, ⟨23091,.truncation 2⟩, ⟨23640,.fallback⟩, ⟨29789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19493,.truncation 3⟩, ⟨26440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15338,.truncation 4⟩, ⟨21910,.truncation 2⟩, ⟨23091,.neighbor⟩, ⟨23640,.truncation 2⟩, ⟨30589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18255,.truncation 3⟩, ⟨18256,.neighbor⟩, ⟨18258,.truncation 3⟩, ⟨19493,.neighbor⟩, ⟨26055,.truncation 1⟩, ⟨26440,.neighbor⟩, ⟨27240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15337,.truncation 4⟩, ⟨21910,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18229,.truncation 3⟩, ⟨19493,.neighbor⟩, ⟨26055,.truncation 1⟩, ⟨27240,.neighbor⟩, ⟨27786,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21910,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18052,.truncation 3⟩, ⟨19493,.neighbor⟩, ⟨26055,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23091,23640)]
  | _, _ => []

end Stage1549

namespace Stage1550

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15323,.truncation 4⟩, ⟨23079,.truncation 2⟩, ⟨23631,.fallback⟩, ⟨29785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19478,.truncation 3⟩, ⟨26432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15322,.truncation 4⟩, ⟨21898,.truncation 2⟩, ⟨23079,.neighbor⟩, ⟨23631,.truncation 2⟩, ⟨30585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18240,.truncation 3⟩, ⟨19478,.neighbor⟩, ⟨26047,.truncation 1⟩, ⟨26432,.neighbor⟩, ⟨27232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15320,.truncation 4⟩, ⟨21898,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18211,.truncation 3⟩, ⟨19478,.neighbor⟩, ⟨26047,.truncation 1⟩, ⟨27232,.neighbor⟩, ⟨27782,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21898,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18035,.truncation 3⟩, ⟨19478,.neighbor⟩, ⟨26047,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23079,23631)]
  | _, _ => []

end Stage1550

private def plans : List QuadraticPlan := [⟨⟨Stage1549.overrides,Stage1549.pieces⟩,Stage1549.quadraticRuns⟩, ⟨⟨Stage1550.overrides,Stage1550.pieces⟩,Stage1550.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1550 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4149 (ordinaryHeadBands% 4149,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1548 Rebate800OrdinaryScanReads1546To1548.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1548<headSlot k) (high : headSlot k≤1550) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1549 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1550 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1549=4149 by decide +kernel] at lower
  rw [show firstHeadScore 1550=4153 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4149≤k := lower.trans starts
  have beforeEnd : k<4161 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1548 1550
    Rebate800OrdinaryScanReads1546To1548.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1548To1550

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1550To1552

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1551

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15305,.truncation 4⟩, ⟨23067,.truncation 2⟩, ⟨23620,.fallback⟩, ⟨29781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19465,.truncation 3⟩, ⟨26424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15305,.truncation 4⟩, ⟨21886,.truncation 2⟩, ⟨23067,.neighbor⟩, ⟨23621,.truncation 2⟩, ⟨30581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18227,.truncation 3⟩, ⟨19465,.neighbor⟩, ⟨26039,.truncation 1⟩, ⟨26424,.neighbor⟩, ⟨27224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15304,.truncation 4⟩, ⟨21886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18203,.truncation 3⟩, ⟨18204,.neighbor⟩, ⟨18205,.truncation 3⟩, ⟨18207,.neighbor⟩, ⟨18208,.truncation 3⟩, ⟨19465,.neighbor⟩, ⟨26039,.truncation 1⟩, ⟨27224,.neighbor⟩, ⟨27776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21886,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18019,.truncation 3⟩, ⟨19465,.neighbor⟩, ⟨26039,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23067,23620)]
  | _, _ => []

end Stage1551

namespace Stage1552

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15287,.truncation 4⟩, ⟨23055,.truncation 2⟩, ⟨23612,.fallback⟩, ⟨29777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19453,.truncation 3⟩, ⟨26416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15286,.truncation 4⟩, ⟨21874,.truncation 2⟩, ⟨23055,.neighbor⟩, ⟨23613,.truncation 2⟩, ⟨30577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18211,.truncation 3⟩, ⟨19453,.neighbor⟩, ⟨26031,.truncation 1⟩, ⟨26416,.neighbor⟩, ⟨27216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15285,.truncation 4⟩, ⟨21874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18194,.truncation 3⟩, ⟨19453,.neighbor⟩, ⟨26031,.truncation 1⟩, ⟨27216,.neighbor⟩, ⟨27770,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21874,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18003,.truncation 3⟩, ⟨19453,.neighbor⟩, ⟨26031,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23055,23612)]
  | _, _ => []

end Stage1552

private def plans : List QuadraticPlan := [⟨⟨Stage1551.overrides,Stage1551.pieces⟩,Stage1551.quadraticRuns⟩, ⟨⟨Stage1552.overrides,Stage1552.pieces⟩,Stage1552.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1552 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4157 (ordinaryHeadBands% 4157,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1550 Rebate800OrdinaryScanReads1548To1550.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1550<headSlot k) (high : headSlot k≤1552) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1551 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1552 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1551=4157 by decide +kernel] at lower
  rw [show firstHeadScore 1552=4161 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4157≤k := lower.trans starts
  have beforeEnd : k<4169 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1550 1552
    Rebate800OrdinaryScanReads1548To1550.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1550To1552

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1552To1554

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1553

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15271,.truncation 4⟩, ⟨23043,.truncation 2⟩, ⟨23603,.fallback⟩, ⟨29773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19438,.truncation 3⟩, ⟨26408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15270,.truncation 4⟩, ⟨21862,.truncation 2⟩, ⟨23043,.neighbor⟩, ⟨23603,.truncation 2⟩, ⟨30573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18196,.truncation 3⟩, ⟨19438,.neighbor⟩, ⟨26023,.truncation 1⟩, ⟨26408,.neighbor⟩, ⟨27208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15268,.truncation 4⟩, ⟨21862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18178,.truncation 3⟩, ⟨19438,.neighbor⟩, ⟨26023,.truncation 1⟩, ⟨27208,.neighbor⟩, ⟨27766,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21862,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17988,.truncation 3⟩, ⟨19438,.neighbor⟩, ⟨26023,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23043,23603)]
  | _, _ => []

end Stage1553

namespace Stage1554

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15253,.truncation 4⟩, ⟨23031,.truncation 2⟩, ⟨23592,.fallback⟩, ⟨29769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19425,.truncation 3⟩, ⟨26400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15253,.truncation 4⟩, ⟨21850,.truncation 2⟩, ⟨23031,.neighbor⟩, ⟨23593,.truncation 2⟩, ⟨30569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18180,.truncation 3⟩, ⟨18185,.neighbor⟩, ⟨18186,.truncation 3⟩, ⟨19425,.neighbor⟩, ⟨26015,.truncation 1⟩, ⟨26400,.neighbor⟩, ⟨27200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15252,.truncation 4⟩, ⟨21850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18163,.truncation 3⟩, ⟨19425,.neighbor⟩, ⟨26015,.truncation 1⟩, ⟨27200,.neighbor⟩, ⟨27760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21850,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17972,.truncation 3⟩, ⟨19425,.neighbor⟩, ⟨26015,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23031,23592)]
  | _, _ => []

end Stage1554

private def plans : List QuadraticPlan := [⟨⟨Stage1553.overrides,Stage1553.pieces⟩,Stage1553.quadraticRuns⟩, ⟨⟨Stage1554.overrides,Stage1554.pieces⟩,Stage1554.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1554 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4165 (ordinaryHeadBands% 4165,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1552 Rebate800OrdinaryScanReads1550To1552.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1552<headSlot k) (high : headSlot k≤1554) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1553 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1554 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1553=4165 by decide +kernel] at lower
  rw [show firstHeadScore 1554=4169 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4165≤k := lower.trans starts
  have beforeEnd : k<4177 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1552 1554
    Rebate800OrdinaryScanReads1550To1552.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1552To1554

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1554To1556

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1555

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15235,.truncation 4⟩, ⟨23019,.truncation 2⟩, ⟨23584,.fallback⟩, ⟨29765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19413,.truncation 3⟩, ⟨26392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15234,.truncation 4⟩, ⟨21838,.truncation 2⟩, ⟨23019,.neighbor⟩, ⟨23585,.truncation 2⟩, ⟨30565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18169,.truncation 3⟩, ⟨18170,.neighbor⟩, ⟨18174,.truncation 3⟩, ⟨19413,.neighbor⟩, ⟨26007,.truncation 1⟩, ⟨26392,.neighbor⟩, ⟨27192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15233,.truncation 4⟩, ⟨21838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18147,.truncation 3⟩, ⟨19413,.neighbor⟩, ⟨26007,.truncation 1⟩, ⟨27192,.neighbor⟩, ⟨27754,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17956,.truncation 3⟩, ⟨19413,.neighbor⟩, ⟨26007,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23019,23584)]
  | _, _ => []

end Stage1555

namespace Stage1556

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15219,.truncation 4⟩, ⟨23007,.truncation 2⟩, ⟨23575,.fallback⟩, ⟨29761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19398,.truncation 3⟩, ⟨26384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15218,.truncation 4⟩, ⟨21826,.truncation 2⟩, ⟨23007,.neighbor⟩, ⟨23575,.truncation 2⟩, ⟨30561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18162,.truncation 3⟩, ⟨19398,.neighbor⟩, ⟨25999,.truncation 1⟩, ⟨26384,.neighbor⟩, ⟨27184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15216,.truncation 4⟩, ⟨21826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18132,.truncation 3⟩, ⟨19398,.neighbor⟩, ⟨25999,.truncation 1⟩, ⟨27184,.neighbor⟩, ⟨27750,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17940,.truncation 3⟩, ⟨17941,.neighbor⟩, ⟨17943,.truncation 3⟩, ⟨19398,.neighbor⟩, ⟨25999,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23007,23575)]
  | _, _ => []

end Stage1556

private def plans : List QuadraticPlan := [⟨⟨Stage1555.overrides,Stage1555.pieces⟩,Stage1555.quadraticRuns⟩, ⟨⟨Stage1556.overrides,Stage1556.pieces⟩,Stage1556.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1556 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4173 (ordinaryHeadBands% 4173,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1554 Rebate800OrdinaryScanReads1552To1554.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1554<headSlot k) (high : headSlot k≤1556) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1555 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1556 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1555=4173 by decide +kernel] at lower
  rw [show firstHeadScore 1556=4177 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4173≤k := lower.trans starts
  have beforeEnd : k<4185 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1554 1556
    Rebate800OrdinaryScanReads1552To1554.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1554To1556

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1556To1558

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1557

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15201,.truncation 4⟩, ⟨22995,.truncation 2⟩, ⟨23564,.fallback⟩, ⟨29757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19385,.truncation 3⟩, ⟨26376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15201,.truncation 4⟩, ⟨21814,.truncation 2⟩, ⟨22995,.neighbor⟩, ⟨23565,.truncation 2⟩, ⟨30557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18147,.truncation 3⟩, ⟨19385,.neighbor⟩, ⟨25991,.truncation 1⟩, ⟨26376,.neighbor⟩, ⟨27176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15200,.truncation 4⟩, ⟨21814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18118,.truncation 3⟩, ⟨18125,.neighbor⟩, ⟨18126,.truncation 3⟩, ⟨18128,.neighbor⟩, ⟨18129,.truncation 3⟩, ⟨19385,.neighbor⟩, ⟨25991,.truncation 1⟩, ⟨27176,.neighbor⟩, ⟨27744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17926,.truncation 3⟩, ⟨17927,.neighbor⟩, ⟨17931,.truncation 3⟩, ⟨19385,.neighbor⟩, ⟨25991,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22995,23564)]
  | _, _ => []

end Stage1557

namespace Stage1558

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15183,.truncation 4⟩, ⟨22983,.truncation 2⟩, ⟨23556,.fallback⟩, ⟨29753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19373,.truncation 3⟩, ⟨26368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15182,.truncation 4⟩, ⟨21802,.truncation 2⟩, ⟨22983,.neighbor⟩, ⟨23557,.truncation 2⟩, ⟨30553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18131,.truncation 3⟩, ⟨19373,.neighbor⟩, ⟨25983,.truncation 1⟩, ⟨26368,.neighbor⟩, ⟨27168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15181,.truncation 4⟩, ⟨21802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18111,.truncation 3⟩, ⟨18113,.neighbor⟩, ⟨18114,.truncation 3⟩, ⟨19373,.neighbor⟩, ⟨25983,.truncation 1⟩, ⟨27168,.neighbor⟩, ⟨27738,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17908,.truncation 3⟩, ⟨17920,.neighbor⟩, ⟨17922,.truncation 3⟩, ⟨19373,.neighbor⟩, ⟨25983,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22983,23556)]
  | _, _ => []

end Stage1558

private def plans : List QuadraticPlan := [⟨⟨Stage1557.overrides,Stage1557.pieces⟩,Stage1557.quadraticRuns⟩, ⟨⟨Stage1558.overrides,Stage1558.pieces⟩,Stage1558.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1558 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4181 (ordinaryHeadBands% 4181,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1556 Rebate800OrdinaryScanReads1554To1556.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1556<headSlot k) (high : headSlot k≤1558) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1557 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1558 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1557=4181 by decide +kernel] at lower
  rw [show firstHeadScore 1558=4185 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4181≤k := lower.trans starts
  have beforeEnd : k<4193 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1556 1558
    Rebate800OrdinaryScanReads1554To1556.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1556To1558

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1558To1560

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1559

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15167,.truncation 4⟩, ⟨22971,.truncation 2⟩, ⟨23547,.fallback⟩, ⟨29749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19358,.truncation 3⟩, ⟨26360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15166,.truncation 4⟩, ⟨21790,.truncation 2⟩, ⟨22971,.neighbor⟩, ⟨23547,.truncation 2⟩, ⟨30549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18116,.truncation 3⟩, ⟨19358,.neighbor⟩, ⟨25975,.truncation 1⟩, ⟨26360,.neighbor⟩, ⟨27160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15164,.truncation 4⟩, ⟨21790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18098,.truncation 3⟩, ⟨19358,.neighbor⟩, ⟨25975,.truncation 1⟩, ⟨27160,.neighbor⟩, ⟨27734,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17893,.truncation 3⟩, ⟨17896,.neighbor⟩, ⟨17898,.truncation 3⟩, ⟨17904,.neighbor⟩, ⟨17906,.truncation 3⟩, ⟨19358,.neighbor⟩, ⟨25975,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22971,23547)]
  | _, _ => []

end Stage1559

namespace Stage1560

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15149,.truncation 4⟩, ⟨22959,.truncation 2⟩, ⟨23537,.fallback⟩, ⟨29745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19346,.truncation 3⟩, ⟨26352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15149,.truncation 4⟩, ⟨21778,.truncation 2⟩, ⟨22959,.neighbor⟩, ⟨23537,.truncation 2⟩, ⟨30545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18100,.truncation 3⟩, ⟨18101,.neighbor⟩, ⟨18102,.truncation 3⟩, ⟨18106,.neighbor⟩, ⟨18108,.truncation 3⟩, ⟨18109,.neighbor⟩, ⟨18110,.truncation 3⟩, ⟨19346,.neighbor⟩, ⟨25967,.truncation 1⟩, ⟨26352,.neighbor⟩, ⟨27152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15148,.truncation 4⟩, ⟨21778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18083,.truncation 3⟩, ⟨19346,.neighbor⟩, ⟨25967,.truncation 1⟩, ⟨27152,.neighbor⟩, ⟨27728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17887,.truncation 3⟩, ⟨17888,.neighbor⟩, ⟨17890,.truncation 3⟩, ⟨19346,.neighbor⟩, ⟨25967,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22959,23537)]
  | _, _ => []

end Stage1560

private def plans : List QuadraticPlan := [⟨⟨Stage1559.overrides,Stage1559.pieces⟩,Stage1559.quadraticRuns⟩, ⟨⟨Stage1560.overrides,Stage1560.pieces⟩,Stage1560.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1560 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4189 (ordinaryHeadBands% 4189,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1558 Rebate800OrdinaryScanReads1556To1558.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1558<headSlot k) (high : headSlot k≤1560) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1559 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1560 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1559=4189 by decide +kernel] at lower
  rw [show firstHeadScore 1560=4193 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4189≤k := lower.trans starts
  have beforeEnd : k<4201 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1558 1560
    Rebate800OrdinaryScanReads1556To1558.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1558To1560

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1560To1562

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1561

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15131,.truncation 4⟩, ⟨22947,.truncation 2⟩, ⟨23528,.fallback⟩, ⟨29741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19333,.truncation 3⟩, ⟨26344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15130,.truncation 4⟩, ⟨21766,.truncation 2⟩, ⟨22947,.neighbor⟩, ⟨23529,.truncation 2⟩, ⟨30541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18093,.truncation 3⟩, ⟨18094,.neighbor⟩, ⟨18095,.truncation 3⟩, ⟨18096,.neighbor⟩, ⟨18098,.truncation 3⟩, ⟨19333,.neighbor⟩, ⟨25959,.truncation 1⟩, ⟨26344,.neighbor⟩, ⟨27144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15129,.truncation 4⟩, ⟨21766,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18067,.truncation 3⟩, ⟨19333,.neighbor⟩, ⟨25959,.truncation 1⟩, ⟨27144,.neighbor⟩, ⟨27723,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21766,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17875,.truncation 3⟩, ⟨19333,.neighbor⟩, ⟨25959,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22947,23528)]
  | _, _ => []

end Stage1561

namespace Stage1562

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15115,.truncation 4⟩, ⟨22935,.truncation 2⟩, ⟨23519,.fallback⟩, ⟨29737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19318,.truncation 3⟩, ⟨26336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15114,.truncation 4⟩, ⟨21754,.truncation 2⟩, ⟨22935,.neighbor⟩, ⟨23519,.truncation 2⟩, ⟨30537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18080,.truncation 3⟩, ⟨18081,.neighbor⟩, ⟨18082,.truncation 3⟩, ⟨19318,.neighbor⟩, ⟨25951,.truncation 1⟩, ⟨26336,.neighbor⟩, ⟨27136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15113,.truncation 4⟩, ⟨21754,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18052,.truncation 3⟩, ⟨19318,.neighbor⟩, ⟨25951,.truncation 1⟩, ⟨27136,.neighbor⟩, ⟨27718,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21754,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17859,.truncation 3⟩, ⟨19318,.neighbor⟩, ⟨25951,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22935,23519)]
  | _, _ => []

end Stage1562

private def plans : List QuadraticPlan := [⟨⟨Stage1561.overrides,Stage1561.pieces⟩,Stage1561.quadraticRuns⟩, ⟨⟨Stage1562.overrides,Stage1562.pieces⟩,Stage1562.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1562 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4197 (ordinaryHeadBands% 4197,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1560 Rebate800OrdinaryScanReads1558To1560.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1560<headSlot k) (high : headSlot k≤1562) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1561 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1562 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1561=4197 by decide +kernel] at lower
  rw [show firstHeadScore 1562=4201 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4197≤k := lower.trans starts
  have beforeEnd : k<4209 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1560 1562
    Rebate800OrdinaryScanReads1558To1560.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1560To1562

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1562To1564

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1563

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15097,.truncation 4⟩, ⟨22923,.truncation 2⟩, ⟨23509,.fallback⟩, ⟨29733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19306,.truncation 3⟩, ⟨26328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15097,.truncation 4⟩, ⟨21742,.truncation 2⟩, ⟨22923,.neighbor⟩, ⟨23510,.truncation 2⟩, ⟨30533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18067,.truncation 3⟩, ⟨19306,.neighbor⟩, ⟨25943,.truncation 1⟩, ⟨26328,.neighbor⟩, ⟨27128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15096,.truncation 4⟩, ⟨21742,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18036,.truncation 3⟩, ⟨19306,.neighbor⟩, ⟨25943,.truncation 1⟩, ⟨27128,.neighbor⟩, ⟨27712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21742,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17843,.truncation 3⟩, ⟨19306,.neighbor⟩, ⟨25943,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22923,23509)]
  | _, _ => []

end Stage1563

namespace Stage1564

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15080,.truncation 4⟩, ⟨22911,.truncation 2⟩, ⟨23500,.fallback⟩, ⟨29729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19294,.truncation 3⟩, ⟨26320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15078,.truncation 4⟩, ⟨21730,.truncation 2⟩, ⟨22911,.neighbor⟩, ⟨23501,.truncation 2⟩, ⟨30529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18052,.truncation 3⟩, ⟨19294,.neighbor⟩, ⟨25935,.truncation 1⟩, ⟨26320,.neighbor⟩, ⟨27120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15077,.truncation 4⟩, ⟨21730,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18020,.truncation 3⟩, ⟨18022,.neighbor⟩, ⟨18023,.truncation 3⟩, ⟨18024,.neighbor⟩, ⟨18025,.truncation 3⟩, ⟨18028,.neighbor⟩, ⟨18029,.truncation 3⟩, ⟨19294,.neighbor⟩, ⟨25935,.truncation 1⟩, ⟨27120,.neighbor⟩, ⟨27707,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21730,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17827,.truncation 3⟩, ⟨19294,.neighbor⟩, ⟨25935,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22911,23500)]
  | _, _ => []

end Stage1564

private def plans : List QuadraticPlan := [⟨⟨Stage1563.overrides,Stage1563.pieces⟩,Stage1563.quadraticRuns⟩, ⟨⟨Stage1564.overrides,Stage1564.pieces⟩,Stage1564.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1564 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4205 (ordinaryHeadBands% 4205,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1562 Rebate800OrdinaryScanReads1560To1562.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1562<headSlot k) (high : headSlot k≤1564) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1563 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1564 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1563=4205 by decide +kernel] at lower
  rw [show firstHeadScore 1564=4209 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4205≤k := lower.trans starts
  have beforeEnd : k<4217 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1562 1564
    Rebate800OrdinaryScanReads1560To1562.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1562To1564

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1564To1566

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1565

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15063,.truncation 4⟩, ⟨22899,.truncation 2⟩, ⟨23491,.fallback⟩, ⟨29725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19278,.truncation 3⟩, ⟨26312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15062,.truncation 4⟩, ⟨21718,.truncation 2⟩, ⟨22899,.neighbor⟩, ⟨23491,.truncation 2⟩, ⟨30525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18035,.truncation 3⟩, ⟨19278,.neighbor⟩, ⟨25927,.truncation 1⟩, ⟨26312,.neighbor⟩, ⟨27112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15061,.truncation 4⟩, ⟨21718,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18007,.truncation 3⟩, ⟨18008,.neighbor⟩, ⟨18009,.truncation 3⟩, ⟨18010,.neighbor⟩, ⟨18013,.truncation 3⟩, ⟨18014,.neighbor⟩, ⟨18015,.truncation 3⟩, ⟨18016,.neighbor⟩, ⟨18018,.truncation 3⟩, ⟨19278,.neighbor⟩, ⟨25927,.truncation 1⟩, ⟨27112,.neighbor⟩, ⟨27702,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21718,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17812,.truncation 3⟩, ⟨19278,.neighbor⟩, ⟨25927,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22899,23491)]
  | _, _ => []

end Stage1565

namespace Stage1566

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15045,.truncation 4⟩, ⟨22887,.truncation 2⟩, ⟨23481,.fallback⟩, ⟨29721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19266,.truncation 3⟩, ⟨26304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15045,.truncation 4⟩, ⟨21706,.truncation 2⟩, ⟨22887,.neighbor⟩, ⟨23482,.truncation 2⟩, ⟨30521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18020,.truncation 3⟩, ⟨19266,.neighbor⟩, ⟨25919,.truncation 1⟩, ⟨26304,.neighbor⟩, ⟨27104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15044,.truncation 4⟩, ⟨21706,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨18003,.truncation 3⟩, ⟨19266,.neighbor⟩, ⟨25919,.truncation 1⟩, ⟨27104,.neighbor⟩, ⟨27696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21706,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17796,.truncation 3⟩, ⟨19266,.neighbor⟩, ⟨25919,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22887,23481)]
  | _, _ => []

end Stage1566

private def plans : List QuadraticPlan := [⟨⟨Stage1565.overrides,Stage1565.pieces⟩,Stage1565.quadraticRuns⟩, ⟨⟨Stage1566.overrides,Stage1566.pieces⟩,Stage1566.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1566 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4213 (ordinaryHeadBands% 4213,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1564 Rebate800OrdinaryScanReads1562To1564.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1564<headSlot k) (high : headSlot k≤1566) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1565 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1566 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1565=4213 by decide +kernel] at lower
  rw [show firstHeadScore 1566=4217 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4213≤k := lower.trans starts
  have beforeEnd : k<4225 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1564 1566
    Rebate800OrdinaryScanReads1562To1564.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1564To1566

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1566To1568

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1567

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15028,.truncation 4⟩, ⟨22875,.truncation 2⟩, ⟨23473,.fallback⟩, ⟨29717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19254,.truncation 3⟩, ⟨26296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15026,.truncation 4⟩, ⟨21694,.truncation 2⟩, ⟨22875,.neighbor⟩, ⟨23474,.truncation 2⟩, ⟨30517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18005,.truncation 3⟩, ⟨18006,.neighbor⟩, ⟨18007,.truncation 3⟩, ⟨18008,.neighbor⟩, ⟨18009,.truncation 3⟩, ⟨19254,.neighbor⟩, ⟨25911,.truncation 1⟩, ⟨26296,.neighbor⟩, ⟨27096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15025,.truncation 4⟩, ⟨21694,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17987,.truncation 3⟩, ⟨19254,.neighbor⟩, ⟨25911,.truncation 1⟩, ⟨27096,.neighbor⟩, ⟨27691,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21694,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17780,.truncation 3⟩, ⟨19254,.neighbor⟩, ⟨25911,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22875,23473)]
  | _, _ => []

end Stage1567

namespace Stage1568

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15011,.truncation 4⟩, ⟨22863,.truncation 2⟩, ⟨23463,.fallback⟩, ⟨29713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19239,.truncation 3⟩, ⟨26288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15010,.truncation 4⟩, ⟨21682,.truncation 2⟩, ⟨22863,.neighbor⟩, ⟨23463,.truncation 2⟩, ⟨30513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17991,.truncation 3⟩, ⟨17992,.neighbor⟩, ⟨17997,.truncation 3⟩, ⟨17998,.neighbor⟩, ⟨18000,.truncation 3⟩, ⟨18001,.neighbor⟩, ⟨18002,.truncation 3⟩, ⟨19239,.neighbor⟩, ⟨25903,.truncation 1⟩, ⟨26288,.neighbor⟩, ⟨27088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨15009,.truncation 4⟩, ⟨21682,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17972,.truncation 3⟩, ⟨19239,.neighbor⟩, ⟨25903,.truncation 1⟩, ⟨27088,.neighbor⟩, ⟨27687,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21682,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17764,.truncation 3⟩, ⟨19239,.neighbor⟩, ⟨25903,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22863,23463)]
  | _, _ => []

end Stage1568

private def plans : List QuadraticPlan := [⟨⟨Stage1567.overrides,Stage1567.pieces⟩,Stage1567.quadraticRuns⟩, ⟨⟨Stage1568.overrides,Stage1568.pieces⟩,Stage1568.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1568 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4221 (ordinaryHeadBands% 4221,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1566 Rebate800OrdinaryScanReads1564To1566.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1566<headSlot k) (high : headSlot k≤1568) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1567 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1568 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1567=4221 by decide +kernel] at lower
  rw [show firstHeadScore 1568=4225 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4221≤k := lower.trans starts
  have beforeEnd : k<4233 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1566 1568
    Rebate800OrdinaryScanReads1564To1566.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1566To1568

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1568To1570

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1569

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14993,.truncation 4⟩, ⟨22851,.truncation 2⟩, ⟨23453,.fallback⟩, ⟨29709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19226,.truncation 3⟩, ⟨26280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14993,.truncation 4⟩, ⟨21670,.truncation 2⟩, ⟨22851,.neighbor⟩, ⟨23454,.truncation 2⟩, ⟨30509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17986,.truncation 3⟩, ⟨19226,.neighbor⟩, ⟨25895,.truncation 1⟩, ⟨26280,.neighbor⟩, ⟨27080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14992,.truncation 4⟩, ⟨21670,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17956,.truncation 3⟩, ⟨19226,.neighbor⟩, ⟨25895,.truncation 1⟩, ⟨27080,.neighbor⟩, ⟨27680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21670,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17749,.truncation 3⟩, ⟨17756,.neighbor⟩, ⟨17757,.truncation 3⟩, ⟨17758,.neighbor⟩, ⟨17760,.truncation 3⟩, ⟨17761,.neighbor⟩, ⟨17762,.truncation 3⟩, ⟨19226,.neighbor⟩, ⟨25895,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22851,23453)]
  | _, _ => []

end Stage1569

namespace Stage1570

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14976,.truncation 4⟩, ⟨22839,.truncation 2⟩, ⟨23445,.fallback⟩, ⟨29705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19214,.truncation 3⟩, ⟨26272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14975,.truncation 4⟩, ⟨21658,.truncation 2⟩, ⟨22839,.neighbor⟩, ⟨23446,.truncation 2⟩, ⟨30505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17971,.truncation 3⟩, ⟨19214,.neighbor⟩, ⟨25887,.truncation 1⟩, ⟨26272,.neighbor⟩, ⟨27072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14973,.truncation 4⟩, ⟨21658,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17940,.truncation 3⟩, ⟨17941,.neighbor⟩, ⟨17943,.truncation 3⟩, ⟨19214,.neighbor⟩, ⟨25887,.truncation 1⟩, ⟨27072,.neighbor⟩, ⟨27675,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21658,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17741,.truncation 3⟩, ⟨17742,.neighbor⟩, ⟨17744,.truncation 3⟩, ⟨17745,.neighbor⟩, ⟨17746,.truncation 3⟩, ⟨19214,.neighbor⟩, ⟨25887,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22839,23445)]
  | _, _ => []

end Stage1570

private def plans : List QuadraticPlan := [⟨⟨Stage1569.overrides,Stage1569.pieces⟩,Stage1569.quadraticRuns⟩, ⟨⟨Stage1570.overrides,Stage1570.pieces⟩,Stage1570.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1570 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4229 (ordinaryHeadBands% 4229,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1568 Rebate800OrdinaryScanReads1566To1568.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1568<headSlot k) (high : headSlot k≤1570) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1569 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1570 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1569=4229 by decide +kernel] at lower
  rw [show firstHeadScore 1570=4233 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4229≤k := lower.trans starts
  have beforeEnd : k<4241 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1568 1570
    Rebate800OrdinaryScanReads1566To1568.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1568To1570

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1570To1572

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1571

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14960,.truncation 4⟩, ⟨22827,.truncation 2⟩, ⟨23435,.fallback⟩, ⟨29701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19199,.truncation 3⟩, ⟨26264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14958,.truncation 4⟩, ⟨21646,.truncation 2⟩, ⟨22827,.neighbor⟩, ⟨23435,.truncation 2⟩, ⟨30501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17956,.truncation 3⟩, ⟨19199,.neighbor⟩, ⟨25879,.truncation 1⟩, ⟨26264,.neighbor⟩, ⟨27064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14957,.truncation 4⟩, ⟨21646,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17931,.truncation 3⟩, ⟨19199,.neighbor⟩, ⟨25879,.truncation 1⟩, ⟨27064,.neighbor⟩, ⟨27671,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21646,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17718,.truncation 3⟩, ⟨17719,.neighbor⟩, ⟨17720,.truncation 3⟩, ⟨19199,.neighbor⟩, ⟨25879,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22827,23435)]
  | _, _ => []

end Stage1571

namespace Stage1572

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14941,.truncation 4⟩, ⟨22815,.truncation 2⟩, ⟨23425,.fallback⟩, ⟨29697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19187,.truncation 3⟩, ⟨26256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14941,.truncation 4⟩, ⟨21634,.truncation 2⟩, ⟨22815,.neighbor⟩, ⟨23426,.truncation 2⟩, ⟨30497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17940,.truncation 3⟩, ⟨17941,.neighbor⟩, ⟨17942,.truncation 3⟩, ⟨19187,.neighbor⟩, ⟨25871,.truncation 1⟩, ⟨26256,.neighbor⟩, ⟨27056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14941,.truncation 4⟩, ⟨21634,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17915,.truncation 3⟩, ⟨17916,.neighbor⟩, ⟨17917,.truncation 3⟩, ⟨17918,.neighbor⟩, ⟨17923,.truncation 3⟩, ⟨19187,.neighbor⟩, ⟨25871,.truncation 1⟩, ⟨27056,.neighbor⟩, ⟨27664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21634,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17709,.truncation 3⟩, ⟨17710,.neighbor⟩, ⟨17714,.truncation 3⟩, ⟨19187,.neighbor⟩, ⟨25871,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22815,23425)]
  | _, _ => []

end Stage1572

private def plans : List QuadraticPlan := [⟨⟨Stage1571.overrides,Stage1571.pieces⟩,Stage1571.quadraticRuns⟩, ⟨⟨Stage1572.overrides,Stage1572.pieces⟩,Stage1572.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1572 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4237 (ordinaryHeadBands% 4237,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1570 Rebate800OrdinaryScanReads1568To1570.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1570<headSlot k) (high : headSlot k≤1572) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1571 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1572 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1571=4237 by decide +kernel] at lower
  rw [show firstHeadScore 1572=4241 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4237≤k := lower.trans starts
  have beforeEnd : k<4249 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1570 1572
    Rebate800OrdinaryScanReads1568To1570.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1570To1572

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1572To1574

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1573

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14924,.truncation 4⟩, ⟨22803,.truncation 2⟩, ⟨23417,.fallback⟩, ⟨29693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19174,.truncation 3⟩, ⟨26248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14923,.truncation 4⟩, ⟨21622,.truncation 2⟩, ⟨22803,.neighbor⟩, ⟨23418,.truncation 2⟩, ⟨30493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17926,.truncation 3⟩, ⟨17927,.neighbor⟩, ⟨17931,.truncation 3⟩, ⟨19174,.neighbor⟩, ⟨25863,.truncation 1⟩, ⟨26248,.neighbor⟩, ⟨27048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14921,.truncation 4⟩, ⟨21622,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17907,.truncation 3⟩, ⟨19174,.neighbor⟩, ⟨25863,.truncation 1⟩, ⟨27048,.neighbor⟩, ⟨27659,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21622,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17699,.truncation 3⟩, ⟨19174,.neighbor⟩, ⟨25863,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22803,23417)]
  | _, _ => []

end Stage1573

namespace Stage1574

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14908,.truncation 4⟩, ⟨22791,.truncation 2⟩, ⟨23407,.fallback⟩, ⟨29689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19159,.truncation 3⟩, ⟨26240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14906,.truncation 4⟩, ⟨21610,.truncation 2⟩, ⟨22791,.neighbor⟩, ⟨23407,.truncation 2⟩, ⟨30489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17908,.truncation 3⟩, ⟨17909,.neighbor⟩, ⟨17913,.truncation 3⟩, ⟨17914,.neighbor⟩, ⟨17915,.truncation 3⟩, ⟨17918,.neighbor⟩, ⟨17922,.truncation 3⟩, ⟨19159,.neighbor⟩, ⟨25855,.truncation 1⟩, ⟨26240,.neighbor⟩, ⟨27040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14905,.truncation 4⟩, ⟨21610,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17891,.truncation 3⟩, ⟨19159,.neighbor⟩, ⟨25855,.truncation 1⟩, ⟨27040,.neighbor⟩, ⟨27655,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21610,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17683,.truncation 3⟩, ⟨19159,.neighbor⟩, ⟨25855,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22791,23407)]
  | _, _ => []

end Stage1574

private def plans : List QuadraticPlan := [⟨⟨Stage1573.overrides,Stage1573.pieces⟩,Stage1573.quadraticRuns⟩, ⟨⟨Stage1574.overrides,Stage1574.pieces⟩,Stage1574.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1574 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4245 (ordinaryHeadBands% 4245,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1572 Rebate800OrdinaryScanReads1570To1572.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1572<headSlot k) (high : headSlot k≤1574) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1573 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1574 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1573=4245 by decide +kernel] at lower
  rw [show firstHeadScore 1574=4249 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4245≤k := lower.trans starts
  have beforeEnd : k<4257 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1572 1574
    Rebate800OrdinaryScanReads1570To1572.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1572To1574

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1574To1576

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1575

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14889,.truncation 4⟩, ⟨22779,.truncation 2⟩, ⟨23398,.fallback⟩, ⟨29685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19147,.truncation 3⟩, ⟨26232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14889,.truncation 4⟩, ⟨21598,.truncation 2⟩, ⟨22779,.neighbor⟩, ⟨23399,.truncation 2⟩, ⟨30485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17899,.truncation 3⟩, ⟨17900,.neighbor⟩, ⟨17901,.truncation 3⟩, ⟨17902,.neighbor⟩, ⟨17907,.truncation 3⟩, ⟨19147,.neighbor⟩, ⟨25847,.truncation 1⟩, ⟨26232,.neighbor⟩, ⟨27032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14889,.truncation 4⟩, ⟨21598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17875,.truncation 3⟩, ⟨19147,.neighbor⟩, ⟨25847,.truncation 1⟩, ⟨27032,.neighbor⟩, ⟨27648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17667,.truncation 3⟩, ⟨19147,.neighbor⟩, ⟨25847,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22779,23398)]
  | _, _ => []

end Stage1575

namespace Stage1576

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14872,.truncation 4⟩, ⟨22767,.truncation 2⟩, ⟨23389,.fallback⟩, ⟨29681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19134,.truncation 3⟩, ⟨26224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14871,.truncation 4⟩, ⟨21586,.truncation 2⟩, ⟨22767,.neighbor⟩, ⟨23390,.truncation 2⟩, ⟨30481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17891,.truncation 3⟩, ⟨19134,.neighbor⟩, ⟨25839,.truncation 1⟩, ⟨26224,.neighbor⟩, ⟨27024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14869,.truncation 4⟩, ⟨21586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17860,.truncation 3⟩, ⟨19134,.neighbor⟩, ⟨25839,.truncation 1⟩, ⟨27024,.neighbor⟩, ⟨27644,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17652,.truncation 3⟩, ⟨19134,.neighbor⟩, ⟨25839,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22767,23389)]
  | _, _ => []

end Stage1576

private def plans : List QuadraticPlan := [⟨⟨Stage1575.overrides,Stage1575.pieces⟩,Stage1575.quadraticRuns⟩, ⟨⟨Stage1576.overrides,Stage1576.pieces⟩,Stage1576.quadraticRuns⟩]

def packed := Rebate800OrdinaryBoundary1576.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4253 (ordinaryHeadBands% 4253,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1574 Rebate800OrdinaryScanReads1572To1574.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1574<headSlot k) (high : headSlot k≤1576) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1575 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1576 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1575=4253 by decide +kernel] at lower
  rw [show firstHeadScore 1576=4257 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4253≤k := lower.trans starts
  have beforeEnd : k<4265 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1574 1576
    Rebate800OrdinaryScanReads1572To1574.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1574To1576

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1544To1576

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1544 1576 Rebate800OrdinaryBoundary1544.packed Rebate800OrdinaryBoundary1576.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1544To1546.block).append Rebate800OrdinaryScanReads1546To1548.block).append Rebate800OrdinaryScanReads1548To1550.block).append Rebate800OrdinaryScanReads1550To1552.block).append Rebate800OrdinaryScanReads1552To1554.block).append Rebate800OrdinaryScanReads1554To1556.block).append Rebate800OrdinaryScanReads1556To1558.block).append Rebate800OrdinaryScanReads1558To1560.block).append Rebate800OrdinaryScanReads1560To1562.block).append Rebate800OrdinaryScanReads1562To1564.block).append Rebate800OrdinaryScanReads1564To1566.block).append Rebate800OrdinaryScanReads1566To1568.block).append Rebate800OrdinaryScanReads1568To1570.block).append Rebate800OrdinaryScanReads1570To1572.block).append Rebate800OrdinaryScanReads1572To1574.block).append Rebate800OrdinaryScanReads1574To1576.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1544To1576
