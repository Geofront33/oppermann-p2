import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1448
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1480

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1448To1450

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1449

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17076,.truncation 4⟩, ⟨24291,.truncation 2⟩, ⟨24575,.fallback⟩, ⟨30189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20828,.truncation 3⟩, ⟨27240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17076,.truncation 4⟩, ⟨23108,.truncation 2⟩, ⟨24291,.neighbor⟩, ⟨24576,.truncation 2⟩, ⟨30989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19650,.truncation 3⟩, ⟨20828,.neighbor⟩, ⟨26853,.truncation 1⟩, ⟨27240,.neighbor⟩, ⟨28040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17075,.truncation 4⟩, ⟨23108,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19635,.truncation 3⟩, ⟨19636,.neighbor⟩, ⟨19637,.truncation 3⟩, ⟨19646,.neighbor⟩, ⟨19648,.truncation 3⟩, ⟨20828,.neighbor⟩, ⟨26853,.truncation 1⟩, ⟨28040,.neighbor⟩, ⟨28321,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17074,.truncation 4⟩, ⟨23108,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19538,.truncation 3⟩, ⟨20828,.neighbor⟩, ⟨26853,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24291,24575)]
  | _, _ => []

end Stage1449

namespace Stage1450

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17060,.truncation 4⟩, ⟨24279,.truncation 2⟩, ⟨24567,.fallback⟩, ⟨30185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20814,.truncation 3⟩, ⟨27232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17059,.truncation 4⟩, ⟨23096,.truncation 2⟩, ⟨24279,.neighbor⟩, ⟨24567,.truncation 2⟩, ⟨30985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19634,.truncation 3⟩, ⟨20814,.neighbor⟩, ⟨26845,.truncation 1⟩, ⟨27232,.neighbor⟩, ⟨28032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17058,.truncation 4⟩, ⟨23096,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19629,.truncation 3⟩, ⟨19631,.neighbor⟩, ⟨19632,.truncation 3⟩, ⟨20814,.neighbor⟩, ⟨26845,.truncation 1⟩, ⟨28032,.neighbor⟩, ⟨28316,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17057,.truncation 4⟩, ⟨23096,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19522,.truncation 3⟩, ⟨20814,.neighbor⟩, ⟨26845,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24279,24567)]
  | _, _ => []

end Stage1450

private def plans : List QuadraticPlan := [⟨⟨Stage1449.overrides,Stage1449.pieces⟩,Stage1449.quadraticRuns⟩, ⟨⟨Stage1450.overrides,Stage1450.pieces⟩,Stage1450.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1450 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3749 (ordinaryHeadBands% 3749,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1448 Rebate800OrdinaryBoundary1448.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1448<headSlot k) (high : headSlot k≤1450) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1449 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1450 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1449=3749 by decide +kernel] at lower
  rw [show firstHeadScore 1450=3753 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3749≤k := lower.trans starts
  have beforeEnd : k<3761 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1448 1450
    Rebate800OrdinaryBoundary1448.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1448To1450

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1450To1452

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1451

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17041,.truncation 4⟩, ⟨24267,.truncation 2⟩, ⟨24555,.fallback⟩, ⟨30181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20800,.truncation 3⟩, ⟨27224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17041,.truncation 4⟩, ⟨23084,.truncation 2⟩, ⟨24267,.neighbor⟩, ⟨24556,.truncation 2⟩, ⟨30981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19618,.truncation 3⟩, ⟨20800,.neighbor⟩, ⟨26837,.truncation 1⟩, ⟨27224,.neighbor⟩, ⟨28024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17041,.truncation 4⟩, ⟨23084,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19617,.truncation 3⟩, ⟨20800,.neighbor⟩, ⟨26837,.truncation 1⟩, ⟨28024,.neighbor⟩, ⟨28312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17041,.truncation 4⟩, ⟨23084,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19506,.truncation 3⟩, ⟨20800,.neighbor⟩, ⟨26837,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24267,24555)]
  | _, _ => []

end Stage1451

namespace Stage1452

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17024,.truncation 4⟩, ⟨24255,.truncation 2⟩, ⟨24547,.fallback⟩, ⟨30177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20788,.truncation 3⟩, ⟨27216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17023,.truncation 4⟩, ⟨23072,.truncation 2⟩, ⟨24255,.neighbor⟩, ⟨24547,.truncation 2⟩, ⟨30977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19603,.truncation 3⟩, ⟨19607,.neighbor⟩, ⟨19608,.truncation 3⟩, ⟨20788,.neighbor⟩, ⟨26829,.truncation 1⟩, ⟨27216,.neighbor⟩, ⟨28016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17022,.truncation 4⟩, ⟨23072,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19601,.truncation 3⟩, ⟨20788,.neighbor⟩, ⟨26829,.truncation 1⟩, ⟨28016,.neighbor⟩, ⟨28304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17021,.truncation 4⟩, ⟨23072,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19491,.truncation 3⟩, ⟨20788,.neighbor⟩, ⟨26829,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24255,24547)]
  | _, _ => []

end Stage1452

private def plans : List QuadraticPlan := [⟨⟨Stage1451.overrides,Stage1451.pieces⟩,Stage1451.quadraticRuns⟩, ⟨⟨Stage1452.overrides,Stage1452.pieces⟩,Stage1452.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1452 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3757 (ordinaryHeadBands% 3757,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1450 Rebate800OrdinaryScanReads1448To1450.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1450<headSlot k) (high : headSlot k≤1452) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1451 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1452 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1451=3757 by decide +kernel] at lower
  rw [show firstHeadScore 1452=3761 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3757≤k := lower.trans starts
  have beforeEnd : k<3769 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1450 1452
    Rebate800OrdinaryScanReads1448To1450.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1450To1452

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1452To1454

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1453

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17008,.truncation 4⟩, ⟨24243,.truncation 2⟩, ⟨24538,.fallback⟩, ⟨30173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20774,.truncation 3⟩, ⟨27208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17007,.truncation 4⟩, ⟨23060,.truncation 2⟩, ⟨24243,.neighbor⟩, ⟨24539,.truncation 2⟩, ⟨30973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19594,.truncation 3⟩, ⟨19596,.neighbor⟩, ⟨19598,.truncation 3⟩, ⟨20774,.neighbor⟩, ⟨26821,.truncation 1⟩, ⟨27208,.neighbor⟩, ⟨28008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17006,.truncation 4⟩, ⟨23060,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19585,.truncation 3⟩, ⟨20774,.neighbor⟩, ⟨26821,.truncation 1⟩, ⟨28008,.neighbor⟩, ⟨28300,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17005,.truncation 4⟩, ⟨23060,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19475,.truncation 3⟩, ⟨20774,.neighbor⟩, ⟨26821,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24243,24538)]
  | _, _ => []

end Stage1453

namespace Stage1454

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16989,.truncation 4⟩, ⟨24231,.truncation 2⟩, ⟨24527,.fallback⟩, ⟨30169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20760,.truncation 3⟩, ⟨27200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16989,.truncation 4⟩, ⟨23048,.truncation 2⟩, ⟨24231,.neighbor⟩, ⟨24527,.truncation 2⟩, ⟨30969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19585,.truncation 3⟩, ⟨20760,.neighbor⟩, ⟨26813,.truncation 1⟩, ⟨27200,.neighbor⟩, ⟨28000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16989,.truncation 4⟩, ⟨23048,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19570,.truncation 3⟩, ⟨20760,.neighbor⟩, ⟨26813,.truncation 1⟩, ⟨28000,.neighbor⟩, ⟨28296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16989,.truncation 4⟩, ⟨23048,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19459,.truncation 3⟩, ⟨19462,.neighbor⟩, ⟨19463,.truncation 3⟩, ⟨19464,.neighbor⟩, ⟨19465,.truncation 3⟩, ⟨20760,.neighbor⟩, ⟨26813,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24231,24527)]
  | _, _ => []

end Stage1454

private def plans : List QuadraticPlan := [⟨⟨Stage1453.overrides,Stage1453.pieces⟩,Stage1453.quadraticRuns⟩, ⟨⟨Stage1454.overrides,Stage1454.pieces⟩,Stage1454.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1454 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3765 (ordinaryHeadBands% 3765,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1452 Rebate800OrdinaryScanReads1450To1452.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1452<headSlot k) (high : headSlot k≤1454) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1453 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1454 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1453=3765 by decide +kernel] at lower
  rw [show firstHeadScore 1454=3769 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3765≤k := lower.trans starts
  have beforeEnd : k<3777 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1452 1454
    Rebate800OrdinaryScanReads1450To1452.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1452To1454

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1454To1456

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1455

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16972,.truncation 4⟩, ⟨24219,.truncation 2⟩, ⟨24518,.fallback⟩, ⟨30165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20747,.truncation 3⟩, ⟨27192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16971,.truncation 4⟩, ⟨23036,.truncation 2⟩, ⟨24219,.neighbor⟩, ⟨24519,.truncation 2⟩, ⟨30965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19568,.truncation 3⟩, ⟨20747,.neighbor⟩, ⟨26805,.truncation 1⟩, ⟨27192,.neighbor⟩, ⟨27992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16970,.truncation 4⟩, ⟨23036,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19554,.truncation 3⟩, ⟨20747,.neighbor⟩, ⟨26805,.truncation 1⟩, ⟨27992,.neighbor⟩, ⟨28288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16969,.truncation 4⟩, ⟨23036,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19443,.truncation 3⟩, ⟨19445,.neighbor⟩, ⟨19451,.truncation 3⟩, ⟨19452,.neighbor⟩, ⟨19456,.truncation 3⟩, ⟨20747,.neighbor⟩, ⟨26805,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24219,24518)]
  | _, _ => []

end Stage1455

namespace Stage1456

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16955,.truncation 4⟩, ⟨24207,.truncation 2⟩, ⟨24510,.fallback⟩, ⟨30161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20734,.truncation 3⟩, ⟨27184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16954,.truncation 4⟩, ⟨23024,.truncation 2⟩, ⟨24207,.neighbor⟩, ⟨24511,.truncation 2⟩, ⟨30961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19553,.truncation 3⟩, ⟨20734,.neighbor⟩, ⟨26797,.truncation 1⟩, ⟨27184,.neighbor⟩, ⟨27984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16953,.truncation 4⟩, ⟨23024,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19538,.truncation 3⟩, ⟨20734,.neighbor⟩, ⟨26797,.truncation 1⟩, ⟨27984,.neighbor⟩, ⟨28284,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16952,.truncation 4⟩, ⟨23024,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19429,.truncation 3⟩, ⟨19430,.neighbor⟩, ⟨19433,.truncation 3⟩, ⟨19435,.neighbor⟩, ⟨19439,.truncation 3⟩, ⟨20734,.neighbor⟩, ⟨26797,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24207,24510)]
  | _, _ => []

end Stage1456

private def plans : List QuadraticPlan := [⟨⟨Stage1455.overrides,Stage1455.pieces⟩,Stage1455.quadraticRuns⟩, ⟨⟨Stage1456.overrides,Stage1456.pieces⟩,Stage1456.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1456 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3773 (ordinaryHeadBands% 3773,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1454 Rebate800OrdinaryScanReads1452To1454.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1454<headSlot k) (high : headSlot k≤1456) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1455 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1456 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1455=3773 by decide +kernel] at lower
  rw [show firstHeadScore 1456=3777 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3773≤k := lower.trans starts
  have beforeEnd : k<3785 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1454 1456
    Rebate800OrdinaryScanReads1452To1454.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1454To1456

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1456To1458

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1457

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16937,.truncation 4⟩, ⟨24195,.truncation 2⟩, ⟨24499,.fallback⟩, ⟨30157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20719,.truncation 3⟩, ⟨27176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16937,.truncation 4⟩, ⟨23012,.truncation 2⟩, ⟨24195,.neighbor⟩, ⟨24499,.truncation 2⟩, ⟨30957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19537,.truncation 3⟩, ⟨20719,.neighbor⟩, ⟨26789,.truncation 1⟩, ⟨27176,.neighbor⟩, ⟨27976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16937,.truncation 4⟩, ⟨23012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19522,.truncation 3⟩, ⟨20719,.neighbor⟩, ⟨26789,.truncation 1⟩, ⟨27976,.neighbor⟩, ⟨28279,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16936,.truncation 4⟩, ⟨23012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19413,.truncation 3⟩, ⟨19414,.neighbor⟩, ⟨19416,.truncation 3⟩, ⟨19417,.neighbor⟩, ⟨19418,.truncation 3⟩, ⟨19419,.neighbor⟩, ⟨19420,.truncation 3⟩, ⟨19421,.neighbor⟩, ⟨19422,.truncation 3⟩, ⟨19424,.neighbor⟩, ⟨19425,.truncation 3⟩, ⟨20719,.neighbor⟩, ⟨26789,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24195,24499)]
  | _, _ => []

end Stage1457

namespace Stage1458

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16919,.truncation 4⟩, ⟨24183,.truncation 2⟩, ⟨24490,.fallback⟩, ⟨30153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20707,.truncation 3⟩, ⟨27168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16918,.truncation 4⟩, ⟨23000,.truncation 2⟩, ⟨24183,.neighbor⟩, ⟨24491,.truncation 2⟩, ⟨30953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19522,.truncation 3⟩, ⟨20707,.neighbor⟩, ⟨26781,.truncation 1⟩, ⟨27168,.neighbor⟩, ⟨27968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16917,.truncation 4⟩, ⟨23000,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19507,.truncation 3⟩, ⟨20707,.neighbor⟩, ⟨26781,.truncation 1⟩, ⟨27968,.neighbor⟩, ⟨28272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16917,.truncation 4⟩, ⟨23000,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19399,.truncation 3⟩, ⟨19400,.neighbor⟩, ⟨19402,.truncation 3⟩, ⟨19403,.neighbor⟩, ⟨19409,.truncation 3⟩, ⟨20707,.neighbor⟩, ⟨26781,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24183,24490)]
  | _, _ => []

end Stage1458

private def plans : List QuadraticPlan := [⟨⟨Stage1457.overrides,Stage1457.pieces⟩,Stage1457.quadraticRuns⟩, ⟨⟨Stage1458.overrides,Stage1458.pieces⟩,Stage1458.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1458 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3781 (ordinaryHeadBands% 3781,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1456 Rebate800OrdinaryScanReads1454To1456.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1456<headSlot k) (high : headSlot k≤1458) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1457 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1458 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1457=3781 by decide +kernel] at lower
  rw [show firstHeadScore 1458=3785 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3781≤k := lower.trans starts
  have beforeEnd : k<3793 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1456 1458
    Rebate800OrdinaryScanReads1454To1456.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1456To1458

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1458To1460

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1459

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16903,.truncation 4⟩, ⟨24171,.truncation 2⟩, ⟨24482,.fallback⟩, ⟨30149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20694,.truncation 3⟩, ⟨27160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16902,.truncation 4⟩, ⟨22988,.truncation 2⟩, ⟨24171,.neighbor⟩, ⟨24482,.truncation 2⟩, ⟨30949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19506,.truncation 3⟩, ⟨20694,.neighbor⟩, ⟨26773,.truncation 1⟩, ⟨27160,.neighbor⟩, ⟨27960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16901,.truncation 4⟩, ⟨22988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19493,.truncation 3⟩, ⟨19495,.neighbor⟩, ⟨19496,.truncation 3⟩, ⟨19497,.neighbor⟩, ⟨19498,.truncation 3⟩, ⟨20694,.neighbor⟩, ⟨26773,.truncation 1⟩, ⟨27960,.neighbor⟩, ⟨28267,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16900,.truncation 4⟩, ⟨22988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19393,.truncation 3⟩, ⟨20694,.neighbor⟩, ⟨26773,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24171,24482)]
  | _, _ => []

end Stage1459

namespace Stage1460

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16885,.truncation 4⟩, ⟨24159,.truncation 2⟩, ⟨24471,.fallback⟩, ⟨30145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20679,.truncation 3⟩, ⟨27152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16885,.truncation 4⟩, ⟨22976,.truncation 2⟩, ⟨24159,.neighbor⟩, ⟨24471,.truncation 2⟩, ⟨30945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19491,.truncation 3⟩, ⟨20679,.neighbor⟩, ⟨26765,.truncation 1⟩, ⟨27152,.neighbor⟩, ⟨27952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16885,.truncation 4⟩, ⟨22976,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19478,.truncation 3⟩, ⟨19479,.neighbor⟩, ⟨19480,.truncation 3⟩, ⟨19482,.neighbor⟩, ⟨19483,.truncation 3⟩, ⟨19485,.neighbor⟩, ⟨19488,.truncation 3⟩, ⟨20679,.neighbor⟩, ⟨26765,.truncation 1⟩, ⟨27952,.neighbor⟩, ⟨28263,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16884,.truncation 4⟩, ⟨22976,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19377,.truncation 3⟩, ⟨20679,.neighbor⟩, ⟨26765,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24159,24471)]
  | _, _ => []

end Stage1460

private def plans : List QuadraticPlan := [⟨⟨Stage1459.overrides,Stage1459.pieces⟩,Stage1459.quadraticRuns⟩, ⟨⟨Stage1460.overrides,Stage1460.pieces⟩,Stage1460.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1460 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3789 (ordinaryHeadBands% 3789,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1458 Rebate800OrdinaryScanReads1456To1458.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1458<headSlot k) (high : headSlot k≤1460) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1459 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1460 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1459=3789 by decide +kernel] at lower
  rw [show firstHeadScore 1460=3793 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3789≤k := lower.trans starts
  have beforeEnd : k<3801 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1458 1460
    Rebate800OrdinaryScanReads1456To1458.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1458To1460

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1460To1462

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1461

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16867,.truncation 4⟩, ⟨24147,.truncation 2⟩, ⟨24462,.fallback⟩, ⟨30141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20667,.truncation 3⟩, ⟨27144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16866,.truncation 4⟩, ⟨22964,.truncation 2⟩, ⟨24147,.neighbor⟩, ⟨24462,.truncation 2⟩, ⟨30941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19475,.truncation 3⟩, ⟨20667,.neighbor⟩, ⟨26757,.truncation 1⟩, ⟨27144,.neighbor⟩, ⟨27944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16865,.truncation 4⟩, ⟨22964,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19473,.truncation 3⟩, ⟨20667,.neighbor⟩, ⟨26757,.truncation 1⟩, ⟨27944,.neighbor⟩, ⟨28256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16865,.truncation 4⟩, ⟨22964,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19361,.truncation 3⟩, ⟨20667,.neighbor⟩, ⟨26757,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24147,24462)]
  | _, _ => []

end Stage1461

namespace Stage1462

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16851,.truncation 4⟩, ⟨24135,.truncation 2⟩, ⟨24453,.fallback⟩, ⟨30137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20654,.truncation 3⟩, ⟨27136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16850,.truncation 4⟩, ⟨22952,.truncation 2⟩, ⟨24135,.neighbor⟩, ⟨24454,.truncation 2⟩, ⟨30937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19459,.truncation 3⟩, ⟨19462,.neighbor⟩, ⟨19463,.truncation 3⟩, ⟨19464,.neighbor⟩, ⟨19465,.truncation 3⟩, ⟨19469,.neighbor⟩, ⟨19470,.truncation 3⟩, ⟨20654,.neighbor⟩, ⟨26749,.truncation 1⟩, ⟨27136,.neighbor⟩, ⟨27936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16849,.truncation 4⟩, ⟨22952,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19457,.truncation 3⟩, ⟨20654,.neighbor⟩, ⟨26749,.truncation 1⟩, ⟨27936,.neighbor⟩, ⟨28251,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16848,.truncation 4⟩, ⟨22952,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19345,.truncation 3⟩, ⟨20654,.neighbor⟩, ⟨26749,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24135,24453)]
  | _, _ => []

end Stage1462

private def plans : List QuadraticPlan := [⟨⟨Stage1461.overrides,Stage1461.pieces⟩,Stage1461.quadraticRuns⟩, ⟨⟨Stage1462.overrides,Stage1462.pieces⟩,Stage1462.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1462 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3797 (ordinaryHeadBands% 3797,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1460 Rebate800OrdinaryScanReads1458To1460.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1460<headSlot k) (high : headSlot k≤1462) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1461 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1462 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1461=3797 by decide +kernel] at lower
  rw [show firstHeadScore 1462=3801 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3797≤k := lower.trans starts
  have beforeEnd : k<3809 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1460 1462
    Rebate800OrdinaryScanReads1458To1460.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1460To1462

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1462To1464

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1463

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16833,.truncation 4⟩, ⟨24123,.truncation 2⟩, ⟨24443,.fallback⟩, ⟨30133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20639,.truncation 3⟩, ⟨27128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16833,.truncation 4⟩, ⟨22940,.truncation 2⟩, ⟨24123,.neighbor⟩, ⟨24443,.truncation 2⟩, ⟨30933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19456,.truncation 3⟩, ⟨20639,.neighbor⟩, ⟨26741,.truncation 1⟩, ⟨27128,.neighbor⟩, ⟨27928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16832,.truncation 4⟩, ⟨22940,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19442,.truncation 3⟩, ⟨20639,.neighbor⟩, ⟨26741,.truncation 1⟩, ⟨27928,.neighbor⟩, ⟨28247,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16831,.truncation 4⟩, ⟨22940,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19330,.truncation 3⟩, ⟨20639,.neighbor⟩, ⟨26741,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24123,24443)]
  | _, _ => []

end Stage1463

namespace Stage1464

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16815,.truncation 4⟩, ⟨24111,.truncation 2⟩, ⟨24433,.fallback⟩, ⟨30129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20626,.truncation 3⟩, ⟨27120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16814,.truncation 4⟩, ⟨22928,.truncation 2⟩, ⟨24111,.neighbor⟩, ⟨24434,.truncation 2⟩, ⟨30929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19441,.truncation 3⟩, ⟨20626,.neighbor⟩, ⟨26733,.truncation 1⟩, ⟨27120,.neighbor⟩, ⟨27920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16813,.truncation 4⟩, ⟨22928,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19425,.truncation 3⟩, ⟨20626,.neighbor⟩, ⟨26733,.truncation 1⟩, ⟨27920,.neighbor⟩, ⟨28240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16813,.truncation 4⟩, ⟨22928,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19314,.truncation 3⟩, ⟨20626,.neighbor⟩, ⟨26733,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24111,24433)]
  | _, _ => []

end Stage1464

private def plans : List QuadraticPlan := [⟨⟨Stage1463.overrides,Stage1463.pieces⟩,Stage1463.quadraticRuns⟩, ⟨⟨Stage1464.overrides,Stage1464.pieces⟩,Stage1464.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1464 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3805 (ordinaryHeadBands% 3805,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1462 Rebate800OrdinaryScanReads1460To1462.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1462<headSlot k) (high : headSlot k≤1464) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1463 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1464 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1463=3805 by decide +kernel] at lower
  rw [show firstHeadScore 1464=3809 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3805≤k := lower.trans starts
  have beforeEnd : k<3817 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1462 1464
    Rebate800OrdinaryScanReads1460To1462.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1462To1464

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1464To1466

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1465

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16798,.truncation 4⟩, ⟨24099,.truncation 2⟩, ⟨24425,.fallback⟩, ⟨30125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20614,.truncation 3⟩, ⟨27112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16797,.truncation 4⟩, ⟨22916,.truncation 2⟩, ⟨24099,.neighbor⟩, ⟨24426,.truncation 2⟩, ⟨30925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19425,.truncation 3⟩, ⟨20614,.neighbor⟩, ⟨26725,.truncation 1⟩, ⟨27112,.neighbor⟩, ⟨27912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16796,.truncation 4⟩, ⟨22916,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19410,.truncation 3⟩, ⟨20614,.neighbor⟩, ⟨26725,.truncation 1⟩, ⟨27912,.neighbor⟩, ⟨28235,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16795,.truncation 4⟩, ⟨22916,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19298,.truncation 3⟩, ⟨20614,.neighbor⟩, ⟨26725,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24099,24425)]
  | _, _ => []

end Stage1465

namespace Stage1466

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16781,.truncation 4⟩, ⟨24087,.truncation 2⟩, ⟨24415,.fallback⟩, ⟨30121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20598,.truncation 3⟩, ⟨27104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16781,.truncation 4⟩, ⟨22904,.truncation 2⟩, ⟨24087,.neighbor⟩, ⟨24415,.truncation 2⟩, ⟨30921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19409,.truncation 3⟩, ⟨20598,.neighbor⟩, ⟨26717,.truncation 1⟩, ⟨27104,.neighbor⟩, ⟨27904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16780,.truncation 4⟩, ⟨22904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19394,.truncation 3⟩, ⟨20598,.neighbor⟩, ⟨26717,.truncation 1⟩, ⟨27904,.neighbor⟩, ⟨28231,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16779,.truncation 4⟩, ⟨22904,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19282,.truncation 3⟩, ⟨20598,.neighbor⟩, ⟨26717,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24087,24415)]
  | _, _ => []

end Stage1466

private def plans : List QuadraticPlan := [⟨⟨Stage1465.overrides,Stage1465.pieces⟩,Stage1465.quadraticRuns⟩, ⟨⟨Stage1466.overrides,Stage1466.pieces⟩,Stage1466.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1466 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3813 (ordinaryHeadBands% 3813,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1464 Rebate800OrdinaryScanReads1462To1464.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1464<headSlot k) (high : headSlot k≤1466) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1465 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1466 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1465=3813 by decide +kernel] at lower
  rw [show firstHeadScore 1466=3817 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3813≤k := lower.trans starts
  have beforeEnd : k<3825 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1464 1466
    Rebate800OrdinaryScanReads1462To1464.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1464To1466

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1466To1468

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1467

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16762,.truncation 4⟩, ⟨24075,.truncation 2⟩, ⟨24405,.fallback⟩, ⟨30117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20586,.truncation 3⟩, ⟨27096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16761,.truncation 4⟩, ⟨22892,.truncation 2⟩, ⟨24075,.neighbor⟩, ⟨24406,.truncation 2⟩, ⟨30917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19394,.truncation 3⟩, ⟨20586,.neighbor⟩, ⟨26709,.truncation 1⟩, ⟨27096,.neighbor⟩, ⟨27896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16761,.truncation 4⟩, ⟨22892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19378,.truncation 3⟩, ⟨20586,.neighbor⟩, ⟨26709,.truncation 1⟩, ⟨27896,.neighbor⟩, ⟨28224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16761,.truncation 4⟩, ⟨22892,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19266,.truncation 3⟩, ⟨20586,.neighbor⟩, ⟨26709,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24075,24405)]
  | _, _ => []

end Stage1467

namespace Stage1468

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16746,.truncation 4⟩, ⟨24063,.truncation 2⟩, ⟨24397,.fallback⟩, ⟨30113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20574,.truncation 3⟩, ⟨27088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16745,.truncation 4⟩, ⟨22881,.truncation 2⟩, ⟨24063,.neighbor⟩, ⟨24397,.truncation 2⟩, ⟨30913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19378,.truncation 3⟩, ⟨20574,.neighbor⟩, ⟨26701,.truncation 1⟩, ⟨27088,.neighbor⟩, ⟨27888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16744,.truncation 4⟩, ⟨22881,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19363,.truncation 3⟩, ⟨20574,.neighbor⟩, ⟨26701,.truncation 1⟩, ⟨27888,.neighbor⟩, ⟨28219,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16743,.truncation 4⟩, ⟨22881,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19250,.truncation 3⟩, ⟨20574,.neighbor⟩, ⟨26701,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24063,24397)]
  | _, _ => []

end Stage1468

private def plans : List QuadraticPlan := [⟨⟨Stage1467.overrides,Stage1467.pieces⟩,Stage1467.quadraticRuns⟩, ⟨⟨Stage1468.overrides,Stage1468.pieces⟩,Stage1468.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1468 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3821 (ordinaryHeadBands% 3821,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1466 Rebate800OrdinaryScanReads1464To1466.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1466<headSlot k) (high : headSlot k≤1468) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1467 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1468 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1467=3821 by decide +kernel] at lower
  rw [show firstHeadScore 1468=3825 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3821≤k := lower.trans starts
  have beforeEnd : k<3833 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1466 1468
    Rebate800OrdinaryScanReads1464To1466.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1466To1468

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1468To1470

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1469

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16729,.truncation 4⟩, ⟨24051,.truncation 2⟩, ⟨24387,.fallback⟩, ⟨30109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20558,.truncation 3⟩, ⟨27080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16729,.truncation 4⟩, ⟨22869,.truncation 2⟩, ⟨24051,.neighbor⟩, ⟨24387,.truncation 2⟩, ⟨30909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19363,.truncation 3⟩, ⟨20558,.neighbor⟩, ⟨26694,.truncation 1⟩, ⟨27080,.neighbor⟩, ⟨27880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16728,.truncation 4⟩, ⟨22869,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19347,.truncation 3⟩, ⟨19348,.neighbor⟩, ⟨19349,.truncation 3⟩, ⟨19359,.neighbor⟩, ⟨19360,.truncation 3⟩, ⟨20558,.neighbor⟩, ⟨26694,.truncation 1⟩, ⟨27880,.neighbor⟩, ⟨28214,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16727,.truncation 4⟩, ⟨22869,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19234,.truncation 3⟩, ⟨20558,.neighbor⟩, ⟨26694,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24051,24387)]
  | _, _ => []

end Stage1469

namespace Stage1470

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16710,.truncation 4⟩, ⟨24039,.truncation 2⟩, ⟨24377,.fallback⟩, ⟨30105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20546,.truncation 3⟩, ⟨27072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16709,.truncation 4⟩, ⟨22857,.truncation 2⟩, ⟨24039,.neighbor⟩, ⟨24378,.truncation 2⟩, ⟨30905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19347,.truncation 3⟩, ⟨20546,.neighbor⟩, ⟨26686,.truncation 1⟩, ⟨27072,.neighbor⟩, ⟨27872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16709,.truncation 4⟩, ⟨22857,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19333,.truncation 3⟩, ⟨19334,.neighbor⟩, ⟨19339,.truncation 3⟩, ⟨19340,.neighbor⟩, ⟨19342,.truncation 3⟩, ⟨20546,.neighbor⟩, ⟨26686,.truncation 1⟩, ⟨27872,.neighbor⟩, ⟨28208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16709,.truncation 4⟩, ⟨22857,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19219,.truncation 3⟩, ⟨20546,.neighbor⟩, ⟨26686,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24039,24377)]
  | _, _ => []

end Stage1470

private def plans : List QuadraticPlan := [⟨⟨Stage1469.overrides,Stage1469.pieces⟩,Stage1469.quadraticRuns⟩, ⟨⟨Stage1470.overrides,Stage1470.pieces⟩,Stage1470.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1470 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3829 (ordinaryHeadBands% 3829,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1468 Rebate800OrdinaryScanReads1466To1468.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1468<headSlot k) (high : headSlot k≤1470) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1469 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1470 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1469=3829 by decide +kernel] at lower
  rw [show firstHeadScore 1470=3833 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3829≤k := lower.trans starts
  have beforeEnd : k<3841 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1468 1470
    Rebate800OrdinaryScanReads1466To1468.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1468To1470

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1470To1472

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1471

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16694,.truncation 4⟩, ⟨24027,.truncation 2⟩, ⟨24368,.fallback⟩, ⟨30101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20534,.truncation 3⟩, ⟨27064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16693,.truncation 4⟩, ⟨22845,.truncation 2⟩, ⟨24027,.neighbor⟩, ⟨24369,.truncation 2⟩, ⟨30901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19333,.truncation 3⟩, ⟨19334,.neighbor⟩, ⟨19335,.truncation 3⟩, ⟨19340,.neighbor⟩, ⟨19341,.truncation 3⟩, ⟨20534,.neighbor⟩, ⟨26678,.truncation 1⟩, ⟨27064,.neighbor⟩, ⟨27864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16692,.truncation 4⟩, ⟨22845,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19325,.truncation 3⟩, ⟨19326,.neighbor⟩, ⟨19329,.truncation 3⟩, ⟨20534,.neighbor⟩, ⟨26678,.truncation 1⟩, ⟨27864,.neighbor⟩, ⟨28202,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16691,.truncation 4⟩, ⟨22845,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19203,.truncation 3⟩, ⟨20534,.neighbor⟩, ⟨26678,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24027,24368)]
  | _, _ => []

end Stage1471

namespace Stage1472

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16677,.truncation 4⟩, ⟨24015,.truncation 2⟩, ⟨24359,.fallback⟩, ⟨30097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20518,.truncation 3⟩, ⟨27056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16676,.truncation 4⟩, ⟨22833,.truncation 2⟩, ⟨24015,.neighbor⟩, ⟨24359,.truncation 2⟩, ⟨30897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19315,.truncation 3⟩, ⟨19317,.neighbor⟩, ⟨19322,.truncation 3⟩, ⟨19323,.neighbor⟩, ⟨19324,.truncation 3⟩, ⟨19326,.neighbor⟩, ⟨19328,.truncation 3⟩, ⟨20518,.neighbor⟩, ⟨26670,.truncation 1⟩, ⟨27056,.neighbor⟩, ⟨27856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16675,.truncation 4⟩, ⟨22833,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19313,.truncation 3⟩, ⟨20518,.neighbor⟩, ⟨26670,.truncation 1⟩, ⟨27856,.neighbor⟩, ⟨28198,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16674,.truncation 4⟩, ⟨22833,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19187,.truncation 3⟩, ⟨20518,.neighbor⟩, ⟨26670,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24015,24359)]
  | _, _ => []

end Stage1472

private def plans : List QuadraticPlan := [⟨⟨Stage1471.overrides,Stage1471.pieces⟩,Stage1471.quadraticRuns⟩, ⟨⟨Stage1472.overrides,Stage1472.pieces⟩,Stage1472.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1472 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3837 (ordinaryHeadBands% 3837,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1470 Rebate800OrdinaryScanReads1468To1470.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1470<headSlot k) (high : headSlot k≤1472) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1471 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1472 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1471=3837 by decide +kernel] at lower
  rw [show firstHeadScore 1472=3841 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3837≤k := lower.trans starts
  have beforeEnd : k<3849 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1470 1472
    Rebate800OrdinaryScanReads1468To1470.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1470To1472

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1472To1474

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1473

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16658,.truncation 4⟩, ⟨24003,.truncation 2⟩, ⟨24349,.fallback⟩, ⟨30093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20506,.truncation 3⟩, ⟨27048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16657,.truncation 4⟩, ⟨22821,.truncation 2⟩, ⟨24003,.neighbor⟩, ⟨24349,.truncation 2⟩, ⟨30893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19309,.truncation 3⟩, ⟨19310,.neighbor⟩, ⟨19312,.truncation 3⟩, ⟨20506,.neighbor⟩, ⟨26662,.truncation 1⟩, ⟨27048,.neighbor⟩, ⟨27848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16657,.truncation 4⟩, ⟨22821,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19297,.truncation 3⟩, ⟨20506,.neighbor⟩, ⟨26662,.truncation 1⟩, ⟨27848,.neighbor⟩, ⟨28192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16657,.truncation 4⟩, ⟨22821,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19171,.truncation 3⟩, ⟨19175,.neighbor⟩, ⟨19176,.truncation 3⟩, ⟨20506,.neighbor⟩, ⟨26662,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(24003,24349)]
  | _, _ => []

end Stage1473

namespace Stage1474

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16641,.truncation 4⟩, ⟨23991,.truncation 2⟩, ⟨24340,.fallback⟩, ⟨30089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20493,.truncation 3⟩, ⟨27040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16640,.truncation 4⟩, ⟨22809,.truncation 2⟩, ⟨23991,.neighbor⟩, ⟨24341,.truncation 2⟩, ⟨30889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19297,.truncation 3⟩, ⟨20493,.neighbor⟩, ⟨26654,.truncation 1⟩, ⟨27040,.neighbor⟩, ⟨27840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16639,.truncation 4⟩, ⟨22809,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19282,.truncation 3⟩, ⟨20493,.neighbor⟩, ⟨26654,.truncation 1⟩, ⟨27840,.neighbor⟩, ⟨28186,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16638,.truncation 4⟩, ⟨22809,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19155,.truncation 3⟩, ⟨19158,.neighbor⟩, ⟨19159,.truncation 3⟩, ⟨19160,.neighbor⟩, ⟨19161,.truncation 3⟩, ⟨19167,.neighbor⟩, ⟨19169,.truncation 3⟩, ⟨20493,.neighbor⟩, ⟨26654,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23991,24340)]
  | _, _ => []

end Stage1474

private def plans : List QuadraticPlan := [⟨⟨Stage1473.overrides,Stage1473.pieces⟩,Stage1473.quadraticRuns⟩, ⟨⟨Stage1474.overrides,Stage1474.pieces⟩,Stage1474.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1474 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3845 (ordinaryHeadBands% 3845,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1472 Rebate800OrdinaryScanReads1470To1472.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1472<headSlot k) (high : headSlot k≤1474) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1473 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1474 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1473=3845 by decide +kernel] at lower
  rw [show firstHeadScore 1474=3849 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3845≤k := lower.trans starts
  have beforeEnd : k<3857 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1472 1474
    Rebate800OrdinaryScanReads1470To1472.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1472To1474

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1474To1476

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1475

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16625,.truncation 4⟩, ⟨23979,.truncation 2⟩, ⟨24331,.fallback⟩, ⟨30085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20478,.truncation 3⟩, ⟨27032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16624,.truncation 4⟩, ⟨22797,.truncation 2⟩, ⟨23979,.neighbor⟩, ⟨24331,.truncation 2⟩, ⟨30885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19281,.truncation 3⟩, ⟨20478,.neighbor⟩, ⟨26646,.truncation 1⟩, ⟨27032,.neighbor⟩, ⟨27832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16623,.truncation 4⟩, ⟨22797,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19266,.truncation 3⟩, ⟨20478,.neighbor⟩, ⟨26646,.truncation 1⟩, ⟨27832,.neighbor⟩, ⟨28182,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16622,.truncation 4⟩, ⟨22797,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19139,.truncation 3⟩, ⟨19140,.neighbor⟩, ⟨19141,.truncation 3⟩, ⟨19142,.neighbor⟩, ⟨19152,.truncation 3⟩, ⟨20478,.neighbor⟩, ⟨26646,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23979,24331)]
  | _, _ => []

end Stage1475

namespace Stage1476

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16605,.truncation 4⟩, ⟨23967,.truncation 2⟩, ⟨24320,.fallback⟩, ⟨30081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20465,.truncation 3⟩, ⟨27024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16605,.truncation 4⟩, ⟨22785,.truncation 2⟩, ⟨23967,.neighbor⟩, ⟨24321,.truncation 2⟩, ⟨30881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19266,.truncation 3⟩, ⟨20465,.neighbor⟩, ⟨26638,.truncation 1⟩, ⟨27024,.neighbor⟩, ⟨27824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16605,.truncation 4⟩, ⟨22785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19250,.truncation 3⟩, ⟨20465,.neighbor⟩, ⟨26638,.truncation 1⟩, ⟨27824,.neighbor⟩, ⟨28176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16605,.truncation 4⟩, ⟨22785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19137,.truncation 3⟩, ⟨20465,.neighbor⟩, ⟨26638,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23967,24320)]
  | _, _ => []

end Stage1476

private def plans : List QuadraticPlan := [⟨⟨Stage1475.overrides,Stage1475.pieces⟩,Stage1475.quadraticRuns⟩, ⟨⟨Stage1476.overrides,Stage1476.pieces⟩,Stage1476.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1476 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3853 (ordinaryHeadBands% 3853,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1474 Rebate800OrdinaryScanReads1472To1474.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1474<headSlot k) (high : headSlot k≤1476) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1475 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1476 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1475=3853 by decide +kernel] at lower
  rw [show firstHeadScore 1476=3857 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3853≤k := lower.trans starts
  have beforeEnd : k<3865 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1474 1476
    Rebate800OrdinaryScanReads1472To1474.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1474To1476

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1476To1478

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1477

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16589,.truncation 4⟩, ⟨23955,.truncation 2⟩, ⟨24312,.fallback⟩, ⟨30077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20453,.truncation 3⟩, ⟨27016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16588,.truncation 4⟩, ⟨22773,.truncation 2⟩, ⟨23955,.neighbor⟩, ⟨24313,.truncation 2⟩, ⟨30877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19250,.truncation 3⟩, ⟨20453,.neighbor⟩, ⟨26630,.truncation 1⟩, ⟨27016,.neighbor⟩, ⟨27816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16587,.truncation 4⟩, ⟨22773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19235,.truncation 3⟩, ⟨20453,.neighbor⟩, ⟨26630,.truncation 1⟩, ⟨27816,.neighbor⟩, ⟨28170,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16586,.truncation 4⟩, ⟨22773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19117,.truncation 3⟩, ⟨19118,.neighbor⟩, ⟨19121,.truncation 3⟩, ⟨20453,.neighbor⟩, ⟨26630,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23955,24312)]
  | _, _ => []

end Stage1477

namespace Stage1478

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16573,.truncation 4⟩, ⟨23943,.truncation 2⟩, ⟨24303,.fallback⟩, ⟨30073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20438,.truncation 3⟩, ⟨27008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16572,.truncation 4⟩, ⟨22761,.truncation 2⟩, ⟨23943,.neighbor⟩, ⟨24303,.truncation 2⟩, ⟨30873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19234,.truncation 3⟩, ⟨20438,.neighbor⟩, ⟨26622,.truncation 1⟩, ⟨27008,.neighbor⟩, ⟨27808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16571,.truncation 4⟩, ⟨22761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19219,.truncation 3⟩, ⟨20438,.neighbor⟩, ⟨26622,.truncation 1⟩, ⟨27808,.neighbor⟩, ⟨28166,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16570,.truncation 4⟩, ⟨22761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19105,.truncation 3⟩, ⟨20438,.neighbor⟩, ⟨26622,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23943,24303)]
  | _, _ => []

end Stage1478

private def plans : List QuadraticPlan := [⟨⟨Stage1477.overrides,Stage1477.pieces⟩,Stage1477.quadraticRuns⟩, ⟨⟨Stage1478.overrides,Stage1478.pieces⟩,Stage1478.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1478 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3861 (ordinaryHeadBands% 3861,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1476 Rebate800OrdinaryScanReads1474To1476.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1476<headSlot k) (high : headSlot k≤1478) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1477 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1478 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1477=3861 by decide +kernel] at lower
  rw [show firstHeadScore 1478=3865 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3861≤k := lower.trans starts
  have beforeEnd : k<3873 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1476 1478
    Rebate800OrdinaryScanReads1474To1476.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1476To1478

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1478To1480

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1479

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16553,.truncation 4⟩, ⟨23931,.truncation 2⟩, ⟨24292,.fallback⟩, ⟨30069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20425,.truncation 3⟩, ⟨27000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16553,.truncation 4⟩, ⟨22749,.truncation 2⟩, ⟨23931,.neighbor⟩, ⟨24293,.truncation 2⟩, ⟨30869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19219,.truncation 3⟩, ⟨20425,.neighbor⟩, ⟨26614,.truncation 1⟩, ⟨27000,.neighbor⟩, ⟨27800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16553,.truncation 4⟩, ⟨22749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19203,.truncation 3⟩, ⟨19211,.neighbor⟩, ⟨19212,.truncation 3⟩, ⟨19213,.neighbor⟩, ⟨19214,.truncation 3⟩, ⟨20425,.neighbor⟩, ⟨26614,.truncation 1⟩, ⟨27800,.neighbor⟩, ⟨28160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16553,.truncation 4⟩, ⟨22749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19089,.truncation 3⟩, ⟨20425,.neighbor⟩, ⟨26614,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23931,24292)]
  | _, _ => []

end Stage1479

namespace Stage1480

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16537,.truncation 4⟩, ⟨23919,.truncation 2⟩, ⟨24284,.fallback⟩, ⟨30065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20413,.truncation 3⟩, ⟨26992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16536,.truncation 4⟩, ⟨22737,.truncation 2⟩, ⟨23919,.neighbor⟩, ⟨24285,.truncation 2⟩, ⟨30865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19203,.truncation 3⟩, ⟨20413,.neighbor⟩, ⟨26606,.truncation 1⟩, ⟨26992,.neighbor⟩, ⟨27792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨16535,.truncation 4⟩, ⟨22737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨19189,.truncation 3⟩, ⟨19190,.neighbor⟩, ⟨19199,.truncation 3⟩, ⟨20413,.neighbor⟩, ⟨26606,.truncation 1⟩, ⟨27792,.neighbor⟩, ⟨28154,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨16534,.truncation 4⟩, ⟨22737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨19073,.truncation 3⟩, ⟨20413,.neighbor⟩, ⟨26606,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(23919,24284)]
  | _, _ => []

end Stage1480

private def plans : List QuadraticPlan := [⟨⟨Stage1479.overrides,Stage1479.pieces⟩,Stage1479.quadraticRuns⟩, ⟨⟨Stage1480.overrides,Stage1480.pieces⟩,Stage1480.quadraticRuns⟩]

def packed := Rebate800OrdinaryBoundary1480.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3869 (ordinaryHeadBands% 3869,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1478 Rebate800OrdinaryScanReads1476To1478.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1478<headSlot k) (high : headSlot k≤1480) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1479 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1480 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1479=3869 by decide +kernel] at lower
  rw [show firstHeadScore 1480=3873 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3869≤k := lower.trans starts
  have beforeEnd : k<3881 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1478 1480
    Rebate800OrdinaryScanReads1476To1478.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1478To1480

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1448To1480

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1448 1480 Rebate800OrdinaryBoundary1448.packed Rebate800OrdinaryBoundary1480.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1448To1450.block).append Rebate800OrdinaryScanReads1450To1452.block).append Rebate800OrdinaryScanReads1452To1454.block).append Rebate800OrdinaryScanReads1454To1456.block).append Rebate800OrdinaryScanReads1456To1458.block).append Rebate800OrdinaryScanReads1458To1460.block).append Rebate800OrdinaryScanReads1460To1462.block).append Rebate800OrdinaryScanReads1462To1464.block).append Rebate800OrdinaryScanReads1464To1466.block).append Rebate800OrdinaryScanReads1466To1468.block).append Rebate800OrdinaryScanReads1468To1470.block).append Rebate800OrdinaryScanReads1470To1472.block).append Rebate800OrdinaryScanReads1472To1474.block).append Rebate800OrdinaryScanReads1474To1476.block).append Rebate800OrdinaryScanReads1476To1478.block).append Rebate800OrdinaryScanReads1478To1480.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1448To1480
