import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1576
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1608

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1576To1578

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1577

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14856,.truncation 4⟩, ⟨22755,.truncation 2⟩, ⟨23379,.fallback⟩, ⟨29677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19119,.truncation 3⟩, ⟨26216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14855,.truncation 4⟩, ⟨21574,.truncation 2⟩, ⟨22755,.neighbor⟩, ⟨23379,.truncation 2⟩, ⟨30477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17875,.truncation 3⟩, ⟨19119,.neighbor⟩, ⟨25831,.truncation 1⟩, ⟨26216,.neighbor⟩, ⟨27016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14853,.truncation 4⟩, ⟨21574,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17845,.truncation 3⟩, ⟨17848,.neighbor⟩, ⟨17849,.truncation 3⟩, ⟨17850,.neighbor⟩, ⟨17851,.truncation 3⟩, ⟨17855,.neighbor⟩, ⟨17856,.truncation 3⟩, ⟨19119,.neighbor⟩, ⟨25831,.truncation 1⟩, ⟨27016,.neighbor⟩, ⟨27639,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21574,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17636,.truncation 3⟩, ⟨19119,.neighbor⟩, ⟨25831,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22755,23379)]
  | _, _ => []

end Stage1577

namespace Stage1578

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14837,.truncation 4⟩, ⟨22743,.truncation 2⟩, ⟨23370,.fallback⟩, ⟨29673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19107,.truncation 3⟩, ⟨26208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14837,.truncation 4⟩, ⟨21562,.truncation 2⟩, ⟨22743,.neighbor⟩, ⟨23371,.truncation 2⟩, ⟨30473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17860,.truncation 3⟩, ⟨19107,.neighbor⟩, ⟨25823,.truncation 1⟩, ⟨26208,.neighbor⟩, ⟨27008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14837,.truncation 4⟩, ⟨21562,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17837,.truncation 3⟩, ⟨17838,.neighbor⟩, ⟨17842,.truncation 3⟩, ⟨19107,.neighbor⟩, ⟨25823,.truncation 1⟩, ⟨27008,.neighbor⟩, ⟨27632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21562,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17620,.truncation 3⟩, ⟨19107,.neighbor⟩, ⟨25823,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22743,23370)]
  | _, _ => []

end Stage1578

private def plans : List QuadraticPlan := [⟨⟨Stage1577.overrides,Stage1577.pieces⟩,Stage1577.quadraticRuns⟩, ⟨⟨Stage1578.overrides,Stage1578.pieces⟩,Stage1578.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1578 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4261 (ordinaryHeadBands% 4261,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1576 Rebate800OrdinaryBoundary1576.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1576<headSlot k) (high : headSlot k≤1578) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1577 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1578 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1577=4261 by decide +kernel] at lower
  rw [show firstHeadScore 1578=4265 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4261≤k := lower.trans starts
  have beforeEnd : k<4273 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1576 1578
    Rebate800OrdinaryBoundary1576.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1576To1578

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1578To1580

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1579

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14820,.truncation 4⟩, ⟨22731,.truncation 2⟩, ⟨23362,.fallback⟩, ⟨29669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19094,.truncation 3⟩, ⟨26200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14819,.truncation 4⟩, ⟨21550,.truncation 2⟩, ⟨22731,.neighbor⟩, ⟨23363,.truncation 2⟩, ⟨30469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17845,.truncation 3⟩, ⟨17848,.neighbor⟩, ⟨17849,.truncation 3⟩, ⟨19094,.neighbor⟩, ⟨25815,.truncation 1⟩, ⟨26200,.neighbor⟩, ⟨27000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14818,.truncation 4⟩, ⟨21550,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17814,.truncation 3⟩, ⟨17815,.neighbor⟩, ⟨17816,.truncation 3⟩, ⟨17817,.neighbor⟩, ⟨17821,.truncation 3⟩, ⟨17825,.neighbor⟩, ⟨17826,.truncation 3⟩, ⟨19094,.neighbor⟩, ⟨25815,.truncation 1⟩, ⟨27000,.neighbor⟩, ⟨27628,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21550,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17603,.truncation 3⟩, ⟨19094,.neighbor⟩, ⟨25815,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22731,23362)]
  | _, _ => []

end Stage1579

namespace Stage1580

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14804,.truncation 4⟩, ⟨22719,.truncation 2⟩, ⟨23351,.fallback⟩, ⟨29665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19080,.truncation 3⟩, ⟨26192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14803,.truncation 4⟩, ⟨21538,.truncation 2⟩, ⟨22719,.neighbor⟩, ⟨23351,.truncation 2⟩, ⟨30465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17837,.truncation 3⟩, ⟨17838,.neighbor⟩, ⟨17839,.truncation 3⟩, ⟨17840,.neighbor⟩, ⟨17842,.truncation 3⟩, ⟨19080,.neighbor⟩, ⟨25807,.truncation 1⟩, ⟨26192,.neighbor⟩, ⟨26992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14801,.truncation 4⟩, ⟨21538,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17811,.truncation 3⟩, ⟨19080,.neighbor⟩, ⟨25807,.truncation 1⟩, ⟨26992,.neighbor⟩, ⟨27624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21538,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17588,.truncation 3⟩, ⟨19080,.neighbor⟩, ⟨25807,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22719,23351)]
  | _, _ => []

end Stage1580

private def plans : List QuadraticPlan := [⟨⟨Stage1579.overrides,Stage1579.pieces⟩,Stage1579.quadraticRuns⟩, ⟨⟨Stage1580.overrides,Stage1580.pieces⟩,Stage1580.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1580 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4269 (ordinaryHeadBands% 4269,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1578 Rebate800OrdinaryScanReads1576To1578.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1578<headSlot k) (high : headSlot k≤1580) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1579 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1580 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1579=4269 by decide +kernel] at lower
  rw [show firstHeadScore 1580=4273 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4269≤k := lower.trans starts
  have beforeEnd : k<4281 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1578 1580
    Rebate800OrdinaryScanReads1576To1578.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1578To1580

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1580To1582

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1581

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14785,.truncation 4⟩, ⟨22707,.truncation 2⟩, ⟨23342,.fallback⟩, ⟨29661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19067,.truncation 3⟩, ⟨26184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14785,.truncation 4⟩, ⟨21526,.truncation 2⟩, ⟨22707,.neighbor⟩, ⟨23343,.truncation 2⟩, ⟨30461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17814,.truncation 3⟩, ⟨17815,.neighbor⟩, ⟨17816,.truncation 3⟩, ⟨17817,.neighbor⟩, ⟨17821,.truncation 3⟩, ⟨19067,.neighbor⟩, ⟨25799,.truncation 1⟩, ⟨26184,.neighbor⟩, ⟨26984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14785,.truncation 4⟩, ⟨21526,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17795,.truncation 3⟩, ⟨19067,.neighbor⟩, ⟨25799,.truncation 1⟩, ⟨26984,.neighbor⟩, ⟨27617,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21526,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17572,.truncation 3⟩, ⟨19067,.neighbor⟩, ⟨25799,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22707,23342)]
  | _, _ => []

end Stage1581

namespace Stage1582

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14769,.truncation 4⟩, ⟨22695,.truncation 2⟩, ⟨23334,.fallback⟩, ⟨29657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19054,.truncation 3⟩, ⟨26176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14767,.truncation 4⟩, ⟨21514,.truncation 2⟩, ⟨22695,.neighbor⟩, ⟨23335,.truncation 2⟩, ⟨30457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17811,.truncation 3⟩, ⟨19054,.neighbor⟩, ⟨25791,.truncation 1⟩, ⟨26176,.neighbor⟩, ⟨26976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14766,.truncation 4⟩, ⟨21514,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17780,.truncation 3⟩, ⟨19054,.neighbor⟩, ⟨25791,.truncation 1⟩, ⟨26976,.neighbor⟩, ⟨27612,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21514,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17557,.truncation 3⟩, ⟨19054,.neighbor⟩, ⟨25791,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22695,23334)]
  | _, _ => []

end Stage1582

private def plans : List QuadraticPlan := [⟨⟨Stage1581.overrides,Stage1581.pieces⟩,Stage1581.quadraticRuns⟩, ⟨⟨Stage1582.overrides,Stage1582.pieces⟩,Stage1582.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1582 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4277 (ordinaryHeadBands% 4277,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1580 Rebate800OrdinaryScanReads1578To1580.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1580<headSlot k) (high : headSlot k≤1582) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1581 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1582 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1581=4277 by decide +kernel] at lower
  rw [show firstHeadScore 1582=4281 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4277≤k := lower.trans starts
  have beforeEnd : k<4289 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1580 1582
    Rebate800OrdinaryScanReads1578To1580.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1580To1582

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1582To1584

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1583

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14752,.truncation 4⟩, ⟨22683,.truncation 2⟩, ⟨23323,.fallback⟩, ⟨29653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19040,.truncation 3⟩, ⟨26168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14751,.truncation 4⟩, ⟨21502,.truncation 2⟩, ⟨22683,.neighbor⟩, ⟨23324,.truncation 2⟩, ⟨30453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17795,.truncation 3⟩, ⟨19040,.neighbor⟩, ⟨25783,.truncation 1⟩, ⟨26168,.neighbor⟩, ⟨26968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14750,.truncation 4⟩, ⟨21502,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17765,.truncation 3⟩, ⟨19040,.neighbor⟩, ⟨25783,.truncation 1⟩, ⟨26968,.neighbor⟩, ⟨27608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21502,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17541,.truncation 3⟩, ⟨17551,.neighbor⟩, ⟨17552,.truncation 3⟩, ⟨19040,.neighbor⟩, ⟨25783,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22683,23323)]
  | _, _ => []

end Stage1583

namespace Stage1584

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14733,.truncation 4⟩, ⟨22671,.truncation 2⟩, ⟨23314,.fallback⟩, ⟨29649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19028,.truncation 3⟩, ⟨26160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14733,.truncation 4⟩, ⟨21490,.truncation 2⟩, ⟨22671,.neighbor⟩, ⟨23315,.truncation 2⟩, ⟨30449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17780,.truncation 3⟩, ⟨19028,.neighbor⟩, ⟨25775,.truncation 1⟩, ⟨26160,.neighbor⟩, ⟨26960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14733,.truncation 4⟩, ⟨21490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17750,.truncation 3⟩, ⟨17752,.neighbor⟩, ⟨17754,.truncation 3⟩, ⟨17756,.neighbor⟩, ⟨17757,.truncation 3⟩, ⟨17758,.neighbor⟩, ⟨17760,.truncation 3⟩, ⟨17761,.neighbor⟩, ⟨17762,.truncation 3⟩, ⟨19028,.neighbor⟩, ⟨25775,.truncation 1⟩, ⟨26960,.neighbor⟩, ⟨27601,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21490,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17525,.truncation 3⟩, ⟨17526,.neighbor⟩, ⟨17527,.truncation 3⟩, ⟨17531,.neighbor⟩, ⟨17533,.truncation 3⟩, ⟨17534,.neighbor⟩, ⟨17535,.truncation 3⟩, ⟨19028,.neighbor⟩, ⟨25775,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22671,23314)]
  | _, _ => []

end Stage1584

private def plans : List QuadraticPlan := [⟨⟨Stage1583.overrides,Stage1583.pieces⟩,Stage1583.quadraticRuns⟩, ⟨⟨Stage1584.overrides,Stage1584.pieces⟩,Stage1584.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1584 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4285 (ordinaryHeadBands% 4285,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1582 Rebate800OrdinaryScanReads1580To1582.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1582<headSlot k) (high : headSlot k≤1584) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1583 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1584 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1583=4285 by decide +kernel] at lower
  rw [show firstHeadScore 1584=4289 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4285≤k := lower.trans starts
  have beforeEnd : k<4297 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1582 1584
    Rebate800OrdinaryScanReads1580To1582.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1582To1584

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1584To1586

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1585

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14717,.truncation 4⟩, ⟨22659,.truncation 2⟩, ⟨23306,.fallback⟩, ⟨29645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19014,.truncation 3⟩, ⟨26152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14715,.truncation 4⟩, ⟨21479,.truncation 2⟩, ⟨22659,.neighbor⟩, ⟨23307,.truncation 2⟩, ⟨30445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17765,.truncation 3⟩, ⟨17766,.neighbor⟩, ⟨17767,.truncation 3⟩, ⟨17770,.neighbor⟩, ⟨17771,.truncation 3⟩, ⟨19014,.neighbor⟩, ⟨25767,.truncation 1⟩, ⟨26152,.neighbor⟩, ⟨26952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14714,.truncation 4⟩, ⟨21479,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17746,.truncation 3⟩, ⟨19014,.neighbor⟩, ⟨25767,.truncation 1⟩, ⟨26952,.neighbor⟩, ⟨27597,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21479,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17510,.truncation 3⟩, ⟨17511,.neighbor⟩, ⟨17523,.truncation 3⟩, ⟨19014,.neighbor⟩, ⟨25767,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22659,23306)]
  | _, _ => []

end Stage1585

namespace Stage1586

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14701,.truncation 4⟩, ⟨22647,.truncation 2⟩, ⟨23295,.fallback⟩, ⟨29641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19000,.truncation 3⟩, ⟨26144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14699,.truncation 4⟩, ⟨21467,.truncation 2⟩, ⟨22647,.neighbor⟩, ⟨23296,.truncation 2⟩, ⟨30441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17750,.truncation 3⟩, ⟨17751,.neighbor⟩, ⟨17760,.truncation 3⟩, ⟨17761,.neighbor⟩, ⟨17762,.truncation 3⟩, ⟨19000,.neighbor⟩, ⟨25760,.truncation 1⟩, ⟨26144,.neighbor⟩, ⟨26944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14698,.truncation 4⟩, ⟨21467,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17726,.truncation 3⟩, ⟨17727,.neighbor⟩, ⟨17729,.truncation 3⟩, ⟨17730,.neighbor⟩, ⟨17731,.truncation 3⟩, ⟨19000,.neighbor⟩, ⟨25760,.truncation 1⟩, ⟨26944,.neighbor⟩, ⟨27592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21467,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17506,.truncation 3⟩, ⟨19000,.neighbor⟩, ⟨25760,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22647,23295)]
  | _, _ => []

end Stage1586

private def plans : List QuadraticPlan := [⟨⟨Stage1585.overrides,Stage1585.pieces⟩,Stage1585.quadraticRuns⟩, ⟨⟨Stage1586.overrides,Stage1586.pieces⟩,Stage1586.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1586 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4293 (ordinaryHeadBands% 4293,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1584 Rebate800OrdinaryScanReads1582To1584.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1584<headSlot k) (high : headSlot k≤1586) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1585 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1586 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1585=4293 by decide +kernel] at lower
  rw [show firstHeadScore 1586=4297 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4293≤k := lower.trans starts
  have beforeEnd : k<4305 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1584 1586
    Rebate800OrdinaryScanReads1582To1584.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1584To1586

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1586To1588

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1587

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14681,.truncation 4⟩, ⟨22635,.truncation 2⟩, ⟨23287,.fallback⟩, ⟨29637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18988,.truncation 3⟩, ⟨26136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14681,.truncation 4⟩, ⟨21455,.truncation 2⟩, ⟨22635,.neighbor⟩, ⟨23288,.truncation 2⟩, ⟨30437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17746,.truncation 3⟩, ⟨18988,.neighbor⟩, ⟨25752,.truncation 1⟩, ⟨26136,.neighbor⟩, ⟨26936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14681,.truncation 4⟩, ⟨21455,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17715,.truncation 3⟩, ⟨18988,.neighbor⟩, ⟨25752,.truncation 1⟩, ⟨26936,.neighbor⟩, ⟨27585,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21455,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17486,.truncation 3⟩, ⟨17487,.neighbor⟩, ⟨17491,.truncation 3⟩, ⟨18988,.neighbor⟩, ⟨25752,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22635,23287)]
  | _, _ => []

end Stage1587

namespace Stage1588

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14665,.truncation 4⟩, ⟨22623,.truncation 2⟩, ⟨23279,.fallback⟩, ⟨29633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18974,.truncation 3⟩, ⟨26128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14664,.truncation 4⟩, ⟨21443,.truncation 2⟩, ⟨22623,.neighbor⟩, ⟨23279,.truncation 2⟩, ⟨30433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17731,.truncation 3⟩, ⟨18974,.neighbor⟩, ⟨25744,.truncation 1⟩, ⟨26128,.neighbor⟩, ⟨26928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14662,.truncation 4⟩, ⟨21443,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17700,.truncation 3⟩, ⟨18974,.neighbor⟩, ⟨25744,.truncation 1⟩, ⟨26928,.neighbor⟩, ⟨27581,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21443,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17475,.truncation 3⟩, ⟨18974,.neighbor⟩, ⟨25744,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22623,23279)]
  | _, _ => []

end Stage1588

private def plans : List QuadraticPlan := [⟨⟨Stage1587.overrides,Stage1587.pieces⟩,Stage1587.quadraticRuns⟩, ⟨⟨Stage1588.overrides,Stage1588.pieces⟩,Stage1588.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1588 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4301 (ordinaryHeadBands% 4301,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1586 Rebate800OrdinaryScanReads1584To1586.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1586<headSlot k) (high : headSlot k≤1588) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1587 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1588 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1587=4301 by decide +kernel] at lower
  rw [show firstHeadScore 1588=4305 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4301≤k := lower.trans starts
  have beforeEnd : k<4313 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1586 1588
    Rebate800OrdinaryScanReads1584To1586.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1586To1588

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1588To1590

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1589

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14649,.truncation 4⟩, ⟨22611,.truncation 2⟩, ⟨23267,.fallback⟩, ⟨29629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18960,.truncation 3⟩, ⟨26120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14647,.truncation 4⟩, ⟨21431,.truncation 2⟩, ⟨22611,.neighbor⟩, ⟨23268,.truncation 2⟩, ⟨30429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17715,.truncation 3⟩, ⟨18960,.neighbor⟩, ⟨25736,.truncation 1⟩, ⟨26120,.neighbor⟩, ⟨26920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14646,.truncation 4⟩, ⟨21431,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17684,.truncation 3⟩, ⟨18960,.neighbor⟩, ⟨25736,.truncation 1⟩, ⟨26920,.neighbor⟩, ⟨27576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21431,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17459,.truncation 3⟩, ⟨18960,.neighbor⟩, ⟨25736,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22611,23267)]
  | _, _ => []

end Stage1589

namespace Stage1590

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14630,.truncation 4⟩, ⟨22599,.truncation 2⟩, ⟨23259,.fallback⟩, ⟨29625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18948,.truncation 3⟩, ⟨26112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14629,.truncation 4⟩, ⟨21419,.truncation 2⟩, ⟨22599,.neighbor⟩, ⟨23260,.truncation 2⟩, ⟨30425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17700,.truncation 3⟩, ⟨18948,.neighbor⟩, ⟨25728,.truncation 1⟩, ⟨26112,.neighbor⟩, ⟨26912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14629,.truncation 4⟩, ⟨21419,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17669,.truncation 3⟩, ⟨17675,.neighbor⟩, ⟨17676,.truncation 3⟩, ⟨17680,.neighbor⟩, ⟨17681,.truncation 3⟩, ⟨18948,.neighbor⟩, ⟨25728,.truncation 1⟩, ⟨26912,.neighbor⟩, ⟨27569,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21419,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17444,.truncation 3⟩, ⟨18948,.neighbor⟩, ⟨25728,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22599,23259)]
  | _, _ => []

end Stage1590

private def plans : List QuadraticPlan := [⟨⟨Stage1589.overrides,Stage1589.pieces⟩,Stage1589.quadraticRuns⟩, ⟨⟨Stage1590.overrides,Stage1590.pieces⟩,Stage1590.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1590 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4309 (ordinaryHeadBands% 4309,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1588 Rebate800OrdinaryScanReads1586To1588.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1588<headSlot k) (high : headSlot k≤1590) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1589 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1590 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1589=4309 by decide +kernel] at lower
  rw [show firstHeadScore 1590=4313 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4309≤k := lower.trans starts
  have beforeEnd : k<4321 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1588 1590
    Rebate800OrdinaryScanReads1586To1588.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1588To1590

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1590To1592

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1591

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14613,.truncation 4⟩, ⟨22587,.truncation 2⟩, ⟨23251,.fallback⟩, ⟨29621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18934,.truncation 3⟩, ⟨26104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14612,.truncation 4⟩, ⟨21407,.truncation 2⟩, ⟨22587,.neighbor⟩, ⟨23251,.truncation 2⟩, ⟨30421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17685,.truncation 3⟩, ⟨18934,.neighbor⟩, ⟨25720,.truncation 1⟩, ⟨26104,.neighbor⟩, ⟨26904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14610,.truncation 4⟩, ⟨21407,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17654,.truncation 3⟩, ⟨17656,.neighbor⟩, ⟨17657,.truncation 3⟩, ⟨17658,.neighbor⟩, ⟨17660,.truncation 3⟩, ⟨17663,.neighbor⟩, ⟨17664,.truncation 3⟩, ⟨17665,.neighbor⟩, ⟨17666,.truncation 3⟩, ⟨18934,.neighbor⟩, ⟨25720,.truncation 1⟩, ⟨26904,.neighbor⟩, ⟨27565,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21407,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17428,.truncation 3⟩, ⟨18934,.neighbor⟩, ⟨25720,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22587,23251)]
  | _, _ => []

end Stage1591

namespace Stage1592

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14597,.truncation 4⟩, ⟨22575,.truncation 2⟩, ⟨23240,.fallback⟩, ⟨29617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18921,.truncation 3⟩, ⟨26096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14596,.truncation 4⟩, ⟨21395,.truncation 2⟩, ⟨22575,.neighbor⟩, ⟨23241,.truncation 2⟩, ⟨30417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17669,.truncation 3⟩, ⟨17671,.neighbor⟩, ⟨17672,.truncation 3⟩, ⟨17674,.neighbor⟩, ⟨17677,.truncation 3⟩, ⟨17679,.neighbor⟩, ⟨17681,.truncation 3⟩, ⟨18921,.neighbor⟩, ⟨25712,.truncation 1⟩, ⟨26096,.neighbor⟩, ⟨26896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14594,.truncation 4⟩, ⟨21395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17651,.truncation 3⟩, ⟨18921,.neighbor⟩, ⟨25712,.truncation 1⟩, ⟨26896,.neighbor⟩, ⟨27560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17413,.truncation 3⟩, ⟨18921,.neighbor⟩, ⟨25712,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22575,23240)]
  | _, _ => []

end Stage1592

private def plans : List QuadraticPlan := [⟨⟨Stage1591.overrides,Stage1591.pieces⟩,Stage1591.quadraticRuns⟩, ⟨⟨Stage1592.overrides,Stage1592.pieces⟩,Stage1592.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1592 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4317 (ordinaryHeadBands% 4317,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1590 Rebate800OrdinaryScanReads1588To1590.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1590<headSlot k) (high : headSlot k≤1592) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1591 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1592 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1591=4317 by decide +kernel] at lower
  rw [show firstHeadScore 1592=4321 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4317≤k := lower.trans starts
  have beforeEnd : k<4329 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1590 1592
    Rebate800OrdinaryScanReads1588To1590.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1590To1592

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1592To1594

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1593

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14578,.truncation 4⟩, ⟨22563,.truncation 2⟩, ⟨23231,.fallback⟩, ⟨29613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18909,.truncation 3⟩, ⟨26088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14577,.truncation 4⟩, ⟨21383,.truncation 2⟩, ⟨22563,.neighbor⟩, ⟨23232,.truncation 2⟩, ⟨30413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17662,.truncation 3⟩, ⟨17663,.neighbor⟩, ⟨17667,.truncation 3⟩, ⟨18909,.neighbor⟩, ⟨25704,.truncation 1⟩, ⟨26088,.neighbor⟩, ⟨26888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14577,.truncation 4⟩, ⟨21383,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17635,.truncation 3⟩, ⟨18909,.neighbor⟩, ⟨25704,.truncation 1⟩, ⟨26888,.neighbor⟩, ⟨27554,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21383,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17396,.truncation 3⟩, ⟨18909,.neighbor⟩, ⟨25704,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22563,23231)]
  | _, _ => []

end Stage1593

namespace Stage1594

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14562,.truncation 4⟩, ⟨22551,.truncation 2⟩, ⟨23223,.fallback⟩, ⟨29609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18894,.truncation 3⟩, ⟨26080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14560,.truncation 4⟩, ⟨21371,.truncation 2⟩, ⟨22551,.neighbor⟩, ⟨23223,.truncation 2⟩, ⟨30409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17651,.truncation 3⟩, ⟨18894,.neighbor⟩, ⟨25696,.truncation 1⟩, ⟨26080,.neighbor⟩, ⟨26880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14559,.truncation 4⟩, ⟨21371,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17619,.truncation 3⟩, ⟨18894,.neighbor⟩, ⟨25696,.truncation 1⟩, ⟨26880,.neighbor⟩, ⟨27550,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21371,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17380,.truncation 3⟩, ⟨18894,.neighbor⟩, ⟨25696,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22551,23223)]
  | _, _ => []

end Stage1594

private def plans : List QuadraticPlan := [⟨⟨Stage1593.overrides,Stage1593.pieces⟩,Stage1593.quadraticRuns⟩, ⟨⟨Stage1594.overrides,Stage1594.pieces⟩,Stage1594.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1594 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4325 (ordinaryHeadBands% 4325,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1592 Rebate800OrdinaryScanReads1590To1592.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1592<headSlot k) (high : headSlot k≤1594) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1593 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1594 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1593=4325 by decide +kernel] at lower
  rw [show firstHeadScore 1594=4329 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4325≤k := lower.trans starts
  have beforeEnd : k<4337 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1592 1594
    Rebate800OrdinaryScanReads1590To1592.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1592To1594

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1594To1596

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1595

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14545,.truncation 4⟩, ⟨22539,.truncation 2⟩, ⟨23212,.fallback⟩, ⟨29605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18881,.truncation 3⟩, ⟨26072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14544,.truncation 4⟩, ⟨21359,.truncation 2⟩, ⟨22539,.neighbor⟩, ⟨23213,.truncation 2⟩, ⟨30405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17636,.truncation 3⟩, ⟨18881,.neighbor⟩, ⟨25688,.truncation 1⟩, ⟨26072,.neighbor⟩, ⟨26872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14542,.truncation 4⟩, ⟨21359,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17604,.truncation 3⟩, ⟨18881,.neighbor⟩, ⟨25688,.truncation 1⟩, ⟨26872,.neighbor⟩, ⟨27544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21359,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17366,.truncation 3⟩, ⟨17367,.neighbor⟩, ⟨17369,.truncation 3⟩, ⟨18881,.neighbor⟩, ⟨25688,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22539,23212)]
  | _, _ => []

end Stage1595

namespace Stage1596

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14526,.truncation 4⟩, ⟨22527,.truncation 2⟩, ⟨23204,.fallback⟩, ⟨29601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18869,.truncation 3⟩, ⟨26064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14525,.truncation 4⟩, ⟨21347,.truncation 2⟩, ⟨22527,.neighbor⟩, ⟨23205,.truncation 2⟩, ⟨30401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17620,.truncation 3⟩, ⟨18869,.neighbor⟩, ⟨25680,.truncation 1⟩, ⟨26064,.neighbor⟩, ⟨26864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14525,.truncation 4⟩, ⟨21347,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17589,.truncation 3⟩, ⟨18869,.neighbor⟩, ⟨25680,.truncation 1⟩, ⟨26864,.neighbor⟩, ⟨27538,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21347,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨17351,.truncation 3⟩, ⟨17352,.neighbor⟩, ⟨17360,.truncation 3⟩, ⟨17361,.neighbor⟩, ⟨17363,.truncation 3⟩, ⟨18869,.neighbor⟩, ⟨25680,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22527,23204)]
  | _, _ => []

end Stage1596

private def plans : List QuadraticPlan := [⟨⟨Stage1595.overrides,Stage1595.pieces⟩,Stage1595.quadraticRuns⟩, ⟨⟨Stage1596.overrides,Stage1596.pieces⟩,Stage1596.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1596 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4333 (ordinaryHeadBands% 4333,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1594 Rebate800OrdinaryScanReads1592To1594.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1594<headSlot k) (high : headSlot k≤1596) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1595 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1596 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1595=4333 by decide +kernel] at lower
  rw [show firstHeadScore 1596=4337 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4333≤k := lower.trans starts
  have beforeEnd : k<4345 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1594 1596
    Rebate800OrdinaryScanReads1592To1594.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1594To1596

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1596To1598

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1597

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14510,.truncation 4⟩, ⟨22515,.truncation 2⟩, ⟨23195,.fallback⟩, ⟨29597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18854,.truncation 3⟩, ⟨26056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14508,.truncation 4⟩, ⟨21335,.truncation 2⟩, ⟨22515,.neighbor⟩, ⟨23195,.truncation 2⟩, ⟨30397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17604,.truncation 3⟩, ⟨18854,.neighbor⟩, ⟨25672,.truncation 1⟩, ⟨26056,.neighbor⟩, ⟨26856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14507,.truncation 4⟩, ⟨21335,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17572,.truncation 3⟩, ⟨17576,.neighbor⟩, ⟨17578,.truncation 3⟩, ⟨18854,.neighbor⟩, ⟨25672,.truncation 1⟩, ⟨26856,.neighbor⟩, ⟨27534,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21335,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18854,.neighbor⟩, ⟨25672,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22515,23195)]
  | _, _ => []

end Stage1597

namespace Stage1598

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14493,.truncation 4⟩, ⟨22503,.truncation 2⟩, ⟨23184,.fallback⟩, ⟨29593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18841,.truncation 3⟩, ⟨26048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14492,.truncation 4⟩, ⟨21323,.truncation 2⟩, ⟨22503,.neighbor⟩, ⟨23185,.truncation 2⟩, ⟨30393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17589,.truncation 3⟩, ⟨17590,.neighbor⟩, ⟨17594,.truncation 3⟩, ⟨17595,.neighbor⟩, ⟨17597,.truncation 3⟩, ⟨18841,.neighbor⟩, ⟨25664,.truncation 1⟩, ⟨26048,.neighbor⟩, ⟨26848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14491,.truncation 4⟩, ⟨21323,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17565,.truncation 3⟩, ⟨17566,.neighbor⟩, ⟨17567,.truncation 3⟩, ⟨17570,.neighbor⟩, ⟨17571,.truncation 3⟩, ⟨18841,.neighbor⟩, ⟨25664,.truncation 1⟩, ⟨26848,.neighbor⟩, ⟨27528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21323,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18841,.neighbor⟩, ⟨25664,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22503,23184)]
  | _, _ => []

end Stage1598

private def plans : List QuadraticPlan := [⟨⟨Stage1597.overrides,Stage1597.pieces⟩,Stage1597.quadraticRuns⟩, ⟨⟨Stage1598.overrides,Stage1598.pieces⟩,Stage1598.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1598 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4341 (ordinaryHeadBands% 4341,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1596 Rebate800OrdinaryScanReads1594To1596.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1596<headSlot k) (high : headSlot k≤1598) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1597 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1598 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1597=4341 by decide +kernel] at lower
  rw [show firstHeadScore 1598=4345 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4341≤k := lower.trans starts
  have beforeEnd : k<4353 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1596 1598
    Rebate800OrdinaryScanReads1594To1596.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1596To1598

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1598To1600

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1599

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14474,.truncation 4⟩, ⟨22491,.truncation 2⟩, ⟨23176,.fallback⟩, ⟨29589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18829,.truncation 3⟩, ⟨26040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14473,.truncation 4⟩, ⟨21311,.truncation 2⟩, ⟨22491,.neighbor⟩, ⟨23177,.truncation 2⟩, ⟨30389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17581,.truncation 3⟩, ⟨17583,.neighbor⟩, ⟨17584,.truncation 3⟩, ⟨17585,.neighbor⟩, ⟨17587,.truncation 3⟩, ⟨18829,.neighbor⟩, ⟨25656,.truncation 1⟩, ⟨26040,.neighbor⟩, ⟨26840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14473,.truncation 4⟩, ⟨21311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17555,.truncation 3⟩, ⟨18829,.neighbor⟩, ⟨25656,.truncation 1⟩, ⟨26840,.neighbor⟩, ⟨27522,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18829,.neighbor⟩, ⟨25656,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22491,23176)]
  | _, _ => []

end Stage1599

namespace Stage1600

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14458,.truncation 4⟩, ⟨22479,.truncation 2⟩, ⟨23167,.fallback⟩, ⟨29585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18814,.truncation 3⟩, ⟨26032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14457,.truncation 4⟩, ⟨21299,.truncation 2⟩, ⟨22479,.neighbor⟩, ⟨23167,.truncation 2⟩, ⟨30385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17571,.truncation 3⟩, ⟨18814,.neighbor⟩, ⟨25648,.truncation 1⟩, ⟨26032,.neighbor⟩, ⟨26832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14455,.truncation 4⟩, ⟨21299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17538,.truncation 3⟩, ⟨17539,.neighbor⟩, ⟨17540,.truncation 3⟩, ⟨18814,.neighbor⟩, ⟨25648,.truncation 1⟩, ⟨26832,.neighbor⟩, ⟨27518,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18814,.neighbor⟩, ⟨25648,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22479,23167)]
  | _, _ => []

end Stage1600

private def plans : List QuadraticPlan := [⟨⟨Stage1599.overrides,Stage1599.pieces⟩,Stage1599.quadraticRuns⟩, ⟨⟨Stage1600.overrides,Stage1600.pieces⟩,Stage1600.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1600 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4349 (ordinaryHeadBands% 4349,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1598 Rebate800OrdinaryScanReads1596To1598.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1598<headSlot k) (high : headSlot k≤1600) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1599 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1600 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1599=4349 by decide +kernel] at lower
  rw [show firstHeadScore 1600=4353 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4349≤k := lower.trans starts
  have beforeEnd : k<4361 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1598 1600
    Rebate800OrdinaryScanReads1596To1598.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1598To1600

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1600To1602

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1601

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14441,.truncation 4⟩, ⟨22467,.truncation 2⟩, ⟨23157,.fallback⟩, ⟨29581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18802,.truncation 3⟩, ⟨26024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14440,.truncation 4⟩, ⟨21287,.truncation 2⟩, ⟨22467,.neighbor⟩, ⟨23158,.truncation 2⟩, ⟨30381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17555,.truncation 3⟩, ⟨18802,.neighbor⟩, ⟨25640,.truncation 1⟩, ⟨26024,.neighbor⟩, ⟨26824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14439,.truncation 4⟩, ⟨21287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17524,.truncation 3⟩, ⟨18802,.neighbor⟩, ⟨25640,.truncation 1⟩, ⟨26824,.neighbor⟩, ⟨27512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18802,.neighbor⟩, ⟨25640,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22467,23157)]
  | _, _ => []

end Stage1601

namespace Stage1602

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14423,.truncation 4⟩, ⟨22455,.truncation 2⟩, ⟨23148,.fallback⟩, ⟨29577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18790,.truncation 3⟩, ⟨26016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14421,.truncation 4⟩, ⟨21275,.truncation 2⟩, ⟨22455,.neighbor⟩, ⟨23149,.truncation 2⟩, ⟨30377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17540,.truncation 3⟩, ⟨18790,.neighbor⟩, ⟨25632,.truncation 1⟩, ⟨26016,.neighbor⟩, ⟨26816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14421,.truncation 4⟩, ⟨21275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17508,.truncation 3⟩, ⟨18790,.neighbor⟩, ⟨25632,.truncation 1⟩, ⟨26816,.neighbor⟩, ⟨27507,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18790,.neighbor⟩, ⟨25632,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22455,23148)]
  | _, _ => []

end Stage1602

private def plans : List QuadraticPlan := [⟨⟨Stage1601.overrides,Stage1601.pieces⟩,Stage1601.quadraticRuns⟩, ⟨⟨Stage1602.overrides,Stage1602.pieces⟩,Stage1602.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1602 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4357 (ordinaryHeadBands% 4357,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1600 Rebate800OrdinaryScanReads1598To1600.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1600<headSlot k) (high : headSlot k≤1602) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1601 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1602 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1601=4357 by decide +kernel] at lower
  rw [show firstHeadScore 1602=4361 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4357≤k := lower.trans starts
  have beforeEnd : k<4369 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1600 1602
    Rebate800OrdinaryScanReads1598To1600.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1600To1602

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1602To1604

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1603

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14406,.truncation 4⟩, ⟨22443,.truncation 2⟩, ⟨23139,.fallback⟩, ⟨29573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18774,.truncation 3⟩, ⟨26008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14405,.truncation 4⟩, ⟨21263,.truncation 2⟩, ⟨22443,.neighbor⟩, ⟨23139,.truncation 2⟩, ⟨30373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17525,.truncation 3⟩, ⟨18774,.neighbor⟩, ⟨25624,.truncation 1⟩, ⟨26008,.neighbor⟩, ⟨26808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14403,.truncation 4⟩, ⟨21263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17493,.truncation 3⟩, ⟨17499,.neighbor⟩, ⟨17501,.truncation 3⟩, ⟨18774,.neighbor⟩, ⟨25624,.truncation 1⟩, ⟨26808,.neighbor⟩, ⟨27503,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18774,.neighbor⟩, ⟨25624,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22443,23139)]
  | _, _ => []

end Stage1603

namespace Stage1604

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14389,.truncation 4⟩, ⟨22431,.truncation 2⟩, ⟨23129,.fallback⟩, ⟨29569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18762,.truncation 3⟩, ⟨26000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14389,.truncation 4⟩, ⟨21251,.truncation 2⟩, ⟨22431,.neighbor⟩, ⟨23130,.truncation 2⟩, ⟨30369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17510,.truncation 3⟩, ⟨17511,.neighbor⟩, ⟨17512,.truncation 3⟩, ⟨17513,.neighbor⟩, ⟨17514,.truncation 3⟩, ⟨17517,.neighbor⟩, ⟨17519,.truncation 3⟩, ⟨17520,.neighbor⟩, ⟨17521,.truncation 3⟩, ⟨18762,.neighbor⟩, ⟨25616,.truncation 1⟩, ⟨26000,.neighbor⟩, ⟨26800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14387,.truncation 4⟩, ⟨21251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17482,.truncation 3⟩, ⟨17483,.neighbor⟩, ⟨17485,.truncation 3⟩, ⟨17487,.neighbor⟩, ⟨17488,.truncation 3⟩, ⟨17489,.neighbor⟩, ⟨17490,.truncation 3⟩, ⟨18762,.neighbor⟩, ⟨25616,.truncation 1⟩, ⟨26800,.neighbor⟩, ⟨27496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18762,.neighbor⟩, ⟨25616,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22431,23129)]
  | _, _ => []

end Stage1604

private def plans : List QuadraticPlan := [⟨⟨Stage1603.overrides,Stage1603.pieces⟩,Stage1603.quadraticRuns⟩, ⟨⟨Stage1604.overrides,Stage1604.pieces⟩,Stage1604.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1604 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4365 (ordinaryHeadBands% 4365,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1602 Rebate800OrdinaryScanReads1600To1602.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1602<headSlot k) (high : headSlot k≤1604) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1603 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1604 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1603=4365 by decide +kernel] at lower
  rw [show firstHeadScore 1604=4369 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4365≤k := lower.trans starts
  have beforeEnd : k<4377 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1602 1604
    Rebate800OrdinaryScanReads1600To1602.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1602To1604

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1604To1606

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1605

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14371,.truncation 4⟩, ⟨22419,.truncation 2⟩, ⟨23121,.fallback⟩, ⟨29565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18750,.truncation 3⟩, ⟨25992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14369,.truncation 4⟩, ⟨21239,.truncation 2⟩, ⟨22419,.neighbor⟩, ⟨23122,.truncation 2⟩, ⟨30365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17506,.truncation 3⟩, ⟨18750,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨25992,.neighbor⟩, ⟨26792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14369,.truncation 4⟩, ⟨21239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17473,.truncation 3⟩, ⟨17474,.neighbor⟩, ⟨17475,.truncation 3⟩, ⟨18750,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨26792,.neighbor⟩, ⟨27491,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18750,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22419,23121)]
  | _, _ => []

end Stage1605

namespace Stage1606

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14355,.truncation 4⟩, ⟨22407,.truncation 2⟩, ⟨23111,.fallback⟩, ⟨29561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18735,.truncation 3⟩, ⟨25984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14353,.truncation 4⟩, ⟨21227,.truncation 2⟩, ⟨22407,.neighbor⟩, ⟨23111,.truncation 2⟩, ⟨30361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17491,.truncation 3⟩, ⟨18735,.neighbor⟩, ⟨25600,.truncation 1⟩, ⟨25984,.neighbor⟩, ⟨26784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14352,.truncation 4⟩, ⟨21227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17459,.truncation 3⟩, ⟨18735,.neighbor⟩, ⟨25600,.truncation 1⟩, ⟨26784,.neighbor⟩, ⟨27487,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18735,.neighbor⟩, ⟨25600,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22407,23111)]
  | _, _ => []

end Stage1606

private def plans : List QuadraticPlan := [⟨⟨Stage1605.overrides,Stage1605.pieces⟩,Stage1605.quadraticRuns⟩, ⟨⟨Stage1606.overrides,Stage1606.pieces⟩,Stage1606.quadraticRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1606 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4373 (ordinaryHeadBands% 4373,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1604 Rebate800OrdinaryScanReads1602To1604.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1604<headSlot k) (high : headSlot k≤1606) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1605 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1606 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1605=4373 by decide +kernel] at lower
  rw [show firstHeadScore 1606=4377 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4373≤k := lower.trans starts
  have beforeEnd : k<4385 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1604 1606
    Rebate800OrdinaryScanReads1602To1604.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1604To1606

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1606To1608

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1607

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14337,.truncation 4⟩, ⟨22395,.truncation 2⟩, ⟨23101,.fallback⟩, ⟨29557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18723,.truncation 3⟩, ⟨25976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14337,.truncation 4⟩, ⟨21215,.truncation 2⟩, ⟨22395,.neighbor⟩, ⟨23102,.truncation 2⟩, ⟨30357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17475,.truncation 3⟩, ⟨18723,.neighbor⟩, ⟨25592,.truncation 1⟩, ⟨25976,.neighbor⟩, ⟨26776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14335,.truncation 4⟩, ⟨21215,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17444,.truncation 3⟩, ⟨18723,.neighbor⟩, ⟨25592,.truncation 1⟩, ⟨26776,.neighbor⟩, ⟨27480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21215,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18723,.neighbor⟩, ⟨25592,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22395,23101)]
  | _, _ => []

end Stage1607

namespace Stage1608

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14319,.truncation 4⟩, ⟨22383,.truncation 2⟩, ⟨23093,.fallback⟩, ⟨29553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18710,.truncation 3⟩, ⟨25968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14318,.truncation 4⟩, ⟨21203,.truncation 2⟩, ⟨22383,.neighbor⟩, ⟨23094,.truncation 2⟩, ⟨30353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17460,.truncation 3⟩, ⟨18710,.neighbor⟩, ⟨25584,.truncation 1⟩, ⟨25968,.neighbor⟩, ⟨26768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨14317,.truncation 4⟩, ⟨21203,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨17428,.truncation 3⟩, ⟨18710,.neighbor⟩, ⟨25584,.truncation 1⟩, ⟨26768,.neighbor⟩, ⟨27476,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21203,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18710,.neighbor⟩, ⟨25584,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(22383,23093)]
  | _, _ => []

end Stage1608

private def plans : List QuadraticPlan := [⟨⟨Stage1607.overrides,Stage1607.pieces⟩,Stage1607.quadraticRuns⟩, ⟨⟨Stage1608.overrides,Stage1608.pieces⟩,Stage1608.quadraticRuns⟩]

def packed := Rebate800OrdinaryBoundary1608.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4381 (ordinaryHeadBands% 4381,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsQuadratic reads 1606 Rebate800OrdinaryScanReads1604To1606.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1606<headSlot k) (high : headSlot k≤1608) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1607 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1608 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1607=4381 by decide +kernel] at lower
  rw [show firstHeadScore 1608=4385 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4381≤k := lower.trans starts
  have beforeEnd : k<4393 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1606 1608
    Rebate800OrdinaryScanReads1604To1606.packed packed :=
  OrdinaryPackedRuns.certified_block_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1606To1608

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1576To1608

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1576 1608 Rebate800OrdinaryBoundary1576.packed Rebate800OrdinaryBoundary1608.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1576To1578.block).append Rebate800OrdinaryScanReads1578To1580.block).append Rebate800OrdinaryScanReads1580To1582.block).append Rebate800OrdinaryScanReads1582To1584.block).append Rebate800OrdinaryScanReads1584To1586.block).append Rebate800OrdinaryScanReads1586To1588.block).append Rebate800OrdinaryScanReads1588To1590.block).append Rebate800OrdinaryScanReads1590To1592.block).append Rebate800OrdinaryScanReads1592To1594.block).append Rebate800OrdinaryScanReads1594To1596.block).append Rebate800OrdinaryScanReads1596To1598.block).append Rebate800OrdinaryScanReads1598To1600.block).append Rebate800OrdinaryScanReads1600To1602.block).append Rebate800OrdinaryScanReads1602To1604.block).append Rebate800OrdinaryScanReads1604To1606.block).append Rebate800OrdinaryScanReads1606To1608.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1576To1608
