import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary422
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary454

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads422To424

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage423

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24507,.truncation 4⟩, ⟨28583,.truncation 2⟩, ⟨31915,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26560,.truncation 3⟩, ⟨30606,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24500,.truncation 4⟩, ⟨28260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32715,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26313,.truncation 3⟩, ⟨26560,.neighbor⟩, ⟨30282,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24494,.truncation 4⟩, ⟨28260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33515,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26313,.truncation 3⟩, ⟨26560,.neighbor⟩, ⟨30282,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24487,.truncation 4⟩, ⟨28260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26309,.truncation 3⟩, ⟨26560,.neighbor⟩, ⟨30282,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage423

namespace Stage424

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24479,.truncation 4⟩, ⟨28581,.truncation 2⟩, ⟨31914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26557,.truncation 3⟩, ⟨30605,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24468,.truncation 4⟩, ⟨28257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32714,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26309,.truncation 3⟩, ⟨26557,.neighbor⟩, ⟨30280,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24457,.truncation 4⟩, ⟨28257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33514,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26309,.truncation 3⟩, ⟨26557,.neighbor⟩, ⟨30280,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24446,.truncation 4⟩, ⟨28257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26305,.truncation 3⟩, ⟨26306,.neighbor⟩, ⟨26307,.truncation 3⟩, ⟨26557,.neighbor⟩, ⟨30280,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage424

private def plans : List Plan := [⟨Stage423.overrides,Stage423.pieces⟩, ⟨Stage424.overrides,Stage424.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 424 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2023 (ordinaryHeadBands% 2023,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 422 Rebate800OrdinaryBoundary422.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 422<headSlot k) (high : headSlot k≤424) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 423 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 424 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 423=2023 by decide +kernel] at lower
  rw [show firstHeadScore 424=2024 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2023≤k := lower.trans starts
  have beforeEnd : k<2032 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 422 424
    Rebate800OrdinaryBoundary422.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads422To424

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads424To426

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage425

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24503,.truncation 4⟩, ⟨28579,.truncation 2⟩, ⟨31913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26554,.truncation 3⟩, ⟨30603,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24497,.truncation 4⟩, ⟨28254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26305,.truncation 3⟩, ⟨26306,.neighbor⟩, ⟨26307,.truncation 3⟩, ⟨26554,.neighbor⟩, ⟨30278,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24492,.truncation 4⟩, ⟨28254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26305,.truncation 3⟩, ⟨26306,.neighbor⟩, ⟨26307,.truncation 3⟩, ⟨26554,.neighbor⟩, ⟨30278,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24486,.truncation 4⟩, ⟨28254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26300,.truncation 3⟩, ⟨26554,.neighbor⟩, ⟨30278,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage425

namespace Stage426

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24480,.truncation 4⟩, ⟨28576,.truncation 2⟩, ⟨31912,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26551,.truncation 3⟩, ⟨30602,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24471,.truncation 4⟩, ⟨28251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32712,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26301,.truncation 3⟩, ⟨26303,.neighbor⟩, ⟨26304,.truncation 3⟩, ⟨26551,.neighbor⟩, ⟨30276,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24462,.truncation 4⟩, ⟨28251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33512,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26301,.truncation 3⟩, ⟨26303,.neighbor⟩, ⟨26304,.truncation 3⟩, ⟨26550,.neighbor⟩, ⟨30276,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24453,.truncation 4⟩, ⟨28251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26297,.truncation 3⟩, ⟨26550,.neighbor⟩, ⟨30276,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage426

private def plans : List Plan := [⟨Stage425.overrides,Stage425.pieces⟩, ⟨Stage426.overrides,Stage426.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 426 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2025 (ordinaryHeadBands% 2025,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 424 Rebate800OrdinaryScanReads422To424.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 424<headSlot k) (high : headSlot k≤426) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 425 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 426 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 425=2025 by decide +kernel] at lower
  rw [show firstHeadScore 426=2026 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2025≤k := lower.trans starts
  have beforeEnd : k<2034 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 424 426
    Rebate800OrdinaryScanReads422To424.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads424To426

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads426To428

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage427

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24488,.truncation 4⟩, ⟨28574,.truncation 2⟩, ⟨31911,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26547,.truncation 3⟩, ⟨30601,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24481,.truncation 4⟩, ⟨28248,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32711,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26297,.truncation 3⟩, ⟨26547,.neighbor⟩, ⟨30274,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24474,.truncation 4⟩, ⟨28248,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33511,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26297,.truncation 3⟩, ⟨26547,.neighbor⟩, ⟨30274,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24467,.truncation 4⟩, ⟨28248,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26290,.truncation 3⟩, ⟨26292,.neighbor⟩, ⟨26293,.truncation 3⟩, ⟨26547,.neighbor⟩, ⟨30274,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage427

namespace Stage428

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24459,.truncation 4⟩, ⟨28572,.truncation 2⟩, ⟨31910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26544,.truncation 3⟩, ⟨30600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24447,.truncation 4⟩, ⟨28245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32710,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26293,.truncation 3⟩, ⟨26544,.neighbor⟩, ⟨30272,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24435,.truncation 4⟩, ⟨28245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33510,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26293,.truncation 3⟩, ⟨26544,.neighbor⟩, ⟨30272,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24423,.truncation 4⟩, ⟨28245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26289,.truncation 3⟩, ⟨26544,.neighbor⟩, ⟨30272,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage428

private def plans : List Plan := [⟨Stage427.overrides,Stage427.pieces⟩, ⟨Stage428.overrides,Stage428.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 428 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2027 (ordinaryHeadBands% 2027,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 426 Rebate800OrdinaryScanReads424To426.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 426<headSlot k) (high : headSlot k≤428) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 427 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 428 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 427=2027 by decide +kernel] at lower
  rw [show firstHeadScore 428=2028 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2027≤k := lower.trans starts
  have beforeEnd : k<2036 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 426 428
    Rebate800OrdinaryScanReads424To426.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads426To428

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads428To430

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage429

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24478,.truncation 4⟩, ⟨28570,.truncation 2⟩, ⟨31909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26541,.truncation 3⟩, ⟨30599,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24471,.truncation 4⟩, ⟨28242,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26290,.truncation 3⟩, ⟨26541,.neighbor⟩, ⟨30270,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24464,.truncation 4⟩, ⟨28242,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26290,.truncation 3⟩, ⟨26541,.neighbor⟩, ⟨30270,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24457,.truncation 4⟩, ⟨28242,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26284,.truncation 3⟩, ⟨26541,.neighbor⟩, ⟨30270,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage429

namespace Stage430

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24477,.truncation 4⟩, ⟨28568,.truncation 2⟩, ⟨31908,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26538,.truncation 3⟩, ⟨30597,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24470,.truncation 4⟩, ⟨28239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32708,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26284,.truncation 3⟩, ⟨26538,.neighbor⟩, ⟨30268,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24463,.truncation 4⟩, ⟨28239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33508,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26284,.truncation 3⟩, ⟨26538,.neighbor⟩, ⟨30268,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24457,.truncation 4⟩, ⟨28239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26277,.truncation 3⟩, ⟨26278,.neighbor⟩, ⟨26281,.truncation 3⟩, ⟨26538,.neighbor⟩, ⟨30268,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage430

private def plans : List Plan := [⟨Stage429.overrides,Stage429.pieces⟩, ⟨Stage430.overrides,Stage430.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 430 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2029 (ordinaryHeadBands% 2029,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 428 Rebate800OrdinaryScanReads426To428.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 428<headSlot k) (high : headSlot k≤430) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 429 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 430 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 429=2029 by decide +kernel] at lower
  rw [show firstHeadScore 430=2030 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2029≤k := lower.trans starts
  have beforeEnd : k<2038 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 428 430
    Rebate800OrdinaryScanReads426To428.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads428To430

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads430To432

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage431

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24469,.truncation 4⟩, ⟨28565,.truncation 2⟩, ⟨31907,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26535,.truncation 3⟩, ⟨30596,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24461,.truncation 4⟩, ⟨28236,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32707,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26281,.truncation 3⟩, ⟨26535,.neighbor⟩, ⟨30266,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24454,.truncation 4⟩, ⟨28236,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33507,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26281,.truncation 3⟩, ⟨26535,.neighbor⟩, ⟨30266,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24446,.truncation 4⟩, ⟨28236,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26275,.truncation 3⟩, ⟨26276,.neighbor⟩, ⟨26277,.truncation 3⟩, ⟨26535,.neighbor⟩, ⟨30266,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage431

namespace Stage432

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24420,.truncation 4⟩, ⟨28563,.truncation 2⟩, ⟨31906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26532,.truncation 3⟩, ⟨30595,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24404,.truncation 4⟩, ⟨28233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32706,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26277,.truncation 3⟩, ⟨26278,.neighbor⟩, ⟨26281,.truncation 3⟩, ⟨26532,.neighbor⟩, ⟨30264,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24388,.truncation 4⟩, ⟨28233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33506,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26277,.truncation 3⟩, ⟨26278,.neighbor⟩, ⟨26280,.truncation 3⟩, ⟨26532,.neighbor⟩, ⟨30264,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24372,.truncation 4⟩, ⟨28233,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26274,.truncation 3⟩, ⟨26532,.neighbor⟩, ⟨30264,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage432

private def plans : List Plan := [⟨Stage431.overrides,Stage431.pieces⟩, ⟨Stage432.overrides,Stage432.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 432 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2031 (ordinaryHeadBands% 2031,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 430 Rebate800OrdinaryScanReads428To430.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 430<headSlot k) (high : headSlot k≤432) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 431 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 432 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 431=2031 by decide +kernel] at lower
  rw [show firstHeadScore 432=2032 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2031≤k := lower.trans starts
  have beforeEnd : k<2040 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 430 432
    Rebate800OrdinaryScanReads428To430.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads430To432

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads432To434

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage433

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24446,.truncation 4⟩, ⟨28561,.truncation 2⟩, ⟨31905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26528,.truncation 3⟩, ⟨30594,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24435,.truncation 4⟩, ⟨28230,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26277,.truncation 3⟩, ⟨26528,.neighbor⟩, ⟨30262,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24425,.truncation 4⟩, ⟨28230,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26275,.truncation 3⟩, ⟨26276,.neighbor⟩, ⟨26277,.truncation 3⟩, ⟨26528,.neighbor⟩, ⟨30262,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24415,.truncation 4⟩, ⟨28230,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26270,.truncation 3⟩, ⟨26271,.neighbor⟩, ⟨26272,.truncation 3⟩, ⟨26528,.neighbor⟩, ⟨30262,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage433

namespace Stage434

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24446,.truncation 4⟩, ⟨28559,.truncation 2⟩, ⟨31904,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26525,.truncation 3⟩, ⟨30593,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24436,.truncation 4⟩, ⟨28227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32704,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26273,.truncation 3⟩, ⟨26525,.neighbor⟩, ⟨30260,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24427,.truncation 4⟩, ⟨28227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33504,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26273,.truncation 3⟩, ⟨26525,.neighbor⟩, ⟨30260,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24418,.truncation 4⟩, ⟨28227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26266,.truncation 3⟩, ⟨26267,.neighbor⟩, ⟨26269,.truncation 3⟩, ⟨26525,.neighbor⟩, ⟨30260,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage434

private def plans : List Plan := [⟨Stage433.overrides,Stage433.pieces⟩, ⟨Stage434.overrides,Stage434.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 434 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2033 (ordinaryHeadBands% 2033,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 432 Rebate800OrdinaryScanReads430To432.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 432<headSlot k) (high : headSlot k≤434) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 433 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 434 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 433=2033 by decide +kernel] at lower
  rw [show firstHeadScore 434=2034 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2033≤k := lower.trans starts
  have beforeEnd : k<2042 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 432 434
    Rebate800OrdinaryScanReads430To432.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads432To434

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads434To436

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage435

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24441,.truncation 4⟩, ⟨28557,.truncation 2⟩, ⟨31903,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26522,.truncation 3⟩, ⟨30592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24432,.truncation 4⟩, ⟨28224,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32703,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26270,.truncation 3⟩, ⟨26522,.neighbor⟩, ⟨30258,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24422,.truncation 4⟩, ⟨28224,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33503,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26270,.truncation 3⟩, ⟨26522,.neighbor⟩, ⟨30258,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24413,.truncation 4⟩, ⟨28224,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26262,.truncation 3⟩, ⟨26263,.neighbor⟩, ⟨26264,.truncation 3⟩, ⟨26522,.neighbor⟩, ⟨30258,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage435

namespace Stage436

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24417,.truncation 4⟩, ⟨28555,.truncation 2⟩, ⟨31902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26519,.truncation 3⟩, ⟨30591,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24404,.truncation 4⟩, ⟨28221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32702,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26270,.truncation 3⟩, ⟨26519,.neighbor⟩, ⟨30257,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24390,.truncation 4⟩, ⟨28221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33502,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26266,.truncation 3⟩, ⟨26267,.neighbor⟩, ⟨26269,.truncation 3⟩, ⟨26519,.neighbor⟩, ⟨30257,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24377,.truncation 4⟩, ⟨28221,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26262,.truncation 3⟩, ⟨26519,.neighbor⟩, ⟨30257,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage436

private def plans : List Plan := [⟨Stage435.overrides,Stage435.pieces⟩, ⟨Stage436.overrides,Stage436.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 436 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2035 (ordinaryHeadBands% 2035,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 434 Rebate800OrdinaryScanReads432To434.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 434<headSlot k) (high : headSlot k≤436) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 435 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 436 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 435=2035 by decide +kernel] at lower
  rw [show firstHeadScore 436=2036 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2035≤k := lower.trans starts
  have beforeEnd : k<2044 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 434 436
    Rebate800OrdinaryScanReads432To434.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads434To436

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads436To438

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage437

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24450,.truncation 4⟩, ⟨28553,.truncation 2⟩, ⟨31901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26516,.truncation 3⟩, ⟨30590,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24444,.truncation 4⟩, ⟨28219,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26262,.truncation 3⟩, ⟨26516,.neighbor⟩, ⟨30254,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24438,.truncation 4⟩, ⟨28219,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26262,.truncation 3⟩, ⟨26516,.neighbor⟩, ⟨30254,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24432,.truncation 4⟩, ⟨28219,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26258,.truncation 3⟩, ⟨26516,.neighbor⟩, ⟨30254,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage437

namespace Stage438

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24426,.truncation 4⟩, ⟨28551,.truncation 2⟩, ⟨31900,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26513,.truncation 3⟩, ⟨30588,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24416,.truncation 4⟩, ⟨28216,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32700,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26258,.truncation 3⟩, ⟨26513,.neighbor⟩, ⟨30253,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24406,.truncation 4⟩, ⟨28216,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33500,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26258,.truncation 3⟩, ⟨26513,.neighbor⟩, ⟨30253,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24396,.truncation 4⟩, ⟨28216,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26254,.truncation 3⟩, ⟨26513,.neighbor⟩, ⟨30253,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage438

private def plans : List Plan := [⟨Stage437.overrides,Stage437.pieces⟩, ⟨Stage438.overrides,Stage438.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 438 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2037 (ordinaryHeadBands% 2037,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 436 Rebate800OrdinaryScanReads434To436.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 436<headSlot k) (high : headSlot k≤438) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 437 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 438 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 437=2037 by decide +kernel] at lower
  rw [show firstHeadScore 438=2038 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2037≤k := lower.trans starts
  have beforeEnd : k<2046 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 436 438
    Rebate800OrdinaryScanReads434To436.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads436To438

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads438To440

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage439

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24409,.truncation 4⟩, ⟨28549,.truncation 2⟩, ⟨31899,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26510,.truncation 3⟩, ⟨30587,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24396,.truncation 4⟩, ⟨28213,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32699,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26258,.truncation 3⟩, ⟨26510,.neighbor⟩, ⟨30251,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24384,.truncation 4⟩, ⟨28213,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33499,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26258,.truncation 3⟩, ⟨26510,.neighbor⟩, ⟨30251,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24371,.truncation 4⟩, ⟨28213,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26252,.truncation 3⟩, ⟨26510,.neighbor⟩, ⟨30251,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage439

namespace Stage440

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24422,.truncation 4⟩, ⟨28547,.truncation 2⟩, ⟨31898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26507,.truncation 3⟩, ⟨30586,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24412,.truncation 4⟩, ⟨28210,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32698,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26254,.truncation 3⟩, ⟨26507,.neighbor⟩, ⟨30249,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24403,.truncation 4⟩, ⟨28210,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33498,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26254,.truncation 3⟩, ⟨26507,.neighbor⟩, ⟨30249,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24393,.truncation 4⟩, ⟨28210,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26250,.truncation 3⟩, ⟨26507,.neighbor⟩, ⟨30249,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage440

private def plans : List Plan := [⟨Stage439.overrides,Stage439.pieces⟩, ⟨Stage440.overrides,Stage440.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 440 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2039 (ordinaryHeadBands% 2039,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 438 Rebate800OrdinaryScanReads436To438.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 438<headSlot k) (high : headSlot k≤440) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 439 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 440 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 439=2039 by decide +kernel] at lower
  rw [show firstHeadScore 440=2040 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2039≤k := lower.trans starts
  have beforeEnd : k<2048 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 438 440
    Rebate800OrdinaryScanReads436To438.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads438To440

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads440To442

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage441

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24411,.truncation 4⟩, ⟨28544,.truncation 2⟩, ⟨31897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26504,.truncation 3⟩, ⟨30585,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24401,.truncation 4⟩, ⟨28207,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26250,.truncation 3⟩, ⟨26504,.neighbor⟩, ⟨30247,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24390,.truncation 4⟩, ⟨28207,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26250,.truncation 3⟩, ⟨26504,.neighbor⟩, ⟨30247,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24380,.truncation 4⟩, ⟨28207,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26247,.truncation 3⟩, ⟨26504,.neighbor⟩, ⟨30247,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage441

namespace Stage442

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24416,.truncation 4⟩, ⟨28542,.truncation 2⟩, ⟨31896,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26500,.truncation 3⟩, ⟨30584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24407,.truncation 4⟩, ⟨28204,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32696,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26250,.truncation 3⟩, ⟨26500,.neighbor⟩, ⟨30245,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24398,.truncation 4⟩, ⟨28204,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33496,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26248,.truncation 3⟩, ⟨26249,.neighbor⟩, ⟨26250,.truncation 3⟩, ⟨26500,.neighbor⟩, ⟨30245,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24390,.truncation 4⟩, ⟨28204,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26243,.truncation 3⟩, ⟨26500,.neighbor⟩, ⟨30245,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage442

private def plans : List Plan := [⟨Stage441.overrides,Stage441.pieces⟩, ⟨Stage442.overrides,Stage442.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 442 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2041 (ordinaryHeadBands% 2041,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 440 Rebate800OrdinaryScanReads438To440.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 440<headSlot k) (high : headSlot k≤442) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 441 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 442 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 441=2041 by decide +kernel] at lower
  rw [show firstHeadScore 442=2042 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2041≤k := lower.trans starts
  have beforeEnd : k<2050 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 440 442
    Rebate800OrdinaryScanReads438To440.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads440To442

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads442To444

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage443

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24432,.truncation 4⟩, ⟨28540,.truncation 2⟩, ⟨31895,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26497,.truncation 3⟩, ⟨30583,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24427,.truncation 4⟩, ⟨28201,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32695,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26243,.truncation 3⟩, ⟨26497,.neighbor⟩, ⟨30243,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24422,.truncation 4⟩, ⟨28201,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33495,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26242,.truncation 3⟩, ⟨26497,.neighbor⟩, ⟨30243,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24417,.truncation 4⟩, ⟨28201,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26238,.truncation 3⟩, ⟨26240,.neighbor⟩, ⟨26241,.truncation 3⟩, ⟨26497,.neighbor⟩, ⟨30243,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage443

namespace Stage444

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24390,.truncation 4⟩, ⟨28538,.truncation 2⟩, ⟨31894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26494,.truncation 3⟩, ⟨30582,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24378,.truncation 4⟩, ⟨28198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32694,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26242,.truncation 3⟩, ⟨26494,.neighbor⟩, ⟨30241,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24366,.truncation 4⟩, ⟨28198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33494,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26242,.truncation 3⟩, ⟨26494,.neighbor⟩, ⟨30241,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24354,.truncation 4⟩, ⟨28198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26237,.truncation 3⟩, ⟨26494,.neighbor⟩, ⟨30241,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage444

private def plans : List Plan := [⟨Stage443.overrides,Stage443.pieces⟩, ⟨Stage444.overrides,Stage444.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 444 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2043 (ordinaryHeadBands% 2043,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 442 Rebate800OrdinaryScanReads440To442.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 442<headSlot k) (high : headSlot k≤444) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 443 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 444 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 443=2043 by decide +kernel] at lower
  rw [show firstHeadScore 444=2044 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2043≤k := lower.trans starts
  have beforeEnd : k<2052 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 442 444
    Rebate800OrdinaryScanReads440To442.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads442To444

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads444To446

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage445

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24370,.truncation 4⟩, ⟨28536,.truncation 2⟩, ⟨31893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26491,.truncation 3⟩, ⟨30581,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24354,.truncation 4⟩, ⟨28195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26238,.truncation 3⟩, ⟨26239,.neighbor⟩, ⟨26241,.truncation 3⟩, ⟨26491,.neighbor⟩, ⟨30239,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24339,.truncation 4⟩, ⟨28195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26238,.truncation 3⟩, ⟨26239,.neighbor⟩, ⟨26241,.truncation 3⟩, ⟨26491,.neighbor⟩, ⟨30239,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24324,.truncation 4⟩, ⟨28195,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26236,.truncation 3⟩, ⟨26491,.neighbor⟩, ⟨30239,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage445

namespace Stage446

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24386,.truncation 4⟩, ⟨28534,.truncation 2⟩, ⟨31892,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26488,.truncation 3⟩, ⟨30580,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24375,.truncation 4⟩, ⟨28193,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32692,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26237,.truncation 3⟩, ⟨26488,.neighbor⟩, ⟨30238,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24363,.truncation 4⟩, ⟨28193,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33492,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26237,.truncation 3⟩, ⟨26488,.neighbor⟩, ⟨30238,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24352,.truncation 4⟩, ⟨28193,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26230,.truncation 3⟩, ⟨26231,.neighbor⟩, ⟨26232,.truncation 3⟩, ⟨26488,.neighbor⟩, ⟨30238,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage446

private def plans : List Plan := [⟨Stage445.overrides,Stage445.pieces⟩, ⟨Stage446.overrides,Stage446.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 446 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2045 (ordinaryHeadBands% 2045,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 444 Rebate800OrdinaryScanReads442To444.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 444<headSlot k) (high : headSlot k≤446) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 445 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 446 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 445=2045 by decide +kernel] at lower
  rw [show firstHeadScore 446=2046 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2045≤k := lower.trans starts
  have beforeEnd : k<2054 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 444 446
    Rebate800OrdinaryScanReads442To444.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads444To446

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads446To448

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage447

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24407,.truncation 4⟩, ⟨28532,.truncation 2⟩, ⟨31891,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26485,.truncation 3⟩, ⟨30578,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24400,.truncation 4⟩, ⟨28190,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32691,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26232,.truncation 3⟩, ⟨26485,.neighbor⟩, ⟨30235,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24393,.truncation 4⟩, ⟨28190,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33491,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26232,.truncation 3⟩, ⟨26485,.neighbor⟩, ⟨30235,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24386,.truncation 4⟩, ⟨28190,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26225,.truncation 3⟩, ⟨26226,.neighbor⟩, ⟨26227,.truncation 3⟩, ⟨26228,.neighbor⟩, ⟨26229,.truncation 3⟩, ⟨26485,.neighbor⟩, ⟨30235,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage447

namespace Stage448

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24370,.truncation 4⟩, ⟨28530,.truncation 2⟩, ⟨31890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26482,.truncation 3⟩, ⟨30577,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24357,.truncation 4⟩, ⟨28187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32690,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26230,.truncation 3⟩, ⟨26482,.neighbor⟩, ⟨30234,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24344,.truncation 4⟩, ⟨28187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33490,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26230,.truncation 3⟩, ⟨26482,.neighbor⟩, ⟨30234,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24331,.truncation 4⟩, ⟨28187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26224,.truncation 3⟩, ⟨26482,.neighbor⟩, ⟨30234,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage448

private def plans : List Plan := [⟨Stage447.overrides,Stage447.pieces⟩, ⟨Stage448.overrides,Stage448.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 448 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2047 (ordinaryHeadBands% 2047,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 446 Rebate800OrdinaryScanReads444To446.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 446<headSlot k) (high : headSlot k≤448) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 447 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 448 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 447=2047 by decide +kernel] at lower
  rw [show firstHeadScore 448=2048 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2047≤k := lower.trans starts
  have beforeEnd : k<2056 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 446 448
    Rebate800OrdinaryScanReads444To446.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads446To448

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads448To450

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage449

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24407,.truncation 4⟩, ⟨28527,.truncation 2⟩, ⟨31889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26478,.truncation 3⟩, ⟨30576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24402,.truncation 4⟩, ⟨28184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26222,.truncation 3⟩, ⟨26223,.neighbor⟩, ⟨26224,.truncation 3⟩, ⟨26478,.neighbor⟩, ⟨30231,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24397,.truncation 4⟩, ⟨28184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26222,.truncation 3⟩, ⟨26223,.neighbor⟩, ⟨26224,.truncation 3⟩, ⟨26478,.neighbor⟩, ⟨30231,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24392,.truncation 4⟩, ⟨28184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26217,.truncation 3⟩, ⟨26478,.neighbor⟩, ⟨30231,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage449

namespace Stage450

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24366,.truncation 4⟩, ⟨28525,.truncation 2⟩, ⟨31888,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26475,.truncation 3⟩, ⟨30575,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24354,.truncation 4⟩, ⟨28180,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32688,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26221,.truncation 3⟩, ⟨26475,.neighbor⟩, ⟨30230,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24342,.truncation 4⟩, ⟨28180,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33488,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26221,.truncation 3⟩, ⟨26475,.neighbor⟩, ⟨30230,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24330,.truncation 4⟩, ⟨28180,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26214,.truncation 3⟩, ⟨26215,.neighbor⟩, ⟨26217,.truncation 3⟩, ⟨26475,.neighbor⟩, ⟨30230,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage450

private def plans : List Plan := [⟨Stage449.overrides,Stage449.pieces⟩, ⟨Stage450.overrides,Stage450.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 450 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2049 (ordinaryHeadBands% 2049,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 448 Rebate800OrdinaryScanReads446To448.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 448<headSlot k) (high : headSlot k≤450) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 449 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 450 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 449=2049 by decide +kernel] at lower
  rw [show firstHeadScore 450=2050 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2049≤k := lower.trans starts
  have beforeEnd : k<2058 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 448 450
    Rebate800OrdinaryScanReads446To448.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads448To450

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads450To452

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage451

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24372,.truncation 4⟩, ⟨28523,.truncation 2⟩, ⟨31887,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26472,.truncation 3⟩, ⟨30574,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24362,.truncation 4⟩, ⟨28178,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32687,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26217,.truncation 3⟩, ⟨26472,.neighbor⟩, ⟨30228,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24352,.truncation 4⟩, ⟨28178,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33487,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26217,.truncation 3⟩, ⟨26472,.neighbor⟩, ⟨30228,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24342,.truncation 4⟩, ⟨28178,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26213,.truncation 3⟩, ⟨26472,.neighbor⟩, ⟨30228,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage451

namespace Stage452

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24372,.truncation 4⟩, ⟨28521,.truncation 2⟩, ⟨31886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26469,.truncation 3⟩, ⟨30573,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24362,.truncation 4⟩, ⟨28175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32686,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26214,.truncation 3⟩, ⟨26215,.neighbor⟩, ⟨26216,.truncation 3⟩, ⟨26469,.neighbor⟩, ⟨30226,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24353,.truncation 4⟩, ⟨28175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33486,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26214,.truncation 3⟩, ⟨26215,.neighbor⟩, ⟨26216,.truncation 3⟩, ⟨26469,.neighbor⟩, ⟨30226,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24344,.truncation 4⟩, ⟨28175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26209,.truncation 3⟩, ⟨26469,.neighbor⟩, ⟨30226,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage452

private def plans : List Plan := [⟨Stage451.overrides,Stage451.pieces⟩, ⟨Stage452.overrides,Stage452.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 452 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2051 (ordinaryHeadBands% 2051,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 450 Rebate800OrdinaryScanReads448To450.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 450<headSlot k) (high : headSlot k≤452) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 451 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 452 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 451=2051 by decide +kernel] at lower
  rw [show firstHeadScore 452=2052 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2051≤k := lower.trans starts
  have beforeEnd : k<2060 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 450 452
    Rebate800OrdinaryScanReads448To450.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads450To452

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads452To454

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage453

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24371,.truncation 4⟩, ⟨28519,.truncation 2⟩, ⟨31885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26466,.truncation 3⟩, ⟨30571,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24362,.truncation 4⟩, ⟨28172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26211,.truncation 3⟩, ⟨26212,.neighbor⟩, ⟨26213,.truncation 3⟩, ⟨26466,.neighbor⟩, ⟨30224,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24354,.truncation 4⟩, ⟨28172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26211,.truncation 3⟩, ⟨26212,.neighbor⟩, ⟨26213,.truncation 3⟩, ⟨26466,.neighbor⟩, ⟨30224,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24345,.truncation 4⟩, ⟨28172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26205,.truncation 3⟩, ⟨26466,.neighbor⟩, ⟨30224,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage453

namespace Stage454

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24377,.truncation 4⟩, ⟨28516,.truncation 2⟩, ⟨31884,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26463,.truncation 3⟩, ⟨30570,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24370,.truncation 4⟩, ⟨28169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32684,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26205,.truncation 3⟩, ⟨26206,.neighbor⟩, ⟨26207,.truncation 3⟩, ⟨26463,.neighbor⟩, ⟨30222,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24363,.truncation 4⟩, ⟨28169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33484,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26205,.truncation 3⟩, ⟨26206,.neighbor⟩, ⟨26207,.truncation 3⟩, ⟨26463,.neighbor⟩, ⟨30222,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24356,.truncation 4⟩, ⟨28169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26198,.truncation 3⟩, ⟨26200,.neighbor⟩, ⟨26201,.truncation 3⟩, ⟨26463,.neighbor⟩, ⟨30222,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage454

private def plans : List Plan := [⟨Stage453.overrides,Stage453.pieces⟩, ⟨Stage454.overrides,Stage454.pieces⟩]

def packed := Rebate800OrdinaryBoundary454.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2053 (ordinaryHeadBands% 2053,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 452 Rebate800OrdinaryScanReads450To452.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 452<headSlot k) (high : headSlot k≤454) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 453 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 454 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 453=2053 by decide +kernel] at lower
  rw [show firstHeadScore 454=2054 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2053≤k := lower.trans starts
  have beforeEnd : k<2062 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 452 454
    Rebate800OrdinaryScanReads450To452.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads452To454

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch422To454

theorem certified : Rebate800StageReads.CertifiedBlock 25000 422 454 Rebate800OrdinaryBoundary422.packed Rebate800OrdinaryBoundary454.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads422To424.block).append Rebate800OrdinaryScanReads424To426.block).append Rebate800OrdinaryScanReads426To428.block).append Rebate800OrdinaryScanReads428To430.block).append Rebate800OrdinaryScanReads430To432.block).append Rebate800OrdinaryScanReads432To434.block).append Rebate800OrdinaryScanReads434To436.block).append Rebate800OrdinaryScanReads436To438.block).append Rebate800OrdinaryScanReads438To440.block).append Rebate800OrdinaryScanReads440To442.block).append Rebate800OrdinaryScanReads442To444.block).append Rebate800OrdinaryScanReads444To446.block).append Rebate800OrdinaryScanReads446To448.block).append Rebate800OrdinaryScanReads448To450.block).append Rebate800OrdinaryScanReads450To452.block).append Rebate800OrdinaryScanReads452To454.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch422To454
