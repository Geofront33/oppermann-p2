import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary518
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary550

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads518To520

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage519

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24087,.truncation 4⟩, ⟨28376,.truncation 2⟩, ⟨31819,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26257,.truncation 3⟩, ⟨30495,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24077,.truncation 4⟩, ⟨27976,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32619,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25973,.truncation 3⟩, ⟨25974,.neighbor⟩, ⟨25975,.truncation 3⟩, ⟨26257,.neighbor⟩, ⟨30094,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24066,.truncation 4⟩, ⟨27976,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33419,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25969,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨25973,.truncation 3⟩, ⟨25974,.neighbor⟩, ⟨25975,.truncation 3⟩, ⟨26257,.neighbor⟩, ⟨30094,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24056,.truncation 4⟩, ⟨27976,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25961,.truncation 3⟩, ⟨25962,.neighbor⟩, ⟨25964,.truncation 3⟩, ⟨26257,.neighbor⟩, ⟨30094,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage519

namespace Stage520

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24086,.truncation 4⟩, ⟨28374,.truncation 2⟩, ⟨31818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26254,.truncation 3⟩, ⟨30494,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24076,.truncation 4⟩, ⟨27973,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32618,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25965,.truncation 3⟩, ⟨25966,.neighbor⟩, ⟨25969,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨25971,.truncation 3⟩, ⟨26254,.neighbor⟩, ⟨30092,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24066,.truncation 4⟩, ⟨27973,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33418,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25965,.truncation 3⟩, ⟨25966,.neighbor⟩, ⟨25969,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨25971,.truncation 3⟩, ⟨26254,.neighbor⟩, ⟨30092,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24056,.truncation 4⟩, ⟨27973,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25961,.truncation 3⟩, ⟨26254,.neighbor⟩, ⟨30092,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage520

private def plans : List Plan := [⟨Stage519.overrides,Stage519.pieces⟩, ⟨Stage520.overrides,Stage520.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 520 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2119 (ordinaryHeadBands% 2119,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 518 Rebate800OrdinaryBoundary518.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 518<headSlot k) (high : headSlot k≤520) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 519 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 520 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 519=2119 by decide +kernel] at lower
  rw [show firstHeadScore 520=2120 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2119≤k := lower.trans starts
  have beforeEnd : k<2128 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 518 520
    Rebate800OrdinaryBoundary518.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads518To520

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads520To522

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage521

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24073,.truncation 4⟩, ⟨28372,.truncation 2⟩, ⟨31817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26251,.truncation 3⟩, ⟨30493,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24062,.truncation 4⟩, ⟨27971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25965,.truncation 3⟩, ⟨26251,.neighbor⟩, ⟨30091,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24050,.truncation 4⟩, ⟨27971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25965,.truncation 3⟩, ⟨26251,.neighbor⟩, ⟨30091,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24038,.truncation 4⟩, ⟨27971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25957,.truncation 3⟩, ⟨26251,.neighbor⟩, ⟨30091,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage521

namespace Stage522

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24059,.truncation 4⟩, ⟨28370,.truncation 2⟩, ⟨31816,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26248,.truncation 3⟩, ⟨30492,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24045,.truncation 4⟩, ⟨27968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32616,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25961,.truncation 3⟩, ⟨25962,.neighbor⟩, ⟨25964,.truncation 3⟩, ⟨26248,.neighbor⟩, ⟨30089,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24032,.truncation 4⟩, ⟨27968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33416,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25961,.truncation 3⟩, ⟨25963,.neighbor⟩, ⟨25964,.truncation 3⟩, ⟨26248,.neighbor⟩, ⟨30089,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24018,.truncation 4⟩, ⟨27968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25953,.truncation 3⟩, ⟨26248,.neighbor⟩, ⟨30089,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage522

private def plans : List Plan := [⟨Stage521.overrides,Stage521.pieces⟩, ⟨Stage522.overrides,Stage522.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 522 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2121 (ordinaryHeadBands% 2121,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 520 Rebate800OrdinaryScanReads518To520.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 520<headSlot k) (high : headSlot k≤522) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 521 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 522 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 521=2121 by decide +kernel] at lower
  rw [show firstHeadScore 522=2122 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2121≤k := lower.trans starts
  have beforeEnd : k<2130 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 520 522
    Rebate800OrdinaryScanReads518To520.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads520To522

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads522To524

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage523

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24068,.truncation 4⟩, ⟨28368,.truncation 2⟩, ⟨31815,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26245,.truncation 3⟩, ⟨30491,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24056,.truncation 4⟩, ⟨27965,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32615,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25961,.truncation 3⟩, ⟨26245,.neighbor⟩, ⟨30087,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24045,.truncation 4⟩, ⟨27965,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33415,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25961,.truncation 3⟩, ⟨26245,.neighbor⟩, ⟨30087,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24034,.truncation 4⟩, ⟨27965,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25948,.truncation 3⟩, ⟨25951,.neighbor⟩, ⟨25952,.truncation 3⟩, ⟨26245,.neighbor⟩, ⟨30087,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage523

namespace Stage524

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24078,.truncation 4⟩, ⟨28366,.truncation 2⟩, ⟨31814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26242,.truncation 3⟩, ⟨30490,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24070,.truncation 4⟩, ⟨27962,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32614,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25954,.truncation 3⟩, ⟨26242,.neighbor⟩, ⟨30085,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24061,.truncation 4⟩, ⟨27962,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33414,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25954,.truncation 3⟩, ⟨26242,.neighbor⟩, ⟨30085,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24053,.truncation 4⟩, ⟨27962,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25943,.truncation 3⟩, ⟨25944,.neighbor⟩, ⟨25945,.truncation 3⟩, ⟨26242,.neighbor⟩, ⟨30085,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage524

private def plans : List Plan := [⟨Stage523.overrides,Stage523.pieces⟩, ⟨Stage524.overrides,Stage524.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 524 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2123 (ordinaryHeadBands% 2123,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 522 Rebate800OrdinaryScanReads520To522.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 522<headSlot k) (high : headSlot k≤524) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 523 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 524 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 523=2123 by decide +kernel] at lower
  rw [show firstHeadScore 524=2124 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2123≤k := lower.trans starts
  have beforeEnd : k<2132 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 522 524
    Rebate800OrdinaryScanReads520To522.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads522To524

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads524To526

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage525

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24076,.truncation 4⟩, ⟨28364,.truncation 2⟩, ⟨31813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26239,.truncation 3⟩, ⟨30488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24068,.truncation 4⟩, ⟨27959,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25948,.truncation 3⟩, ⟨25951,.neighbor⟩, ⟨25952,.truncation 3⟩, ⟨26239,.neighbor⟩, ⟨30083,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24060,.truncation 4⟩, ⟨27959,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25948,.truncation 3⟩, ⟨25951,.neighbor⟩, ⟨25952,.truncation 3⟩, ⟨26239,.neighbor⟩, ⟨30083,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24052,.truncation 4⟩, ⟨27959,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25938,.truncation 3⟩, ⟨25940,.neighbor⟩, ⟨25941,.truncation 3⟩, ⟨26239,.neighbor⟩, ⟨30083,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage525

namespace Stage526

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24060,.truncation 4⟩, ⟨28361,.truncation 2⟩, ⟨31812,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26236,.truncation 3⟩, ⟨30486,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24049,.truncation 4⟩, ⟨27956,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32612,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25945,.truncation 3⟩, ⟨26236,.neighbor⟩, ⟨30081,.truncation 1⟩, ⟨30486,.neighbor⟩, ⟨30487,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24039,.truncation 4⟩, ⟨27956,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33412,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25943,.truncation 3⟩, ⟨25944,.neighbor⟩, ⟨25945,.truncation 3⟩, ⟨26236,.neighbor⟩, ⟨30081,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24028,.truncation 4⟩, ⟨27956,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25938,.truncation 3⟩, ⟨26236,.neighbor⟩, ⟨30081,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage526

private def plans : List Plan := [⟨Stage525.overrides,Stage525.pieces⟩, ⟨Stage526.overrides,Stage526.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 526 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2125 (ordinaryHeadBands% 2125,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 524 Rebate800OrdinaryScanReads522To524.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 524<headSlot k) (high : headSlot k≤526) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 525 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 526 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 525=2125 by decide +kernel] at lower
  rw [show firstHeadScore 526=2126 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2125≤k := lower.trans starts
  have beforeEnd : k<2134 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 524 526
    Rebate800OrdinaryScanReads522To524.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads524To526

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads526To528

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage527

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24058,.truncation 4⟩, ⟨28359,.truncation 2⟩, ⟨31811,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26232,.truncation 3⟩, ⟨30484,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24048,.truncation 4⟩, ⟨27953,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32611,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25942,.truncation 3⟩, ⟨26232,.neighbor⟩, ⟨30079,.truncation 1⟩, ⟨30484,.neighbor⟩, ⟨30485,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24038,.truncation 4⟩, ⟨27953,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33411,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25942,.truncation 3⟩, ⟨26232,.neighbor⟩, ⟨30079,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24028,.truncation 4⟩, ⟨27953,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25933,.truncation 3⟩, ⟨26232,.neighbor⟩, ⟨30079,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage527

namespace Stage528

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24028,.truncation 4⟩, ⟨28357,.truncation 2⟩, ⟨31810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26229,.truncation 3⟩, ⟨30482,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24013,.truncation 4⟩, ⟨27950,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32610,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25938,.truncation 3⟩, ⟨25940,.neighbor⟩, ⟨25941,.truncation 3⟩, ⟨26229,.neighbor⟩, ⟨30077,.truncation 1⟩, ⟨30482,.neighbor⟩, ⟨30484,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23998,.truncation 4⟩, ⟨27950,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33410,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25938,.truncation 3⟩, ⟨25940,.neighbor⟩, ⟨25941,.truncation 3⟩, ⟨26229,.neighbor⟩, ⟨30077,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23982,.truncation 4⟩, ⟨27950,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25930,.truncation 3⟩, ⟨26229,.neighbor⟩, ⟨30077,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage528

private def plans : List Plan := [⟨Stage527.overrides,Stage527.pieces⟩, ⟨Stage528.overrides,Stage528.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 528 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2127 (ordinaryHeadBands% 2127,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 526 Rebate800OrdinaryScanReads524To526.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 526<headSlot k) (high : headSlot k≤528) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 527 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 528 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 527=2127 by decide +kernel] at lower
  rw [show firstHeadScore 528=2128 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2127≤k := lower.trans starts
  have beforeEnd : k<2136 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 526 528
    Rebate800OrdinaryScanReads524To526.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads526To528

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads528To530

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage529

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24065,.truncation 4⟩, ⟨28354,.truncation 2⟩, ⟨31809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26226,.truncation 3⟩, ⟨30480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24058,.truncation 4⟩, ⟨27947,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25934,.truncation 3⟩, ⟨25935,.neighbor⟩, ⟨25936,.truncation 3⟩, ⟨26226,.neighbor⟩, ⟨30075,.truncation 1⟩, ⟨30480,.neighbor⟩, ⟨30482,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24051,.truncation 4⟩, ⟨27947,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25934,.truncation 3⟩, ⟨26226,.neighbor⟩, ⟨30075,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24045,.truncation 4⟩, ⟨27947,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25926,.truncation 3⟩, ⟨26226,.neighbor⟩, ⟨30075,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage529

namespace Stage530

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24056,.truncation 4⟩, ⟨28352,.truncation 2⟩, ⟨31808,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26222,.truncation 3⟩, ⟨30478,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24048,.truncation 4⟩, ⟨27944,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32608,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25930,.truncation 3⟩, ⟨26222,.neighbor⟩, ⟨30073,.truncation 1⟩, ⟨30478,.neighbor⟩, ⟨30481,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24041,.truncation 4⟩, ⟨27944,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33408,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25930,.truncation 3⟩, ⟨26222,.neighbor⟩, ⟨30073,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24033,.truncation 4⟩, ⟨27944,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25919,.truncation 3⟩, ⟨25920,.neighbor⟩, ⟨25922,.truncation 3⟩, ⟨26222,.neighbor⟩, ⟨30073,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage530

private def plans : List Plan := [⟨Stage529.overrides,Stage529.pieces⟩, ⟨Stage530.overrides,Stage530.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 530 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2129 (ordinaryHeadBands% 2129,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 528 Rebate800OrdinaryScanReads526To528.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 528<headSlot k) (high : headSlot k≤530) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 529 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 530 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 529=2129 by decide +kernel] at lower
  rw [show firstHeadScore 530=2130 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2129≤k := lower.trans starts
  have beforeEnd : k<2138 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 528 530
    Rebate800OrdinaryScanReads526To528.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads528To530

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads530To532

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage531

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24047,.truncation 4⟩, ⟨28349,.truncation 2⟩, ⟨31807,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26218,.truncation 3⟩, ⟨30476,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24038,.truncation 4⟩, ⟨27941,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32607,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25926,.truncation 3⟩, ⟨26218,.neighbor⟩, ⟨30071,.truncation 1⟩, ⟨30476,.neighbor⟩, ⟨30480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24029,.truncation 4⟩, ⟨27941,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33407,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25926,.truncation 3⟩, ⟨26218,.neighbor⟩, ⟨30071,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24020,.truncation 4⟩, ⟨27941,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25915,.truncation 3⟩, ⟨26218,.neighbor⟩, ⟨30071,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage531

namespace Stage532

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23985,.truncation 4⟩, ⟨28347,.truncation 2⟩, ⟨31806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26215,.truncation 3⟩, ⟨30474,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23964,.truncation 4⟩, ⟨27938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32606,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25922,.truncation 3⟩, ⟨25923,.neighbor⟩, ⟨25926,.truncation 3⟩, ⟨26215,.neighbor⟩, ⟨30069,.truncation 1⟩, ⟨30474,.neighbor⟩, ⟨30478,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23944,.truncation 4⟩, ⟨27938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33406,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25922,.truncation 3⟩, ⟨25923,.neighbor⟩, ⟨25924,.truncation 3⟩, ⟨25925,.neighbor⟩, ⟨25926,.truncation 3⟩, ⟨26215,.neighbor⟩, ⟨30069,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23924,.truncation 4⟩, ⟨27938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25914,.truncation 3⟩, ⟨26215,.neighbor⟩, ⟨30069,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage532

private def plans : List Plan := [⟨Stage531.overrides,Stage531.pieces⟩, ⟨Stage532.overrides,Stage532.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 532 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2131 (ordinaryHeadBands% 2131,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 530 Rebate800OrdinaryScanReads528To530.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 530<headSlot k) (high : headSlot k≤532) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 531 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 532 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 531=2131 by decide +kernel] at lower
  rw [show firstHeadScore 532=2132 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2131≤k := lower.trans starts
  have beforeEnd : k<2140 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 530 532
    Rebate800OrdinaryScanReads528To530.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads530To532

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads532To534

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage533

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24028,.truncation 4⟩, ⟨28345,.truncation 2⟩, ⟨31805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26212,.truncation 3⟩, ⟨30472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24017,.truncation 4⟩, ⟨27935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25919,.truncation 3⟩, ⟨25920,.neighbor⟩, ⟨25922,.truncation 3⟩, ⟨26212,.neighbor⟩, ⟨30067,.truncation 1⟩, ⟨30472,.neighbor⟩, ⟨30477,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24006,.truncation 4⟩, ⟨27935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25919,.truncation 3⟩, ⟨25920,.neighbor⟩, ⟨25922,.truncation 3⟩, ⟨26212,.neighbor⟩, ⟨30067,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23996,.truncation 4⟩, ⟨27935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25911,.truncation 3⟩, ⟨25912,.neighbor⟩, ⟨25913,.truncation 3⟩, ⟨26212,.neighbor⟩, ⟨30067,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage533

namespace Stage534

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24035,.truncation 4⟩, ⟨28342,.truncation 2⟩, ⟨31804,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26209,.truncation 3⟩, ⟨30470,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24026,.truncation 4⟩, ⟨27932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32604,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25915,.truncation 3⟩, ⟨26209,.neighbor⟩, ⟨30065,.truncation 1⟩, ⟨30470,.neighbor⟩, ⟨30476,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24018,.truncation 4⟩, ⟨27932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33404,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25915,.truncation 3⟩, ⟨26209,.neighbor⟩, ⟨30065,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24009,.truncation 4⟩, ⟨27932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25909,.truncation 3⟩, ⟨26209,.neighbor⟩, ⟨30065,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage534

private def plans : List Plan := [⟨Stage533.overrides,Stage533.pieces⟩, ⟨Stage534.overrides,Stage534.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 534 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2133 (ordinaryHeadBands% 2133,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 532 Rebate800OrdinaryScanReads530To532.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 532<headSlot k) (high : headSlot k≤534) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 533 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 534 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 533=2133 by decide +kernel] at lower
  rw [show firstHeadScore 534=2134 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2133≤k := lower.trans starts
  have beforeEnd : k<2142 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 532 534
    Rebate800OrdinaryScanReads530To532.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads532To534

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads534To536

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage535

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24032,.truncation 4⟩, ⟨28340,.truncation 2⟩, ⟨31803,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26205,.truncation 3⟩, ⟨30468,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24024,.truncation 4⟩, ⟨27929,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32603,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25911,.truncation 3⟩, ⟨25912,.neighbor⟩, ⟨25913,.truncation 3⟩, ⟨26205,.neighbor⟩, ⟨30063,.truncation 1⟩, ⟨30468,.neighbor⟩, ⟨30474,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24016,.truncation 4⟩, ⟨27929,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33403,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25911,.truncation 3⟩, ⟨25912,.neighbor⟩, ⟨25913,.truncation 3⟩, ⟨26205,.neighbor⟩, ⟨30063,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24007,.truncation 4⟩, ⟨27929,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25906,.truncation 3⟩, ⟨26205,.neighbor⟩, ⟨30063,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage535

namespace Stage536

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24019,.truncation 4⟩, ⟨28338,.truncation 2⟩, ⟨31802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26202,.truncation 3⟩, ⟨30466,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24009,.truncation 4⟩, ⟨27926,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32602,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25910,.truncation 3⟩, ⟨26202,.neighbor⟩, ⟨30061,.truncation 1⟩, ⟨30466,.neighbor⟩, ⟨30473,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23999,.truncation 4⟩, ⟨27926,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33402,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25910,.truncation 3⟩, ⟨26202,.neighbor⟩, ⟨30061,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23989,.truncation 4⟩, ⟨27926,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25902,.truncation 3⟩, ⟨26202,.neighbor⟩, ⟨30061,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage536

private def plans : List Plan := [⟨Stage535.overrides,Stage535.pieces⟩, ⟨Stage536.overrides,Stage536.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 536 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2135 (ordinaryHeadBands% 2135,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 534 Rebate800OrdinaryScanReads532To534.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 534<headSlot k) (high : headSlot k≤536) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 535 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 536 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 535=2135 by decide +kernel] at lower
  rw [show firstHeadScore 536=2136 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2135≤k := lower.trans starts
  have beforeEnd : k<2144 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 534 536
    Rebate800OrdinaryScanReads532To534.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads534To536

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads536To538

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage537

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23985,.truncation 4⟩, ⟨28335,.truncation 2⟩, ⟨31801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26198,.truncation 3⟩, ⟨30464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23969,.truncation 4⟩, ⟨27924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25906,.truncation 3⟩, ⟨25907,.neighbor⟩, ⟨25908,.truncation 3⟩, ⟨26198,.neighbor⟩, ⟨30060,.truncation 1⟩, ⟨30464,.neighbor⟩, ⟨30472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23952,.truncation 4⟩, ⟨27924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25906,.truncation 3⟩, ⟨26198,.neighbor⟩, ⟨30060,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23936,.truncation 4⟩, ⟨27924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25899,.truncation 3⟩, ⟨25901,.neighbor⟩, ⟨25902,.truncation 3⟩, ⟨26198,.neighbor⟩, ⟨30060,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage537

namespace Stage538

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24025,.truncation 4⟩, ⟨28333,.truncation 2⟩, ⟨31800,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26195,.truncation 3⟩, ⟨30462,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24017,.truncation 4⟩, ⟨27921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32600,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25906,.truncation 3⟩, ⟨26195,.neighbor⟩, ⟨30057,.truncation 1⟩, ⟨30462,.neighbor⟩, ⟨30470,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24010,.truncation 4⟩, ⟨27921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33400,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25906,.truncation 3⟩, ⟨26195,.neighbor⟩, ⟨30057,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24002,.truncation 4⟩, ⟨27921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25895,.truncation 3⟩, ⟨26195,.neighbor⟩, ⟨30057,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage538

private def plans : List Plan := [⟨Stage537.overrides,Stage537.pieces⟩, ⟨Stage538.overrides,Stage538.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 538 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2137 (ordinaryHeadBands% 2137,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 536 Rebate800OrdinaryScanReads534To536.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 536<headSlot k) (high : headSlot k≤538) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 537 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 538 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 537=2137 by decide +kernel] at lower
  rw [show firstHeadScore 538=2138 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2137≤k := lower.trans starts
  have beforeEnd : k<2146 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 536 538
    Rebate800OrdinaryScanReads534To536.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads536To538

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads538To540

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage539

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24016,.truncation 4⟩, ⟨28331,.truncation 2⟩, ⟨31799,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26192,.truncation 3⟩, ⟨30460,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24007,.truncation 4⟩, ⟨27917,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32599,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25900,.truncation 3⟩, ⟨25901,.neighbor⟩, ⟨25902,.truncation 3⟩, ⟨26192,.neighbor⟩, ⟨30055,.truncation 1⟩, ⟨30460,.neighbor⟩, ⟨30469,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23999,.truncation 4⟩, ⟨27917,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33399,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25899,.truncation 3⟩, ⟨25901,.neighbor⟩, ⟨25902,.truncation 3⟩, ⟨26192,.neighbor⟩, ⟨30055,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23990,.truncation 4⟩, ⟨27917,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25890,.truncation 3⟩, ⟨26192,.neighbor⟩, ⟨30055,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage539

namespace Stage540

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23955,.truncation 4⟩, ⟨28328,.truncation 2⟩, ⟨31798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26188,.truncation 3⟩, ⟨30458,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23934,.truncation 4⟩, ⟨27915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32598,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25898,.truncation 3⟩, ⟨26188,.neighbor⟩, ⟨30054,.truncation 1⟩, ⟨30458,.neighbor⟩, ⟨30468,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23915,.truncation 4⟩, ⟨27915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33398,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25898,.truncation 3⟩, ⟨26188,.neighbor⟩, ⟨30054,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23895,.truncation 4⟩, ⟨27915,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25886,.truncation 3⟩, ⟨25887,.neighbor⟩, ⟨25890,.truncation 3⟩, ⟨26188,.neighbor⟩, ⟨30054,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage540

private def plans : List Plan := [⟨Stage539.overrides,Stage539.pieces⟩, ⟨Stage540.overrides,Stage540.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 540 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2139 (ordinaryHeadBands% 2139,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 538 Rebate800OrdinaryScanReads536To538.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 538<headSlot k) (high : headSlot k≤540) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 539 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 540 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 539=2139 by decide +kernel] at lower
  rw [show firstHeadScore 540=2140 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2139≤k := lower.trans starts
  have beforeEnd : k<2148 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 538 540
    Rebate800OrdinaryScanReads536To538.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads538To540

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads540To542

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage541

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24006,.truncation 4⟩, ⟨28326,.truncation 2⟩, ⟨31797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26185,.truncation 3⟩, ⟨30456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23997,.truncation 4⟩, ⟨27912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25895,.truncation 3⟩, ⟨26185,.neighbor⟩, ⟨30052,.truncation 1⟩, ⟨30456,.neighbor⟩, ⟨30466,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23988,.truncation 4⟩, ⟨27912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25895,.truncation 3⟩, ⟨26185,.neighbor⟩, ⟨30052,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23980,.truncation 4⟩, ⟨27912,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25886,.truncation 3⟩, ⟨26185,.neighbor⟩, ⟨30052,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage541

namespace Stage542

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24001,.truncation 4⟩, ⟨28324,.truncation 2⟩, ⟨31796,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26182,.truncation 3⟩, ⟨30454,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23992,.truncation 4⟩, ⟨27909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32596,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25890,.truncation 3⟩, ⟨26182,.neighbor⟩, ⟨30050,.truncation 1⟩, ⟨30454,.neighbor⟩, ⟨30465,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23983,.truncation 4⟩, ⟨27909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33396,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25890,.truncation 3⟩, ⟨26182,.neighbor⟩, ⟨30050,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23975,.truncation 4⟩, ⟨27909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25882,.truncation 3⟩, ⟨26182,.neighbor⟩, ⟨30050,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage542

private def plans : List Plan := [⟨Stage541.overrides,Stage541.pieces⟩, ⟨Stage542.overrides,Stage542.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 542 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2141 (ordinaryHeadBands% 2141,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 540 Rebate800OrdinaryScanReads538To540.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 540<headSlot k) (high : headSlot k≤542) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 541 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 542 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 541=2141 by decide +kernel] at lower
  rw [show firstHeadScore 542=2142 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2141≤k := lower.trans starts
  have beforeEnd : k<2150 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 540 542
    Rebate800OrdinaryScanReads538To540.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads540To542

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads542To544

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage543

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24003,.truncation 4⟩, ⟨28321,.truncation 2⟩, ⟨31795,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26178,.truncation 3⟩, ⟨30452,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23995,.truncation 4⟩, ⟨27906,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32595,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25886,.truncation 3⟩, ⟨25887,.neighbor⟩, ⟨25888,.truncation 3⟩, ⟨26178,.neighbor⟩, ⟨30048,.truncation 1⟩, ⟨30452,.neighbor⟩, ⟨30463,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23988,.truncation 4⟩, ⟨27906,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33395,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25886,.truncation 3⟩, ⟨26178,.neighbor⟩, ⟨30048,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23980,.truncation 4⟩, ⟨27906,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25874,.truncation 3⟩, ⟨25875,.neighbor⟩, ⟨25877,.truncation 3⟩, ⟨26178,.neighbor⟩, ⟨30048,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage543

namespace Stage544

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23947,.truncation 4⟩, ⟨28319,.truncation 2⟩, ⟨31794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26175,.truncation 3⟩, ⟨30450,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23928,.truncation 4⟩, ⟨27903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32594,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25882,.truncation 3⟩, ⟨25883,.neighbor⟩, ⟨25886,.truncation 3⟩, ⟨26175,.neighbor⟩, ⟨30046,.truncation 1⟩, ⟨30450,.neighbor⟩, ⟨30462,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23910,.truncation 4⟩, ⟨27903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33394,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25882,.truncation 3⟩, ⟨25883,.neighbor⟩, ⟨25886,.truncation 3⟩, ⟨26175,.neighbor⟩, ⟨30046,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23892,.truncation 4⟩, ⟨27903,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25874,.truncation 3⟩, ⟨26175,.neighbor⟩, ⟨30046,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage544

private def plans : List Plan := [⟨Stage543.overrides,Stage543.pieces⟩, ⟨Stage544.overrides,Stage544.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 544 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2143 (ordinaryHeadBands% 2143,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 542 Rebate800OrdinaryScanReads540To542.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 542<headSlot k) (high : headSlot k≤544) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 543 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 544 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 543=2143 by decide +kernel] at lower
  rw [show firstHeadScore 544=2144 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2143≤k := lower.trans starts
  have beforeEnd : k<2152 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 542 544
    Rebate800OrdinaryScanReads540To542.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads542To544

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads544To546

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage545

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23984,.truncation 4⟩, ⟨28317,.truncation 2⟩, ⟨31793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26172,.truncation 3⟩, ⟨30448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23974,.truncation 4⟩, ⟨27900,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25878,.truncation 3⟩, ⟨25879,.neighbor⟩, ⟨25882,.truncation 3⟩, ⟨26172,.neighbor⟩, ⟨30044,.truncation 1⟩, ⟨30448,.neighbor⟩, ⟨30461,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23964,.truncation 4⟩, ⟨27900,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25878,.truncation 3⟩, ⟨25879,.neighbor⟩, ⟨25882,.truncation 3⟩, ⟨26172,.neighbor⟩, ⟨30044,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23955,.truncation 4⟩, ⟨27900,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25870,.truncation 3⟩, ⟨26172,.neighbor⟩, ⟨30044,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage545

namespace Stage546

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23973,.truncation 4⟩, ⟨28314,.truncation 2⟩, ⟨31792,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26168,.truncation 3⟩, ⟨30446,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23962,.truncation 4⟩, ⟨27897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32592,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25877,.truncation 3⟩, ⟨26168,.neighbor⟩, ⟨30042,.truncation 1⟩, ⟨30446,.neighbor⟩, ⟨30460,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23950,.truncation 4⟩, ⟨27897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33392,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25877,.truncation 3⟩, ⟨26168,.neighbor⟩, ⟨30042,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23939,.truncation 4⟩, ⟨27897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25866,.truncation 3⟩, ⟨25867,.neighbor⟩, ⟨25868,.truncation 3⟩, ⟨25869,.neighbor⟩, ⟨25870,.truncation 3⟩, ⟨26168,.neighbor⟩, ⟨30042,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage546

private def plans : List Plan := [⟨Stage545.overrides,Stage545.pieces⟩, ⟨Stage546.overrides,Stage546.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 546 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2145 (ordinaryHeadBands% 2145,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 544 Rebate800OrdinaryScanReads542To544.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 544<headSlot k) (high : headSlot k≤546) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 545 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 546 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 545=2145 by decide +kernel] at lower
  rw [show firstHeadScore 546=2146 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2145≤k := lower.trans starts
  have beforeEnd : k<2154 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 544 546
    Rebate800OrdinaryScanReads542To544.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads544To546

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads546To548

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage547

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23979,.truncation 4⟩, ⟨28312,.truncation 2⟩, ⟨31791,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26165,.truncation 3⟩, ⟨30444,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23970,.truncation 4⟩, ⟨27894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32591,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25874,.truncation 3⟩, ⟨26165,.neighbor⟩, ⟨30040,.truncation 1⟩, ⟨30444,.neighbor⟩, ⟨30458,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23961,.truncation 4⟩, ⟨27894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33391,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25871,.truncation 3⟩, ⟨25872,.neighbor⟩, ⟨25873,.truncation 3⟩, ⟨26165,.neighbor⟩, ⟨30040,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23952,.truncation 4⟩, ⟨27894,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25862,.truncation 3⟩, ⟨26165,.neighbor⟩, ⟨30040,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage547

namespace Stage548

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23972,.truncation 4⟩, ⟨28310,.truncation 2⟩, ⟨31790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26162,.truncation 3⟩, ⟨30442,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23962,.truncation 4⟩, ⟨27891,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32590,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25870,.truncation 3⟩, ⟨26162,.neighbor⟩, ⟨30038,.truncation 1⟩, ⟨30442,.neighbor⟩, ⟨30457,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23952,.truncation 4⟩, ⟨27891,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33390,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25870,.truncation 3⟩, ⟨26162,.neighbor⟩, ⟨30038,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23943,.truncation 4⟩, ⟨27891,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25862,.truncation 3⟩, ⟨26162,.neighbor⟩, ⟨30038,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage548

private def plans : List Plan := [⟨Stage547.overrides,Stage547.pieces⟩, ⟨Stage548.overrides,Stage548.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 548 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2147 (ordinaryHeadBands% 2147,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 546 Rebate800OrdinaryScanReads544To546.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 546<headSlot k) (high : headSlot k≤548) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 547 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 548 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 547=2147 by decide +kernel] at lower
  rw [show firstHeadScore 548=2148 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2147≤k := lower.trans starts
  have beforeEnd : k<2156 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 546 548
    Rebate800OrdinaryScanReads544To546.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads546To548

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads548To550

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage549

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23980,.truncation 4⟩, ⟨28307,.truncation 2⟩, ⟨31789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26158,.truncation 3⟩, ⟨30440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23973,.truncation 4⟩, ⟨27888,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25863,.truncation 3⟩, ⟨25864,.neighbor⟩, ⟨25865,.truncation 3⟩, ⟨26158,.neighbor⟩, ⟨30036,.truncation 1⟩, ⟨30440,.neighbor⟩, ⟨30455,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23966,.truncation 4⟩, ⟨27888,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25863,.truncation 3⟩, ⟨26158,.neighbor⟩, ⟨30036,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23959,.truncation 4⟩, ⟨27888,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25854,.truncation 3⟩, ⟨25857,.neighbor⟩, ⟨25858,.truncation 3⟩, ⟨26158,.neighbor⟩, ⟨30036,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage549

namespace Stage550

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23925,.truncation 4⟩, ⟨28305,.truncation 2⟩, ⟨31788,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26155,.truncation 3⟩, ⟨30438,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23907,.truncation 4⟩, ⟨27885,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32588,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25862,.truncation 3⟩, ⟨26155,.neighbor⟩, ⟨30034,.truncation 1⟩, ⟨30438,.neighbor⟩, ⟨30454,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23890,.truncation 4⟩, ⟨27885,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33388,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25862,.truncation 3⟩, ⟨26155,.neighbor⟩, ⟨30034,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23872,.truncation 4⟩, ⟨27885,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25853,.truncation 3⟩, ⟨26155,.neighbor⟩, ⟨30034,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage550

private def plans : List Plan := [⟨Stage549.overrides,Stage549.pieces⟩, ⟨Stage550.overrides,Stage550.pieces⟩]

def packed := Rebate800OrdinaryBoundary550.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2149 (ordinaryHeadBands% 2149,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 548 Rebate800OrdinaryScanReads546To548.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 548<headSlot k) (high : headSlot k≤550) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 549 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 550 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 549=2149 by decide +kernel] at lower
  rw [show firstHeadScore 550=2150 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2149≤k := lower.trans starts
  have beforeEnd : k<2158 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 548 550
    Rebate800OrdinaryScanReads546To548.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads548To550

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch518To550

theorem certified : Rebate800StageReads.CertifiedBlock 25000 518 550 Rebate800OrdinaryBoundary518.packed Rebate800OrdinaryBoundary550.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads518To520.block).append Rebate800OrdinaryScanReads520To522.block).append Rebate800OrdinaryScanReads522To524.block).append Rebate800OrdinaryScanReads524To526.block).append Rebate800OrdinaryScanReads526To528.block).append Rebate800OrdinaryScanReads528To530.block).append Rebate800OrdinaryScanReads530To532.block).append Rebate800OrdinaryScanReads532To534.block).append Rebate800OrdinaryScanReads534To536.block).append Rebate800OrdinaryScanReads536To538.block).append Rebate800OrdinaryScanReads538To540.block).append Rebate800OrdinaryScanReads540To542.block).append Rebate800OrdinaryScanReads542To544.block).append Rebate800OrdinaryScanReads544To546.block).append Rebate800OrdinaryScanReads546To548.block).append Rebate800OrdinaryScanReads548To550.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch518To550
