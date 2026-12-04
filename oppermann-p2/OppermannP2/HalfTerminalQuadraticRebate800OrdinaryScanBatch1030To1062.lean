import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1030
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1062

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1030To1032

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1031

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21843,.truncation 4⟩, ⟨27178,.truncation 2⟩, ⟨31307,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24547,.truncation 3⟩, ⟨29476,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21828,.truncation 4⟩, ⟨26456,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32107,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24293,.truncation 3⟩, ⟨24547,.neighbor⟩, ⟨29086,.truncation 1⟩, ⟨29476,.neighbor⟩, ⟨29808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21813,.truncation 4⟩, ⟨26456,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32907,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24288,.truncation 3⟩, ⟨24289,.neighbor⟩, ⟨24290,.truncation 3⟩, ⟨24292,.neighbor⟩, ⟨24293,.truncation 3⟩, ⟨24547,.neighbor⟩, ⟨29086,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21799,.truncation 4⟩, ⟨26456,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33707,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24240,.truncation 3⟩, ⟨24241,.neighbor⟩, ⟨24242,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24246,.neighbor⟩, ⟨24248,.truncation 3⟩, ⟨24547,.neighbor⟩, ⟨29086,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1031

namespace Stage1032

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21836,.truncation 4⟩, ⟨27175,.truncation 2⟩, ⟨31306,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24544,.truncation 3⟩, ⟨29474,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21821,.truncation 4⟩, ⟨26453,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32106,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24288,.truncation 3⟩, ⟨24289,.neighbor⟩, ⟨24290,.truncation 3⟩, ⟨24292,.neighbor⟩, ⟨24293,.truncation 3⟩, ⟨24544,.neighbor⟩, ⟨29084,.truncation 1⟩, ⟨29474,.neighbor⟩, ⟨29807,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21806,.truncation 4⟩, ⟨26453,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24285,.truncation 3⟩, ⟨24289,.neighbor⟩, ⟨24290,.truncation 3⟩, ⟨24292,.neighbor⟩, ⟨24293,.truncation 3⟩, ⟨24544,.neighbor⟩, ⟨29084,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21792,.truncation 4⟩, ⟨26453,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33706,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24236,.truncation 3⟩, ⟨24237,.neighbor⟩, ⟨24238,.truncation 3⟩, ⟨24239,.neighbor⟩, ⟨24240,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24544,.neighbor⟩, ⟨29084,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1032

private def plans : List Plan := [⟨Stage1031.overrides,Stage1031.pieces⟩, ⟨Stage1032.overrides,Stage1032.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1032 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2631 (ordinaryHeadBands% 2631,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1030 Rebate800OrdinaryBoundary1030.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1030<headSlot k) (high : headSlot k≤1032) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1031 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1032 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1031=2631 by decide +kernel] at lower
  rw [show firstHeadScore 1032=2632 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2631≤k := lower.trans starts
  have beforeEnd : k<2640 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1030 1032
    Rebate800OrdinaryBoundary1030.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1030To1032

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1032To1034

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1033

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21836,.truncation 4⟩, ⟨27173,.truncation 2⟩, ⟨31305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24540,.truncation 3⟩, ⟨29472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21821,.truncation 4⟩, ⟨26450,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24285,.truncation 3⟩, ⟨24287,.neighbor⟩, ⟨24288,.truncation 3⟩, ⟨24289,.neighbor⟩, ⟨24290,.truncation 3⟩, ⟨24292,.neighbor⟩, ⟨24293,.truncation 3⟩, ⟨24540,.neighbor⟩, ⟨29082,.truncation 1⟩, ⟨29472,.neighbor⟩, ⟨29805,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21807,.truncation 4⟩, ⟨26450,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24282,.truncation 3⟩, ⟨24283,.neighbor⟩, ⟨24285,.truncation 3⟩, ⟨24540,.neighbor⟩, ⟨29082,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21793,.truncation 4⟩, ⟨26450,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24236,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24540,.neighbor⟩, ⟨29082,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1033

namespace Stage1034

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21830,.truncation 4⟩, ⟨27171,.truncation 2⟩, ⟨31304,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24537,.truncation 3⟩, ⟨29470,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21815,.truncation 4⟩, ⟨26447,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32104,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24282,.truncation 3⟩, ⟨24283,.neighbor⟩, ⟨24285,.truncation 3⟩, ⟨24537,.neighbor⟩, ⟨29080,.truncation 1⟩, ⟨29470,.neighbor⟩, ⟨29804,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21800,.truncation 4⟩, ⟨26447,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32904,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24279,.truncation 3⟩, ⟨24280,.neighbor⟩, ⟨24281,.truncation 3⟩, ⟨24283,.neighbor⟩, ⟨24284,.truncation 3⟩, ⟨24537,.neighbor⟩, ⟨29080,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21786,.truncation 4⟩, ⟨26447,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33704,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24236,.truncation 3⟩, ⟨24537,.neighbor⟩, ⟨29080,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1034

private def plans : List Plan := [⟨Stage1033.overrides,Stage1033.pieces⟩, ⟨Stage1034.overrides,Stage1034.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1034 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2633 (ordinaryHeadBands% 2633,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1032 Rebate800OrdinaryScanReads1030To1032.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1032<headSlot k) (high : headSlot k≤1034) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1033 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1034 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1033=2633 by decide +kernel] at lower
  rw [show firstHeadScore 1034=2634 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2633≤k := lower.trans starts
  have beforeEnd : k<2642 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1032 1034
    Rebate800OrdinaryScanReads1030To1032.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1032To1034

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1034To1036

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1035

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21824,.truncation 4⟩, ⟨27169,.truncation 2⟩, ⟨31303,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24534,.truncation 3⟩, ⟨29468,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21809,.truncation 4⟩, ⟨26444,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32103,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24279,.truncation 3⟩, ⟨24280,.neighbor⟩, ⟨24281,.truncation 3⟩, ⟨24283,.neighbor⟩, ⟨24284,.truncation 3⟩, ⟨24534,.neighbor⟩, ⟨29078,.truncation 1⟩, ⟨29468,.neighbor⟩, ⟨29803,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21795,.truncation 4⟩, ⟨26444,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32903,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24279,.truncation 3⟩, ⟨24534,.neighbor⟩, ⟨29078,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21781,.truncation 4⟩, ⟨26444,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33703,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24228,.truncation 3⟩, ⟨24229,.neighbor⟩, ⟨24230,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24234,.neighbor⟩, ⟨24235,.truncation 3⟩, ⟨24534,.neighbor⟩, ⟨29078,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1035

namespace Stage1036

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21817,.truncation 4⟩, ⟨27166,.truncation 2⟩, ⟨31302,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24530,.truncation 3⟩, ⟨29466,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21801,.truncation 4⟩, ⟨26441,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32102,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24279,.truncation 3⟩, ⟨24530,.neighbor⟩, ⟨29076,.truncation 1⟩, ⟨29466,.neighbor⟩, ⟨29802,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21786,.truncation 4⟩, ⟨26441,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24277,.truncation 3⟩, ⟨24530,.neighbor⟩, ⟨29076,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21772,.truncation 4⟩, ⟨26441,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33702,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24228,.truncation 3⟩, ⟨24229,.neighbor⟩, ⟨24230,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24530,.neighbor⟩, ⟨29076,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1036

private def plans : List Plan := [⟨Stage1035.overrides,Stage1035.pieces⟩, ⟨Stage1036.overrides,Stage1036.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1036 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2635 (ordinaryHeadBands% 2635,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1034 Rebate800OrdinaryScanReads1032To1034.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1034<headSlot k) (high : headSlot k≤1036) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1035 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1036 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1035=2635 by decide +kernel] at lower
  rw [show firstHeadScore 1036=2636 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2635≤k := lower.trans starts
  have beforeEnd : k<2644 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1034 1036
    Rebate800OrdinaryScanReads1032To1034.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1034To1036

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1036To1038

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1037

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21813,.truncation 4⟩, ⟨27164,.truncation 2⟩, ⟨31301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24527,.truncation 3⟩, ⟨29464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21797,.truncation 4⟩, ⟨26439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24277,.truncation 3⟩, ⟨24527,.neighbor⟩, ⟨29075,.truncation 1⟩, ⟨29464,.neighbor⟩, ⟨29800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21782,.truncation 4⟩, ⟨26439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24276,.truncation 3⟩, ⟨24527,.neighbor⟩, ⟨29075,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21767,.truncation 4⟩, ⟨26439,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24226,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24527,.neighbor⟩, ⟨29075,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1037

namespace Stage1038

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21807,.truncation 4⟩, ⟨27162,.truncation 2⟩, ⟨31300,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24524,.truncation 3⟩, ⟨29462,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21792,.truncation 4⟩, ⟨26436,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32100,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24276,.truncation 3⟩, ⟨24524,.neighbor⟩, ⟨29073,.truncation 1⟩, ⟨29462,.neighbor⟩, ⟨29799,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21776,.truncation 4⟩, ⟨26436,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32900,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24267,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨24272,.truncation 3⟩, ⟨24275,.neighbor⟩, ⟨24276,.truncation 3⟩, ⟨24524,.neighbor⟩, ⟨29073,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21762,.truncation 4⟩, ⟨26436,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33700,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24225,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24524,.neighbor⟩, ⟨29073,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1038

private def plans : List Plan := [⟨Stage1037.overrides,Stage1037.pieces⟩, ⟨Stage1038.overrides,Stage1038.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1038 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2637 (ordinaryHeadBands% 2637,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1036 Rebate800OrdinaryScanReads1034To1036.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1036<headSlot k) (high : headSlot k≤1038) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1037 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1038 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1037=2637 by decide +kernel] at lower
  rw [show firstHeadScore 1038=2638 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2637≤k := lower.trans starts
  have beforeEnd : k<2646 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1036 1038
    Rebate800OrdinaryScanReads1034To1036.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1036To1038

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1038To1040

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1039

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21815,.truncation 4⟩, ⟨27159,.truncation 2⟩, ⟨31299,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24520,.truncation 3⟩, ⟨29460,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21801,.truncation 4⟩, ⟨26433,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32099,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24267,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨24272,.truncation 3⟩, ⟨24275,.neighbor⟩, ⟨24276,.truncation 3⟩, ⟨24520,.neighbor⟩, ⟨29071,.truncation 1⟩, ⟨29460,.neighbor⟩, ⟨29798,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21788,.truncation 4⟩, ⟨26433,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32899,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24261,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24264,.truncation 3⟩, ⟨24266,.neighbor⟩, ⟨24267,.truncation 3⟩, ⟨24269,.neighbor⟩, ⟨24270,.truncation 3⟩, ⟨24520,.neighbor⟩, ⟨29071,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21775,.truncation 4⟩, ⟨26433,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33699,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24220,.truncation 3⟩, ⟨24221,.neighbor⟩, ⟨24222,.truncation 3⟩, ⟨24520,.neighbor⟩, ⟨29071,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1039

namespace Stage1040

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21798,.truncation 4⟩, ⟨27157,.truncation 2⟩, ⟨31298,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24517,.truncation 3⟩, ⟨29458,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21783,.truncation 4⟩, ⟨26430,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32098,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24264,.truncation 3⟩, ⟨24266,.neighbor⟩, ⟨24267,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨24270,.truncation 3⟩, ⟨24517,.neighbor⟩, ⟨29069,.truncation 1⟩, ⟨29458,.neighbor⟩, ⟨29796,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21768,.truncation 4⟩, ⟨26430,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24261,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24264,.truncation 3⟩, ⟨24517,.neighbor⟩, ⟨29069,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21753,.truncation 4⟩, ⟨26430,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33698,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24214,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨24219,.truncation 3⟩, ⟨24517,.neighbor⟩, ⟨29069,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1040

private def plans : List Plan := [⟨Stage1039.overrides,Stage1039.pieces⟩, ⟨Stage1040.overrides,Stage1040.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1040 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2639 (ordinaryHeadBands% 2639,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1038 Rebate800OrdinaryScanReads1036To1038.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1038<headSlot k) (high : headSlot k≤1040) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1039 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1040 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1039=2639 by decide +kernel] at lower
  rw [show firstHeadScore 1040=2640 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2639≤k := lower.trans starts
  have beforeEnd : k<2648 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1038 1040
    Rebate800OrdinaryScanReads1036To1038.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1038To1040

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1040To1042

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1041

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21799,.truncation 4⟩, ⟨27155,.truncation 2⟩, ⟨31297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24514,.truncation 3⟩, ⟨29456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21784,.truncation 4⟩, ⟨26427,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24261,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24264,.truncation 3⟩, ⟨24514,.neighbor⟩, ⟨29067,.truncation 1⟩, ⟨29456,.neighbor⟩, ⟨29795,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21770,.truncation 4⟩, ⟨26427,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24255,.truncation 3⟩, ⟨24256,.neighbor⟩, ⟨24260,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24263,.truncation 3⟩, ⟨24514,.neighbor⟩, ⟨29067,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21756,.truncation 4⟩, ⟨26427,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24210,.truncation 3⟩, ⟨24211,.neighbor⟩, ⟨24213,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨24218,.truncation 3⟩, ⟨24514,.neighbor⟩, ⟨29067,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1041

namespace Stage1042

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21803,.truncation 4⟩, ⟨27152,.truncation 2⟩, ⟨31296,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24510,.truncation 3⟩, ⟨29454,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21790,.truncation 4⟩, ⟨26424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32096,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24255,.truncation 3⟩, ⟨24256,.neighbor⟩, ⟨24260,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24263,.truncation 3⟩, ⟨24510,.neighbor⟩, ⟨29065,.truncation 1⟩, ⟨29454,.neighbor⟩, ⟨29794,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21777,.truncation 4⟩, ⟨26424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32896,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24253,.truncation 3⟩, ⟨24254,.neighbor⟩, ⟨24255,.truncation 3⟩, ⟨24256,.neighbor⟩, ⟨24258,.truncation 3⟩, ⟨24510,.neighbor⟩, ⟨29065,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21764,.truncation 4⟩, ⟨26424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33696,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24209,.truncation 3⟩, ⟨24211,.neighbor⟩, ⟨24212,.truncation 3⟩, ⟨24510,.neighbor⟩, ⟨29065,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1042

private def plans : List Plan := [⟨Stage1041.overrides,Stage1041.pieces⟩, ⟨Stage1042.overrides,Stage1042.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1042 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2641 (ordinaryHeadBands% 2641,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1040 Rebate800OrdinaryScanReads1038To1040.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1040<headSlot k) (high : headSlot k≤1042) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1041 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1042 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1041=2641 by decide +kernel] at lower
  rw [show firstHeadScore 1042=2642 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2641≤k := lower.trans starts
  have beforeEnd : k<2650 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1040 1042
    Rebate800OrdinaryScanReads1038To1040.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1040To1042

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1042To1044

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1043

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21779,.truncation 4⟩, ⟨27150,.truncation 2⟩, ⟨31295,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24507,.truncation 3⟩, ⟨29452,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21762,.truncation 4⟩, ⟨26421,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32095,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24253,.truncation 3⟩, ⟨24254,.neighbor⟩, ⟨24255,.truncation 3⟩, ⟨24256,.neighbor⟩, ⟨24258,.truncation 3⟩, ⟨24507,.neighbor⟩, ⟨29063,.truncation 1⟩, ⟨29452,.neighbor⟩, ⟨29792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21745,.truncation 4⟩, ⟨26421,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32895,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24250,.truncation 3⟩, ⟨24251,.neighbor⟩, ⟨24252,.truncation 3⟩, ⟨24507,.neighbor⟩, ⟨29063,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21729,.truncation 4⟩, ⟨26421,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33695,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24204,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24209,.truncation 3⟩, ⟨24507,.neighbor⟩, ⟨29063,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1043

namespace Stage1044

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21785,.truncation 4⟩, ⟨27148,.truncation 2⟩, ⟨31294,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24504,.truncation 3⟩, ⟨29450,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21770,.truncation 4⟩, ⟨26418,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32094,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24252,.truncation 3⟩, ⟨24254,.neighbor⟩, ⟨24255,.truncation 3⟩, ⟨24257,.neighbor⟩, ⟨24258,.truncation 3⟩, ⟨24504,.neighbor⟩, ⟨29061,.truncation 1⟩, ⟨29450,.neighbor⟩, ⟨29791,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21756,.truncation 4⟩, ⟨26418,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24248,.truncation 3⟩, ⟨24504,.neighbor⟩, ⟨29061,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21742,.truncation 4⟩, ⟨26418,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33694,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24204,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24207,.truncation 3⟩, ⟨24504,.neighbor⟩, ⟨29061,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1044

private def plans : List Plan := [⟨Stage1043.overrides,Stage1043.pieces⟩, ⟨Stage1044.overrides,Stage1044.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1044 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2643 (ordinaryHeadBands% 2643,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1042 Rebate800OrdinaryScanReads1040To1042.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1042<headSlot k) (high : headSlot k≤1044) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1043 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1044 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1043=2643 by decide +kernel] at lower
  rw [show firstHeadScore 1044=2644 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2643≤k := lower.trans starts
  have beforeEnd : k<2652 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1042 1044
    Rebate800OrdinaryScanReads1040To1042.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1042To1044

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1044To1046

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1045

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21782,.truncation 4⟩, ⟨27145,.truncation 2⟩, ⟨31293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24500,.truncation 3⟩, ⟨29448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21767,.truncation 4⟩, ⟨26415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24249,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨29059,.truncation 1⟩, ⟨29448,.neighbor⟩, ⟨29790,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21753,.truncation 4⟩, ⟨26415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24248,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨29059,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21739,.truncation 4⟩, ⟨26415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24196,.truncation 3⟩, ⟨24197,.neighbor⟩, ⟨24202,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24206,.truncation 3⟩, ⟨24500,.neighbor⟩, ⟨29059,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1045

namespace Stage1046

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21783,.truncation 4⟩, ⟨27143,.truncation 2⟩, ⟨31292,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24497,.truncation 3⟩, ⟨29446,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21769,.truncation 4⟩, ⟨26412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32092,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24248,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨29057,.truncation 1⟩, ⟨29446,.neighbor⟩, ⟨29788,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21755,.truncation 4⟩, ⟨26412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32892,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24242,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24246,.neighbor⟩, ⟨24248,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨29057,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21742,.truncation 4⟩, ⟨26412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33692,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24194,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨24196,.truncation 3⟩, ⟨24197,.neighbor⟩, ⟨24198,.truncation 3⟩, ⟨24199,.neighbor⟩, ⟨24202,.truncation 3⟩, ⟨24497,.neighbor⟩, ⟨29057,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1046

private def plans : List Plan := [⟨Stage1045.overrides,Stage1045.pieces⟩, ⟨Stage1046.overrides,Stage1046.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1046 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2645 (ordinaryHeadBands% 2645,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1044 Rebate800OrdinaryScanReads1042To1044.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1044<headSlot k) (high : headSlot k≤1046) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1045 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1046 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1045=2645 by decide +kernel] at lower
  rw [show firstHeadScore 1046=2646 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2645≤k := lower.trans starts
  have beforeEnd : k<2654 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1044 1046
    Rebate800OrdinaryScanReads1042To1044.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1044To1046

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1046To1048

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1047

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21776,.truncation 4⟩, ⟨27141,.truncation 2⟩, ⟨31291,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24494,.truncation 3⟩, ⟨29444,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21761,.truncation 4⟩, ⟨26409,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32091,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24242,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24246,.neighbor⟩, ⟨24248,.truncation 3⟩, ⟨24494,.neighbor⟩, ⟨29055,.truncation 1⟩, ⟨29444,.neighbor⟩, ⟨29787,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21748,.truncation 4⟩, ⟨26409,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32891,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24236,.truncation 3⟩, ⟨24237,.neighbor⟩, ⟨24238,.truncation 3⟩, ⟨24239,.neighbor⟩, ⟨24240,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24494,.neighbor⟩, ⟨29055,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21734,.truncation 4⟩, ⟨26409,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33691,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24194,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨24196,.truncation 3⟩, ⟨24494,.neighbor⟩, ⟨29055,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1047

namespace Stage1048

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21764,.truncation 4⟩, ⟨27138,.truncation 2⟩, ⟨31290,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24490,.truncation 3⟩, ⟨29442,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21748,.truncation 4⟩, ⟨26406,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32090,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24236,.truncation 3⟩, ⟨24237,.neighbor⟩, ⟨24240,.truncation 3⟩, ⟨24241,.neighbor⟩, ⟨24242,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24246,.neighbor⟩, ⟨24247,.truncation 3⟩, ⟨24490,.neighbor⟩, ⟨29053,.truncation 1⟩, ⟨29442,.neighbor⟩, ⟨29786,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21733,.truncation 4⟩, ⟨26406,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24236,.truncation 3⟩, ⟨24237,.neighbor⟩, ⟨24238,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24490,.neighbor⟩, ⟨29053,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21718,.truncation 4⟩, ⟨26406,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33690,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24190,.truncation 3⟩, ⟨24490,.neighbor⟩, ⟨29053,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1048

private def plans : List Plan := [⟨Stage1047.overrides,Stage1047.pieces⟩, ⟨Stage1048.overrides,Stage1048.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1048 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2647 (ordinaryHeadBands% 2647,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1046 Rebate800OrdinaryScanReads1044To1046.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1046<headSlot k) (high : headSlot k≤1048) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1047 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1048 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1047=2647 by decide +kernel] at lower
  rw [show firstHeadScore 1048=2648 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2647≤k := lower.trans starts
  have beforeEnd : k<2656 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1046 1048
    Rebate800OrdinaryScanReads1044To1046.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1046To1048

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1048To1050

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1049

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21763,.truncation 4⟩, ⟨27136,.truncation 2⟩, ⟨31289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24487,.truncation 3⟩, ⟨29440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21747,.truncation 4⟩, ⟨26403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24236,.truncation 3⟩, ⟨24237,.neighbor⟩, ⟨24238,.truncation 3⟩, ⟨24239,.neighbor⟩, ⟨24240,.truncation 3⟩, ⟨24243,.neighbor⟩, ⟨24244,.truncation 3⟩, ⟨24487,.neighbor⟩, ⟨29051,.truncation 1⟩, ⟨29440,.neighbor⟩, ⟨29784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21733,.truncation 4⟩, ⟨26403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24236,.truncation 3⟩, ⟨24487,.neighbor⟩, ⟨29051,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21718,.truncation 4⟩, ⟨26403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24186,.truncation 3⟩, ⟨24187,.neighbor⟩, ⟨24189,.truncation 3⟩, ⟨24487,.neighbor⟩, ⟨29051,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1049

namespace Stage1050

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21760,.truncation 4⟩, ⟨27134,.truncation 2⟩, ⟨31288,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24484,.truncation 3⟩, ⟨29438,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21745,.truncation 4⟩, ⟨26400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32088,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24236,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨29049,.truncation 1⟩, ⟨29438,.neighbor⟩, ⟨29783,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21731,.truncation 4⟩, ⟨26400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32888,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24230,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24234,.neighbor⟩, ⟨24235,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨29049,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21717,.truncation 4⟩, ⟨26400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33688,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24186,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨29049,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1050

private def plans : List Plan := [⟨Stage1049.overrides,Stage1049.pieces⟩, ⟨Stage1050.overrides,Stage1050.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1050 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2649 (ordinaryHeadBands% 2649,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1048 Rebate800OrdinaryScanReads1046To1048.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1048<headSlot k) (high : headSlot k≤1050) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1049 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1050 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1049=2649 by decide +kernel] at lower
  rw [show firstHeadScore 1050=2650 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2649≤k := lower.trans starts
  have beforeEnd : k<2658 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1048 1050
    Rebate800OrdinaryScanReads1046To1048.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1048To1050

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1050To1052

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1051

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21754,.truncation 4⟩, ⟨27131,.truncation 2⟩, ⟨31287,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24480,.truncation 3⟩, ⟨29436,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21739,.truncation 4⟩, ⟨26397,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32087,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24232,.truncation 3⟩, ⟨24234,.neighbor⟩, ⟨24235,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨29047,.truncation 1⟩, ⟨29436,.neighbor⟩, ⟨29782,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21724,.truncation 4⟩, ⟨26397,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32887,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24228,.truncation 3⟩, ⟨24229,.neighbor⟩, ⟨24230,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24234,.neighbor⟩, ⟨24235,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨29047,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21710,.truncation 4⟩, ⟨26397,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33687,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24176,.truncation 3⟩, ⟨24177,.neighbor⟩, ⟨24182,.truncation 3⟩, ⟨24183,.neighbor⟩, ⟨24184,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨29047,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1051

namespace Stage1052

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21744,.truncation 4⟩, ⟨27129,.truncation 2⟩, ⟨31286,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24477,.truncation 3⟩, ⟨29434,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21728,.truncation 4⟩, ⟨26394,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32086,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24228,.truncation 3⟩, ⟨24229,.neighbor⟩, ⟨24230,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24234,.neighbor⟩, ⟨24235,.truncation 3⟩, ⟨24477,.neighbor⟩, ⟨29045,.truncation 1⟩, ⟨29434,.neighbor⟩, ⟨29780,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21713,.truncation 4⟩, ⟨26394,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24226,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24477,.neighbor⟩, ⟨29045,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21697,.truncation 4⟩, ⟨26394,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33686,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24175,.truncation 3⟩, ⟨24177,.neighbor⟩, ⟨24182,.truncation 3⟩, ⟨24183,.neighbor⟩, ⟨24184,.truncation 3⟩, ⟨24477,.neighbor⟩, ⟨29045,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1052

private def plans : List Plan := [⟨Stage1051.overrides,Stage1051.pieces⟩, ⟨Stage1052.overrides,Stage1052.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1052 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2651 (ordinaryHeadBands% 2651,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1050 Rebate800OrdinaryScanReads1048To1050.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1050<headSlot k) (high : headSlot k≤1052) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1051 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1052 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1051=2651 by decide +kernel] at lower
  rw [show firstHeadScore 1052=2652 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2651≤k := lower.trans starts
  have beforeEnd : k<2660 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1050 1052
    Rebate800OrdinaryScanReads1048To1050.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1050To1052

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1052To1054

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1053

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21744,.truncation 4⟩, ⟨27127,.truncation 2⟩, ⟨31285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24474,.truncation 3⟩, ⟨29432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21729,.truncation 4⟩, ⟨26391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24226,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24231,.neighbor⟩, ⟨24232,.truncation 3⟩, ⟨24474,.neighbor⟩, ⟨29043,.truncation 1⟩, ⟨29432,.neighbor⟩, ⟨29779,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21714,.truncation 4⟩, ⟨26391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24226,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24474,.neighbor⟩, ⟨29043,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21699,.truncation 4⟩, ⟨26391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24175,.truncation 3⟩, ⟨24179,.neighbor⟩, ⟨24180,.truncation 3⟩, ⟨24474,.neighbor⟩, ⟨29043,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1053

namespace Stage1054

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21739,.truncation 4⟩, ⟨27124,.truncation 2⟩, ⟨31284,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24470,.truncation 3⟩, ⟨29430,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21724,.truncation 4⟩, ⟨26388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32084,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24226,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨29041,.truncation 1⟩, ⟨29430,.neighbor⟩, ⟨29778,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21708,.truncation 4⟩, ⟨26388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32884,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24220,.truncation 3⟩, ⟨24221,.neighbor⟩, ⟨24223,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨29041,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21694,.truncation 4⟩, ⟨26388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33684,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24164,.truncation 3⟩, ⟨24165,.neighbor⟩, ⟨24168,.truncation 3⟩, ⟨24169,.neighbor⟩, ⟨24170,.truncation 3⟩, ⟨24172,.neighbor⟩, ⟨24174,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨29041,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1054

private def plans : List Plan := [⟨Stage1053.overrides,Stage1053.pieces⟩, ⟨Stage1054.overrides,Stage1054.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1054 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2653 (ordinaryHeadBands% 2653,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1052 Rebate800OrdinaryScanReads1050To1052.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1052<headSlot k) (high : headSlot k≤1054) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1053 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1054 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1053=2653 by decide +kernel] at lower
  rw [show firstHeadScore 1054=2654 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2653≤k := lower.trans starts
  have beforeEnd : k<2662 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1052 1054
    Rebate800OrdinaryScanReads1050To1052.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1052To1054

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1054To1056

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1055

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21747,.truncation 4⟩, ⟨27122,.truncation 2⟩, ⟨31283,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24467,.truncation 3⟩, ⟨29428,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21735,.truncation 4⟩, ⟨26385,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32083,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24220,.truncation 3⟩, ⟨24221,.neighbor⟩, ⟨24223,.truncation 3⟩, ⟨24227,.neighbor⟩, ⟨24228,.truncation 3⟩, ⟨24467,.neighbor⟩, ⟨29039,.truncation 1⟩, ⟨29428,.neighbor⟩, ⟨29776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21722,.truncation 4⟩, ⟨26385,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32883,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24219,.truncation 3⟩, ⟨24467,.neighbor⟩, ⟨29039,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21709,.truncation 4⟩, ⟨26385,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33683,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24164,.truncation 3⟩, ⟨24165,.neighbor⟩, ⟨24167,.truncation 3⟩, ⟨24467,.neighbor⟩, ⟨29039,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1055

namespace Stage1056

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21714,.truncation 4⟩, ⟨27120,.truncation 2⟩, ⟨31282,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24464,.truncation 3⟩, ⟨29426,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21696,.truncation 4⟩, ⟨26382,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32082,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24219,.truncation 3⟩, ⟨24221,.neighbor⟩, ⟨24222,.truncation 3⟩, ⟨24464,.neighbor⟩, ⟨29037,.truncation 1⟩, ⟨29426,.neighbor⟩, ⟨29775,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21678,.truncation 4⟩, ⟨26382,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24210,.truncation 3⟩, ⟨24211,.neighbor⟩, ⟨24214,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨24218,.truncation 3⟩, ⟨24464,.neighbor⟩, ⟨29037,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21659,.truncation 4⟩, ⟨26382,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33682,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24164,.truncation 3⟩, ⟨24464,.neighbor⟩, ⟨29037,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1056

private def plans : List Plan := [⟨Stage1055.overrides,Stage1055.pieces⟩, ⟨Stage1056.overrides,Stage1056.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1056 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2655 (ordinaryHeadBands% 2655,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1054 Rebate800OrdinaryScanReads1052To1054.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1054<headSlot k) (high : headSlot k≤1056) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1055 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1056 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1055=2655 by decide +kernel] at lower
  rw [show firstHeadScore 1056=2656 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2655≤k := lower.trans starts
  have beforeEnd : k<2664 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1054 1056
    Rebate800OrdinaryScanReads1052To1054.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1054To1056

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1056To1058

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1057

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21728,.truncation 4⟩, ⟨27117,.truncation 2⟩, ⟨31281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24460,.truncation 3⟩, ⟨29424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21713,.truncation 4⟩, ⟨26379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24214,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨24218,.truncation 3⟩, ⟨24460,.neighbor⟩, ⟨29035,.truncation 1⟩, ⟨29424,.neighbor⟩, ⟨29774,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21698,.truncation 4⟩, ⟨26379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24210,.truncation 3⟩, ⟨24211,.neighbor⟩, ⟨24213,.truncation 3⟩, ⟨24460,.neighbor⟩, ⟨29035,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21684,.truncation 4⟩, ⟨26379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24161,.truncation 3⟩, ⟨24460,.neighbor⟩, ⟨29035,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1057

namespace Stage1058

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21730,.truncation 4⟩, ⟨27115,.truncation 2⟩, ⟨31280,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24457,.truncation 3⟩, ⟨29422,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21716,.truncation 4⟩, ⟨26376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32080,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24210,.truncation 3⟩, ⟨24211,.neighbor⟩, ⟨24213,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨29033,.truncation 1⟩, ⟨29422,.neighbor⟩, ⟨29772,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21702,.truncation 4⟩, ⟨26376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32880,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24209,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨29033,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21689,.truncation 4⟩, ⟨26376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33680,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24157,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24160,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨29033,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1058

private def plans : List Plan := [⟨Stage1057.overrides,Stage1057.pieces⟩, ⟨Stage1058.overrides,Stage1058.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1058 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2657 (ordinaryHeadBands% 2657,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1056 Rebate800OrdinaryScanReads1054To1056.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1056<headSlot k) (high : headSlot k≤1058) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1057 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1058 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1057=2657 by decide +kernel] at lower
  rw [show firstHeadScore 1058=2658 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2657≤k := lower.trans starts
  have beforeEnd : k<2666 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1056 1058
    Rebate800OrdinaryScanReads1054To1056.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1056To1058

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1058To1060

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1059

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21718,.truncation 4⟩, ⟨27113,.truncation 2⟩, ⟨31279,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24454,.truncation 3⟩, ⟨29420,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21703,.truncation 4⟩, ⟨26373,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32079,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24209,.truncation 3⟩, ⟨24211,.neighbor⟩, ⟨24212,.truncation 3⟩, ⟨24454,.neighbor⟩, ⟨29031,.truncation 1⟩, ⟨29420,.neighbor⟩, ⟨29771,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21688,.truncation 4⟩, ⟨26373,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32879,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24204,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24208,.truncation 3⟩, ⟨24454,.neighbor⟩, ⟨29031,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21673,.truncation 4⟩, ⟨26373,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33679,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24155,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24160,.truncation 3⟩, ⟨24454,.neighbor⟩, ⟨29031,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1059

namespace Stage1060

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21717,.truncation 4⟩, ⟨27110,.truncation 2⟩, ⟨31278,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24450,.truncation 3⟩, ⟨29418,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21702,.truncation 4⟩, ⟨26370,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32078,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24204,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24208,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨29029,.truncation 1⟩, ⟨29418,.neighbor⟩, ⟨29770,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21688,.truncation 4⟩, ⟨26370,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24202,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24207,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨29029,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21674,.truncation 4⟩, ⟨26370,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33678,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24153,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨29029,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1060

private def plans : List Plan := [⟨Stage1059.overrides,Stage1059.pieces⟩, ⟨Stage1060.overrides,Stage1060.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1060 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2659 (ordinaryHeadBands% 2659,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1058 Rebate800OrdinaryScanReads1056To1058.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1058<headSlot k) (high : headSlot k≤1060) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1059 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1060 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1059=2659 by decide +kernel] at lower
  rw [show firstHeadScore 1060=2660 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2659≤k := lower.trans starts
  have beforeEnd : k<2668 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1058 1060
    Rebate800OrdinaryScanReads1056To1058.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1058To1060

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1060To1062

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1061

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21713,.truncation 4⟩, ⟨27108,.truncation 2⟩, ⟨31277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24447,.truncation 3⟩, ⟨29416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21698,.truncation 4⟩, ⟨26367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24202,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24207,.truncation 3⟩, ⟨24447,.neighbor⟩, ⟨29027,.truncation 1⟩, ⟨29416,.neighbor⟩, ⟨29768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21683,.truncation 4⟩, ⟨26367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24196,.truncation 3⟩, ⟨24197,.neighbor⟩, ⟨24202,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24206,.truncation 3⟩, ⟨24447,.neighbor⟩, ⟨29027,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21669,.truncation 4⟩, ⟨26367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24147,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24152,.truncation 3⟩, ⟨24447,.neighbor⟩, ⟨29027,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1061

namespace Stage1062

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21701,.truncation 4⟩, ⟨27106,.truncation 2⟩, ⟨31276,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24444,.truncation 3⟩, ⟨29414,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21685,.truncation 4⟩, ⟨26364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32076,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24196,.truncation 3⟩, ⟨24197,.neighbor⟩, ⟨24202,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨24206,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨29025,.truncation 1⟩, ⟨29414,.neighbor⟩, ⟨29767,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21669,.truncation 4⟩, ⟨26364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32876,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24194,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨24196,.truncation 3⟩, ⟨24197,.neighbor⟩, ⟨24198,.truncation 3⟩, ⟨24199,.neighbor⟩, ⟨24201,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨29025,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21654,.truncation 4⟩, ⟨26364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33676,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24146,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨29025,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1062

private def plans : List Plan := [⟨Stage1061.overrides,Stage1061.pieces⟩, ⟨Stage1062.overrides,Stage1062.pieces⟩]

def packed := Rebate800OrdinaryBoundary1062.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2661 (ordinaryHeadBands% 2661,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1060 Rebate800OrdinaryScanReads1058To1060.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1060<headSlot k) (high : headSlot k≤1062) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1061 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1062 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1061=2661 by decide +kernel] at lower
  rw [show firstHeadScore 1062=2662 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2661≤k := lower.trans starts
  have beforeEnd : k<2670 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1060 1062
    Rebate800OrdinaryScanReads1058To1060.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1060To1062

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1030To1062

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1030 1062 Rebate800OrdinaryBoundary1030.packed Rebate800OrdinaryBoundary1062.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1030To1032.block).append Rebate800OrdinaryScanReads1032To1034.block).append Rebate800OrdinaryScanReads1034To1036.block).append Rebate800OrdinaryScanReads1036To1038.block).append Rebate800OrdinaryScanReads1038To1040.block).append Rebate800OrdinaryScanReads1040To1042.block).append Rebate800OrdinaryScanReads1042To1044.block).append Rebate800OrdinaryScanReads1044To1046.block).append Rebate800OrdinaryScanReads1046To1048.block).append Rebate800OrdinaryScanReads1048To1050.block).append Rebate800OrdinaryScanReads1050To1052.block).append Rebate800OrdinaryScanReads1052To1054.block).append Rebate800OrdinaryScanReads1054To1056.block).append Rebate800OrdinaryScanReads1056To1058.block).append Rebate800OrdinaryScanReads1058To1060.block).append Rebate800OrdinaryScanReads1060To1062.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1030To1062
