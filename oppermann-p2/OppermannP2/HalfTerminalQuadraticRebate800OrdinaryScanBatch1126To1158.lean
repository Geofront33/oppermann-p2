import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1126
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1158

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1126To1128

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1127

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21425,.truncation 4⟩, ⟨26955,.truncation 2⟩, ⟨31211,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24228,.truncation 3⟩, ⟨29284,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21409,.truncation 4⟩, ⟨26169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32011,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24007,.truncation 3⟩, ⟨24008,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24012,.neighbor⟩, ⟨24013,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24015,.truncation 3⟩, ⟨24018,.neighbor⟩, ⟨24019,.truncation 3⟩, ⟨24228,.neighbor⟩, ⟨28895,.truncation 1⟩, ⟨29284,.neighbor⟩, ⟨29682,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21394,.truncation 4⟩, ⟨26169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32811,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24005,.truncation 3⟩, ⟨24006,.neighbor⟩, ⟨24007,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24228,.neighbor⟩, ⟨28895,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21379,.truncation 4⟩, ⟨26169,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33611,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23952,.truncation 3⟩, ⟨24228,.neighbor⟩, ⟨28895,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1127

namespace Stage1128

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21410,.truncation 4⟩, ⟨26953,.truncation 2⟩, ⟨31210,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24225,.truncation 3⟩, ⟨29282,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21393,.truncation 4⟩, ⟨26166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32010,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24005,.truncation 3⟩, ⟨24006,.neighbor⟩, ⟨24007,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24014,.neighbor⟩, ⟨24015,.truncation 3⟩, ⟨24225,.neighbor⟩, ⟨28893,.truncation 1⟩, ⟨29282,.neighbor⟩, ⟨29680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21376,.truncation 4⟩, ⟨26166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24004,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24225,.neighbor⟩, ⟨28893,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21358,.truncation 4⟩, ⟨26166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33610,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23938,.truncation 3⟩, ⟨23939,.neighbor⟩, ⟨23947,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23951,.truncation 3⟩, ⟨24225,.neighbor⟩, ⟨28893,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1128

private def plans : List Plan := [⟨Stage1127.overrides,Stage1127.pieces⟩, ⟨Stage1128.overrides,Stage1128.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1128 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2727 (ordinaryHeadBands% 2727,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1126 Rebate800OrdinaryBoundary1126.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1126<headSlot k) (high : headSlot k≤1128) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1127 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1128 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1127=2727 by decide +kernel] at lower
  rw [show firstHeadScore 1128=2728 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2727≤k := lower.trans starts
  have beforeEnd : k<2736 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1126 1128
    Rebate800OrdinaryBoundary1126.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1126To1128

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1128To1130

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1129

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21411,.truncation 4⟩, ⟨26951,.truncation 2⟩, ⟨31209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24222,.truncation 3⟩, ⟨29280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21395,.truncation 4⟩, ⟨26163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24005,.truncation 3⟩, ⟨24006,.neighbor⟩, ⟨24007,.truncation 3⟩, ⟨24010,.neighbor⟩, ⟨24011,.truncation 3⟩, ⟨24222,.neighbor⟩, ⟨28891,.truncation 1⟩, ⟨29280,.neighbor⟩, ⟨29679,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21378,.truncation 4⟩, ⟨26163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24002,.neighbor⟩, ⟨24003,.truncation 3⟩, ⟨24222,.neighbor⟩, ⟨28891,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21362,.truncation 4⟩, ⟨26163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23938,.truncation 3⟩, ⟨23940,.neighbor⟩, ⟨23942,.truncation 3⟩, ⟨23943,.neighbor⟩, ⟨23945,.truncation 3⟩, ⟨23946,.neighbor⟩, ⟨23947,.truncation 3⟩, ⟨24222,.neighbor⟩, ⟨28891,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1129

namespace Stage1130

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21406,.truncation 4⟩, ⟨26948,.truncation 2⟩, ⟨31208,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24218,.truncation 3⟩, ⟨29278,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21390,.truncation 4⟩, ⟨26160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32008,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24002,.neighbor⟩, ⟨24004,.truncation 3⟩, ⟨24218,.neighbor⟩, ⟨28889,.truncation 1⟩, ⟨29278,.neighbor⟩, ⟨29678,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21374,.truncation 4⟩, ⟨26160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32808,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24218,.neighbor⟩, ⟨28889,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21358,.truncation 4⟩, ⟨26160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33608,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23938,.truncation 3⟩, ⟨24218,.neighbor⟩, ⟨28889,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1130

private def plans : List Plan := [⟨Stage1129.overrides,Stage1129.pieces⟩, ⟨Stage1130.overrides,Stage1130.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1130 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2729 (ordinaryHeadBands% 2729,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1128 Rebate800OrdinaryScanReads1126To1128.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1128<headSlot k) (high : headSlot k≤1130) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1129 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1130 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1129=2729 by decide +kernel] at lower
  rw [show firstHeadScore 1130=2730 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2729≤k := lower.trans starts
  have beforeEnd : k<2738 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1128 1130
    Rebate800OrdinaryScanReads1126To1128.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1128To1130

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1130To1132

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1131

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21399,.truncation 4⟩, ⟨26946,.truncation 2⟩, ⟨31207,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24215,.truncation 3⟩, ⟨29276,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21383,.truncation 4⟩, ⟨26157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32007,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24001,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨28887,.truncation 1⟩, ⟨29276,.neighbor⟩, ⟨29676,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21366,.truncation 4⟩, ⟨26157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32807,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨28887,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21349,.truncation 4⟩, ⟨26157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33607,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23933,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨23937,.truncation 3⟩, ⟨24215,.neighbor⟩, ⟨28887,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1131

namespace Stage1132

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21401,.truncation 4⟩, ⟨26944,.truncation 2⟩, ⟨31206,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24212,.truncation 3⟩, ⟨29274,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21385,.truncation 4⟩, ⟨26154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32006,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24212,.neighbor⟩, ⟨28885,.truncation 1⟩, ⟨29274,.neighbor⟩, ⟨29675,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21370,.truncation 4⟩, ⟨26154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23993,.truncation 3⟩, ⟨23994,.neighbor⟩, ⟨23995,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24212,.neighbor⟩, ⟨28885,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21354,.truncation 4⟩, ⟨26154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33606,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23933,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨23935,.truncation 3⟩, ⟨24212,.neighbor⟩, ⟨28885,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1132

private def plans : List Plan := [⟨Stage1131.overrides,Stage1131.pieces⟩, ⟨Stage1132.overrides,Stage1132.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1132 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2731 (ordinaryHeadBands% 2731,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1130 Rebate800OrdinaryScanReads1128To1130.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1130<headSlot k) (high : headSlot k≤1132) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1131 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1132 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1131=2731 by decide +kernel] at lower
  rw [show firstHeadScore 1132=2732 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2731≤k := lower.trans starts
  have beforeEnd : k<2740 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1130 1132
    Rebate800OrdinaryScanReads1128To1130.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1130To1132

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1132To1134

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1133

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21387,.truncation 4⟩, ⟨26941,.truncation 2⟩, ⟨31205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24208,.truncation 3⟩, ⟨29272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21370,.truncation 4⟩, ⟨26151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23998,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24208,.neighbor⟩, ⟨28883,.truncation 1⟩, ⟨29272,.neighbor⟩, ⟨29674,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21352,.truncation 4⟩, ⟨26151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23992,.truncation 3⟩, ⟨24208,.neighbor⟩, ⟨28883,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21335,.truncation 4⟩, ⟨26151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23923,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨23928,.neighbor⟩, ⟨23929,.truncation 3⟩, ⟨23930,.neighbor⟩, ⟨23932,.truncation 3⟩, ⟨24208,.neighbor⟩, ⟨28883,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1133

namespace Stage1134

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21391,.truncation 4⟩, ⟨26939,.truncation 2⟩, ⟨31204,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24205,.truncation 3⟩, ⟨29270,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21375,.truncation 4⟩, ⟨26148,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32004,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23993,.truncation 3⟩, ⟨23999,.neighbor⟩, ⟨24000,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨28881,.truncation 1⟩, ⟨29270,.neighbor⟩, ⟨29672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21360,.truncation 4⟩, ⟨26148,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32804,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23985,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨23991,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨28881,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21344,.truncation 4⟩, ⟨26148,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33604,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23923,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨23928,.neighbor⟩, ⟨23929,.truncation 3⟩, ⟨24205,.neighbor⟩, ⟨28881,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1134

private def plans : List Plan := [⟨Stage1133.overrides,Stage1133.pieces⟩, ⟨Stage1134.overrides,Stage1134.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1134 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2733 (ordinaryHeadBands% 2733,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1132 Rebate800OrdinaryScanReads1130To1132.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1132<headSlot k) (high : headSlot k≤1134) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1133 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1134 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1133=2733 by decide +kernel] at lower
  rw [show firstHeadScore 1134=2734 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2733≤k := lower.trans starts
  have beforeEnd : k<2742 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1132 1134
    Rebate800OrdinaryScanReads1130To1132.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1132To1134

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1134To1136

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1135

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21385,.truncation 4⟩, ⟨26937,.truncation 2⟩, ⟨31203,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24202,.truncation 3⟩, ⟨29268,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21368,.truncation 4⟩, ⟨26145,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32003,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23985,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨23992,.truncation 3⟩, ⟨24202,.neighbor⟩, ⟨28879,.truncation 1⟩, ⟨29268,.neighbor⟩, ⟨29671,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21352,.truncation 4⟩, ⟨26145,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32803,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23983,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨23989,.truncation 3⟩, ⟨24202,.neighbor⟩, ⟨28879,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21336,.truncation 4⟩, ⟨26145,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33603,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23922,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨24202,.neighbor⟩, ⟨28879,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1135

namespace Stage1136

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21386,.truncation 4⟩, ⟨26934,.truncation 2⟩, ⟨31202,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24198,.truncation 3⟩, ⟨29266,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21372,.truncation 4⟩, ⟨26142,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32002,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23983,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨23987,.neighbor⟩, ⟨23991,.truncation 3⟩, ⟨24198,.neighbor⟩, ⟨28877,.truncation 1⟩, ⟨29266,.neighbor⟩, ⟨29670,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21356,.truncation 4⟩, ⟨26142,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23978,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23982,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨24198,.neighbor⟩, ⟨28877,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21342,.truncation 4⟩, ⟨26142,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33602,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23922,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23925,.truncation 3⟩, ⟨24198,.neighbor⟩, ⟨28877,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1136

private def plans : List Plan := [⟨Stage1135.overrides,Stage1135.pieces⟩, ⟨Stage1136.overrides,Stage1136.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1136 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2735 (ordinaryHeadBands% 2735,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1134 Rebate800OrdinaryScanReads1132To1134.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1134<headSlot k) (high : headSlot k≤1136) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1135 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1136 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1135=2735 by decide +kernel] at lower
  rw [show firstHeadScore 1136=2736 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2735≤k := lower.trans starts
  have beforeEnd : k<2744 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1134 1136
    Rebate800OrdinaryScanReads1132To1134.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1134To1136

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1136To1138

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1137

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21364,.truncation 4⟩, ⟨26932,.truncation 2⟩, ⟨31201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24195,.truncation 3⟩, ⟨29264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21345,.truncation 4⟩, ⟨26139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23982,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨28875,.truncation 1⟩, ⟨29264,.neighbor⟩, ⟨29669,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21327,.truncation 4⟩, ⟨26139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23981,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨28875,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21309,.truncation 4⟩, ⟨26139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23915,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23919,.truncation 3⟩, ⟨23920,.neighbor⟩, ⟨23921,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨28875,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1137

namespace Stage1138

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21367,.truncation 4⟩, ⟨26930,.truncation 2⟩, ⟨31200,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24192,.truncation 3⟩, ⟨29262,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21350,.truncation 4⟩, ⟨26136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32000,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23977,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23982,.truncation 3⟩, ⟨23984,.neighbor⟩, ⟨23985,.truncation 3⟩, ⟨24192,.neighbor⟩, ⟨28873,.truncation 1⟩, ⟨29262,.neighbor⟩, ⟨29667,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21332,.truncation 4⟩, ⟨26136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32800,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23980,.truncation 3⟩, ⟨24192,.neighbor⟩, ⟨28873,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21315,.truncation 4⟩, ⟨26136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33600,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23918,.truncation 3⟩, ⟨23920,.neighbor⟩, ⟨23921,.truncation 3⟩, ⟨24192,.neighbor⟩, ⟨28873,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1138

private def plans : List Plan := [⟨Stage1137.overrides,Stage1137.pieces⟩, ⟨Stage1138.overrides,Stage1138.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1138 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2737 (ordinaryHeadBands% 2737,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1136 Rebate800OrdinaryScanReads1134To1136.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1136<headSlot k) (high : headSlot k≤1138) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1137 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1138 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1137=2737 by decide +kernel] at lower
  rw [show firstHeadScore 1138=2738 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2737≤k := lower.trans starts
  have beforeEnd : k<2746 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1136 1138
    Rebate800OrdinaryScanReads1134To1136.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1136To1138

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1138To1140

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1139

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21367,.truncation 4⟩, ⟨26928,.truncation 2⟩, ⟨31199,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24189,.truncation 3⟩, ⟨29260,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21351,.truncation 4⟩, ⟨26133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31999,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨23979,.neighbor⟩, ⟨23981,.truncation 3⟩, ⟨24189,.neighbor⟩, ⟨28871,.truncation 1⟩, ⟨29260,.neighbor⟩, ⟨29666,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21335,.truncation 4⟩, ⟨26133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32799,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨24189,.neighbor⟩, ⟨28871,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21318,.truncation 4⟩, ⟨26133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33599,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23917,.truncation 3⟩, ⟨24189,.neighbor⟩, ⟨28871,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1139

namespace Stage1140

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21358,.truncation 4⟩, ⟨26925,.truncation 2⟩, ⟨31198,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24186,.truncation 3⟩, ⟨29258,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21341,.truncation 4⟩, ⟨26130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31998,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23973,.truncation 3⟩, ⟨23974,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨24186,.neighbor⟩, ⟨28869,.truncation 1⟩, ⟨29258,.neighbor⟩, ⟨29665,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21324,.truncation 4⟩, ⟨26130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23966,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨23969,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨23973,.truncation 3⟩, ⟨23975,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨24186,.neighbor⟩, ⟨28869,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21306,.truncation 4⟩, ⟨26130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33598,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23909,.truncation 3⟩, ⟨23912,.neighbor⟩, ⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23917,.truncation 3⟩, ⟨24186,.neighbor⟩, ⟨28869,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1140

private def plans : List Plan := [⟨Stage1139.overrides,Stage1139.pieces⟩, ⟨Stage1140.overrides,Stage1140.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1140 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2739 (ordinaryHeadBands% 2739,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1138 Rebate800OrdinaryScanReads1136To1138.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1138<headSlot k) (high : headSlot k≤1140) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1139 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1140 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1139=2739 by decide +kernel] at lower
  rw [show firstHeadScore 1140=2740 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2739≤k := lower.trans starts
  have beforeEnd : k<2748 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1138 1140
    Rebate800OrdinaryScanReads1136To1138.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1138To1140

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1140To1142

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1141

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21356,.truncation 4⟩, ⟨26923,.truncation 2⟩, ⟨31197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24182,.truncation 3⟩, ⟨29256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21339,.truncation 4⟩, ⟨26127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23966,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨23969,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨23973,.truncation 3⟩, ⟨23975,.neighbor⟩, ⟨23977,.truncation 3⟩, ⟨24182,.neighbor⟩, ⟨28867,.truncation 1⟩, ⟨29256,.neighbor⟩, ⟨29664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21323,.truncation 4⟩, ⟨26127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23966,.truncation 3⟩, ⟨24182,.neighbor⟩, ⟨28867,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21306,.truncation 4⟩, ⟨26127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23908,.truncation 3⟩, ⟨24182,.neighbor⟩, ⟨28867,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1141

namespace Stage1142

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21356,.truncation 4⟩, ⟨26921,.truncation 2⟩, ⟨31196,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24179,.truncation 3⟩, ⟨29254,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21341,.truncation 4⟩, ⟨26124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31996,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23966,.truncation 3⟩, ⟨23967,.neighbor⟩, ⟨23969,.truncation 3⟩, ⟨23970,.neighbor⟩, ⟨23971,.truncation 3⟩, ⟨23972,.neighbor⟩, ⟨23973,.truncation 3⟩, ⟨23975,.neighbor⟩, ⟨23976,.truncation 3⟩, ⟨24179,.neighbor⟩, ⟨28865,.truncation 1⟩, ⟨29254,.neighbor⟩, ⟨29662,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21325,.truncation 4⟩, ⟨26124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32796,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23965,.truncation 3⟩, ⟨24179,.neighbor⟩, ⟨28865,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21309,.truncation 4⟩, ⟨26124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33596,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23902,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23906,.truncation 3⟩, ⟨23907,.neighbor⟩, ⟨23908,.truncation 3⟩, ⟨24179,.neighbor⟩, ⟨28865,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1142

private def plans : List Plan := [⟨Stage1141.overrides,Stage1141.pieces⟩, ⟨Stage1142.overrides,Stage1142.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1142 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2741 (ordinaryHeadBands% 2741,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1140 Rebate800OrdinaryScanReads1138To1140.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1140<headSlot k) (high : headSlot k≤1142) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1141 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1142 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1141=2741 by decide +kernel] at lower
  rw [show firstHeadScore 1142=2742 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2741≤k := lower.trans starts
  have beforeEnd : k<2750 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1140 1142
    Rebate800OrdinaryScanReads1138To1140.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1140To1142

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1142To1144

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1143

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21358,.truncation 4⟩, ⟨26918,.truncation 2⟩, ⟨31195,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24176,.truncation 3⟩, ⟨29252,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21343,.truncation 4⟩, ⟨26121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31995,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23966,.truncation 3⟩, ⟨24176,.neighbor⟩, ⟨28863,.truncation 1⟩, ⟨29252,.neighbor⟩, ⟨29661,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21329,.truncation 4⟩, ⟨26121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32795,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23960,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23964,.truncation 3⟩, ⟨24176,.neighbor⟩, ⟨28863,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21314,.truncation 4⟩, ⟨26121,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33595,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23905,.truncation 3⟩, ⟨24176,.neighbor⟩, ⟨28863,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1143

namespace Stage1144

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21346,.truncation 4⟩, ⟨26916,.truncation 2⟩, ⟨31194,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24172,.truncation 3⟩, ⟨29250,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21329,.truncation 4⟩, ⟨26118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31994,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23964,.truncation 3⟩, ⟨24172,.neighbor⟩, ⟨28861,.truncation 1⟩, ⟨29250,.neighbor⟩, ⟨29659,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21313,.truncation 4⟩, ⟨26118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23959,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23962,.truncation 3⟩, ⟨23963,.neighbor⟩, ⟨23964,.truncation 3⟩, ⟨24172,.neighbor⟩, ⟨28861,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21297,.truncation 4⟩, ⟨26118,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33594,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23896,.truncation 3⟩, ⟨23897,.neighbor⟩, ⟨23899,.truncation 3⟩, ⟨23900,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨23904,.neighbor⟩, ⟨23905,.truncation 3⟩, ⟨24172,.neighbor⟩, ⟨28861,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1144

private def plans : List Plan := [⟨Stage1143.overrides,Stage1143.pieces⟩, ⟨Stage1144.overrides,Stage1144.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1144 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2743 (ordinaryHeadBands% 2743,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1142 Rebate800OrdinaryScanReads1140To1142.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1142<headSlot k) (high : headSlot k≤1144) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1143 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1144 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1143=2743 by decide +kernel] at lower
  rw [show firstHeadScore 1144=2744 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2743≤k := lower.trans starts
  have beforeEnd : k<2752 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1142 1144
    Rebate800OrdinaryScanReads1140To1142.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1142To1144

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1144To1146

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1145

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21339,.truncation 4⟩, ⟨26914,.truncation 2⟩, ⟨31193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24169,.truncation 3⟩, ⟨29248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21322,.truncation 4⟩, ⟨26115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23960,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23962,.truncation 3⟩, ⟨23963,.neighbor⟩, ⟨23964,.truncation 3⟩, ⟨24169,.neighbor⟩, ⟨28859,.truncation 1⟩, ⟨29248,.neighbor⟩, ⟨29658,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21305,.truncation 4⟩, ⟨26115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23956,.truncation 3⟩, ⟨23958,.neighbor⟩, ⟨23959,.truncation 3⟩, ⟨24169,.neighbor⟩, ⟨28859,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21289,.truncation 4⟩, ⟨26115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23896,.truncation 3⟩, ⟨23897,.neighbor⟩, ⟨23899,.truncation 3⟩, ⟨23900,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨24169,.neighbor⟩, ⟨28859,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1145

namespace Stage1146

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21328,.truncation 4⟩, ⟨26912,.truncation 2⟩, ⟨31192,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24166,.truncation 3⟩, ⟨29246,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21310,.truncation 4⟩, ⟨26112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31992,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23959,.truncation 3⟩, ⟨23961,.neighbor⟩, ⟨23962,.truncation 3⟩, ⟨24166,.neighbor⟩, ⟨28857,.truncation 1⟩, ⟨29246,.neighbor⟩, ⟨29657,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21292,.truncation 4⟩, ⟨26112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32792,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23953,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨23956,.truncation 3⟩, ⟨23958,.neighbor⟩, ⟨23959,.truncation 3⟩, ⟨24166,.neighbor⟩, ⟨28857,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21274,.truncation 4⟩, ⟨26112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33592,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23891,.truncation 3⟩, ⟨23892,.neighbor⟩, ⟨23894,.truncation 3⟩, ⟨24166,.neighbor⟩, ⟨28857,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1146

private def plans : List Plan := [⟨Stage1145.overrides,Stage1145.pieces⟩, ⟨Stage1146.overrides,Stage1146.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1146 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2745 (ordinaryHeadBands% 2745,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1144 Rebate800OrdinaryScanReads1142To1144.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1144<headSlot k) (high : headSlot k≤1146) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1145 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1146 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1145=2745 by decide +kernel] at lower
  rw [show firstHeadScore 1146=2746 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2745≤k := lower.trans starts
  have beforeEnd : k<2754 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1144 1146
    Rebate800OrdinaryScanReads1142To1144.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1144To1146

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1146To1148

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1147

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21328,.truncation 4⟩, ⟨26909,.truncation 2⟩, ⟨31191,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24162,.truncation 3⟩, ⟨29244,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21310,.truncation 4⟩, ⟨26109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31991,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23953,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨23956,.truncation 3⟩, ⟨23958,.neighbor⟩, ⟨23959,.truncation 3⟩, ⟨24162,.neighbor⟩, ⟨28855,.truncation 1⟩, ⟨29244,.neighbor⟩, ⟨29656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21293,.truncation 4⟩, ⟨26109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32791,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23952,.truncation 3⟩, ⟨24162,.neighbor⟩, ⟨28855,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21276,.truncation 4⟩, ⟨26109,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33591,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23891,.truncation 3⟩, ⟨24162,.neighbor⟩, ⟨28855,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1147

namespace Stage1148

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21324,.truncation 4⟩, ⟨26907,.truncation 2⟩, ⟨31190,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24159,.truncation 3⟩, ⟨29242,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21306,.truncation 4⟩, ⟨26106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31990,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23953,.truncation 3⟩, ⟨23954,.neighbor⟩, ⟨23956,.truncation 3⟩, ⟨23958,.neighbor⟩, ⟨23959,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨28853,.truncation 1⟩, ⟨29242,.neighbor⟩, ⟨29654,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21289,.truncation 4⟩, ⟨26106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23938,.truncation 3⟩, ⟨23939,.neighbor⟩, ⟨23948,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23951,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨28853,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21272,.truncation 4⟩, ⟨26106,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33590,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23886,.truncation 3⟩, ⟨23888,.neighbor⟩, ⟨23891,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨28853,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1148

private def plans : List Plan := [⟨Stage1147.overrides,Stage1147.pieces⟩, ⟨Stage1148.overrides,Stage1148.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1148 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2747 (ordinaryHeadBands% 2747,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1146 Rebate800OrdinaryScanReads1144To1146.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1146<headSlot k) (high : headSlot k≤1148) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1147 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1148 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1147=2747 by decide +kernel] at lower
  rw [show firstHeadScore 1148=2748 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2747≤k := lower.trans starts
  have beforeEnd : k<2756 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1146 1148
    Rebate800OrdinaryScanReads1144To1146.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1146To1148

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1148To1150

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1149

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21319,.truncation 4⟩, ⟨26905,.truncation 2⟩, ⟨31189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24156,.truncation 3⟩, ⟨29240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21302,.truncation 4⟩, ⟨26103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23949,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23952,.truncation 3⟩, ⟨24156,.neighbor⟩, ⟨28851,.truncation 1⟩, ⟨29240,.neighbor⟩, ⟨29653,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21284,.truncation 4⟩, ⟨26103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23938,.truncation 3⟩, ⟨23939,.neighbor⟩, ⟨23945,.truncation 3⟩, ⟨23946,.neighbor⟩, ⟨23947,.truncation 3⟩, ⟨24156,.neighbor⟩, ⟨28851,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21267,.truncation 4⟩, ⟨26103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23884,.truncation 3⟩, ⟨24156,.neighbor⟩, ⟨28851,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1149

namespace Stage1150

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21317,.truncation 4⟩, ⟨26902,.truncation 2⟩, ⟨31188,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24152,.truncation 3⟩, ⟨29238,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21300,.truncation 4⟩, ⟨26100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31988,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23938,.truncation 3⟩, ⟨23939,.neighbor⟩, ⟨23947,.truncation 3⟩, ⟨23950,.neighbor⟩, ⟨23951,.truncation 3⟩, ⟨24152,.neighbor⟩, ⟨28849,.truncation 1⟩, ⟨29238,.neighbor⟩, ⟨29652,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21284,.truncation 4⟩, ⟨26100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32788,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23938,.truncation 3⟩, ⟨23941,.neighbor⟩, ⟨23942,.truncation 3⟩, ⟨23946,.neighbor⟩, ⟨23947,.truncation 3⟩, ⟨24152,.neighbor⟩, ⟨28849,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21267,.truncation 4⟩, ⟨26100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33588,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23882,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨23884,.truncation 3⟩, ⟨24152,.neighbor⟩, ⟨28849,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1150

private def plans : List Plan := [⟨Stage1149.overrides,Stage1149.pieces⟩, ⟨Stage1150.overrides,Stage1150.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1150 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2749 (ordinaryHeadBands% 2749,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1148 Rebate800OrdinaryScanReads1146To1148.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1148<headSlot k) (high : headSlot k≤1150) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1149 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1150 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1149=2749 by decide +kernel] at lower
  rw [show firstHeadScore 1150=2750 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2749≤k := lower.trans starts
  have beforeEnd : k<2758 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1148 1150
    Rebate800OrdinaryScanReads1146To1148.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1148To1150

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1150To1152

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1151

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21311,.truncation 4⟩, ⟨26900,.truncation 2⟩, ⟨31187,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24149,.truncation 3⟩, ⟨29236,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21293,.truncation 4⟩, ⟨26097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31987,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23938,.truncation 3⟩, ⟨23940,.neighbor⟩, ⟨23942,.truncation 3⟩, ⟨23943,.neighbor⟩, ⟨23945,.truncation 3⟩, ⟨23946,.neighbor⟩, ⟨23947,.truncation 3⟩, ⟨24149,.neighbor⟩, ⟨28847,.truncation 1⟩, ⟨29236,.neighbor⟩, ⟨29650,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21276,.truncation 4⟩, ⟨26097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32787,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23937,.truncation 3⟩, ⟨24149,.neighbor⟩, ⟨28847,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21259,.truncation 4⟩, ⟨26097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33587,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23880,.truncation 3⟩, ⟨23881,.neighbor⟩, ⟨23882,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨23884,.truncation 3⟩, ⟨24149,.neighbor⟩, ⟨28847,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1151

namespace Stage1152

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21309,.truncation 4⟩, ⟨26898,.truncation 2⟩, ⟨31186,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24146,.truncation 3⟩, ⟨29234,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21292,.truncation 4⟩, ⟨26094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31986,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23938,.truncation 3⟩, ⟨24146,.neighbor⟩, ⟨28845,.truncation 1⟩, ⟨29234,.neighbor⟩, ⟨29649,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21275,.truncation 4⟩, ⟨26094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23933,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨23937,.truncation 3⟩, ⟨24146,.neighbor⟩, ⟨28845,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21258,.truncation 4⟩, ⟨26094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33586,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23876,.truncation 3⟩, ⟨23878,.neighbor⟩, ⟨23880,.truncation 3⟩, ⟨24146,.neighbor⟩, ⟨28845,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1152

private def plans : List Plan := [⟨Stage1151.overrides,Stage1151.pieces⟩, ⟨Stage1152.overrides,Stage1152.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1152 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2751 (ordinaryHeadBands% 2751,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1150 Rebate800OrdinaryScanReads1148To1150.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1150<headSlot k) (high : headSlot k≤1152) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1151 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1152 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1151=2751 by decide +kernel] at lower
  rw [show firstHeadScore 1152=2752 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2751≤k := lower.trans starts
  have beforeEnd : k<2760 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1150 1152
    Rebate800OrdinaryScanReads1148To1150.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1150To1152

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1152To1154

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1153

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21304,.truncation 4⟩, ⟨26895,.truncation 2⟩, ⟨31185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24142,.truncation 3⟩, ⟨29232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21287,.truncation 4⟩, ⟨26091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23937,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨28843,.truncation 1⟩, ⟨29232,.neighbor⟩, ⟨29648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21271,.truncation 4⟩, ⟨26091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23933,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨23935,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨28843,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21254,.truncation 4⟩, ⟨26091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23876,.truncation 3⟩, ⟨23878,.neighbor⟩, ⟨23879,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨28843,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1153

namespace Stage1154

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21300,.truncation 4⟩, ⟨26893,.truncation 2⟩, ⟨31184,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24139,.truncation 3⟩, ⟨29230,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21283,.truncation 4⟩, ⟨26088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31984,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23933,.truncation 3⟩, ⟨23934,.neighbor⟩, ⟨23935,.truncation 3⟩, ⟨24139,.neighbor⟩, ⟨28841,.truncation 1⟩, ⟨29230,.neighbor⟩, ⟨29646,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21266,.truncation 4⟩, ⟨26088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32784,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23923,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨23928,.neighbor⟩, ⟨23929,.truncation 3⟩, ⟨23930,.neighbor⟩, ⟨23932,.truncation 3⟩, ⟨24139,.neighbor⟩, ⟨28841,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21250,.truncation 4⟩, ⟨26088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33584,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23870,.truncation 3⟩, ⟨23871,.neighbor⟩, ⟨23873,.truncation 3⟩, ⟨24139,.neighbor⟩, ⟨28841,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1154

private def plans : List Plan := [⟨Stage1153.overrides,Stage1153.pieces⟩, ⟨Stage1154.overrides,Stage1154.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1154 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2753 (ordinaryHeadBands% 2753,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1152 Rebate800OrdinaryScanReads1150To1152.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1152<headSlot k) (high : headSlot k≤1154) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1153 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1154 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1153=2753 by decide +kernel] at lower
  rw [show firstHeadScore 1154=2754 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2753≤k := lower.trans starts
  have beforeEnd : k<2762 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1152 1154
    Rebate800OrdinaryScanReads1150To1152.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1152To1154

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1154To1156

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1155

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21297,.truncation 4⟩, ⟨26891,.truncation 2⟩, ⟨31183,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24136,.truncation 3⟩, ⟨29228,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21280,.truncation 4⟩, ⟨26085,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31983,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23923,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨23927,.neighbor⟩, ⟨23929,.truncation 3⟩, ⟨23930,.neighbor⟩, ⟨23933,.truncation 3⟩, ⟨24136,.neighbor⟩, ⟨28839,.truncation 1⟩, ⟨29228,.neighbor⟩, ⟨29645,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21263,.truncation 4⟩, ⟨26085,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32783,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23923,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨24136,.neighbor⟩, ⟨28839,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21247,.truncation 4⟩, ⟨26085,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33583,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23870,.truncation 3⟩, ⟨24136,.neighbor⟩, ⟨28839,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1155

namespace Stage1156

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21285,.truncation 4⟩, ⟨26888,.truncation 2⟩, ⟨31182,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24132,.truncation 3⟩, ⟨29226,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21266,.truncation 4⟩, ⟨26082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31982,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23923,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨23928,.neighbor⟩, ⟨23929,.truncation 3⟩, ⟨23930,.neighbor⟩, ⟨23931,.truncation 3⟩, ⟨24132,.neighbor⟩, ⟨28837,.truncation 1⟩, ⟨29226,.neighbor⟩, ⟨29644,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21248,.truncation 4⟩, ⟨26082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23922,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨24132,.neighbor⟩, ⟨28837,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21231,.truncation 4⟩, ⟨26082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33582,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23861,.truncation 3⟩, ⟨23862,.neighbor⟩, ⟨23865,.truncation 3⟩, ⟨23867,.neighbor⟩, ⟨23870,.truncation 3⟩, ⟨24132,.neighbor⟩, ⟨28837,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1156

private def plans : List Plan := [⟨Stage1155.overrides,Stage1155.pieces⟩, ⟨Stage1156.overrides,Stage1156.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1156 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2755 (ordinaryHeadBands% 2755,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1154 Rebate800OrdinaryScanReads1152To1154.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1154<headSlot k) (high : headSlot k≤1156) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1155 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1156 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1155=2755 by decide +kernel] at lower
  rw [show firstHeadScore 1156=2756 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2755≤k := lower.trans starts
  have beforeEnd : k<2764 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1154 1156
    Rebate800OrdinaryScanReads1152To1154.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1154To1156

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1156To1158

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1157

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21283,.truncation 4⟩, ⟨26886,.truncation 2⟩, ⟨31181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24129,.truncation 3⟩, ⟨29224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21265,.truncation 4⟩, ⟨26079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23922,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨24129,.neighbor⟩, ⟨28835,.truncation 1⟩, ⟨29224,.neighbor⟩, ⟨29642,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21248,.truncation 4⟩, ⟨26079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23922,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23925,.truncation 3⟩, ⟨24129,.neighbor⟩, ⟨28835,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21231,.truncation 4⟩, ⟨26079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23861,.truncation 3⟩, ⟨23862,.neighbor⟩, ⟨23864,.truncation 3⟩, ⟨23867,.neighbor⟩, ⟨23870,.truncation 3⟩, ⟨24129,.neighbor⟩, ⟨28835,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1157

namespace Stage1158

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21279,.truncation 4⟩, ⟨26884,.truncation 2⟩, ⟨31180,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24126,.truncation 3⟩, ⟨29222,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21261,.truncation 4⟩, ⟨26076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31980,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23922,.truncation 3⟩, ⟨23924,.neighbor⟩, ⟨23926,.truncation 3⟩, ⟨24126,.neighbor⟩, ⟨28833,.truncation 1⟩, ⟨29222,.neighbor⟩, ⟨29641,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21244,.truncation 4⟩, ⟨26076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32780,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23915,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23919,.truncation 3⟩, ⟨23920,.neighbor⟩, ⟨23921,.truncation 3⟩, ⟨24126,.neighbor⟩, ⟨28833,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21226,.truncation 4⟩, ⟨26076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33580,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23859,.truncation 3⟩, ⟨23860,.neighbor⟩, ⟨23861,.truncation 3⟩, ⟨24126,.neighbor⟩, ⟨28833,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1158

private def plans : List Plan := [⟨Stage1157.overrides,Stage1157.pieces⟩, ⟨Stage1158.overrides,Stage1158.pieces⟩]

def packed := Rebate800OrdinaryBoundary1158.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2757 (ordinaryHeadBands% 2757,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1156 Rebate800OrdinaryScanReads1154To1156.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1156<headSlot k) (high : headSlot k≤1158) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1157 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1158 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1157=2757 by decide +kernel] at lower
  rw [show firstHeadScore 1158=2758 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2757≤k := lower.trans starts
  have beforeEnd : k<2766 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1156 1158
    Rebate800OrdinaryScanReads1154To1156.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1156To1158

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1126To1158

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1126 1158 Rebate800OrdinaryBoundary1126.packed Rebate800OrdinaryBoundary1158.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1126To1128.block).append Rebate800OrdinaryScanReads1128To1130.block).append Rebate800OrdinaryScanReads1130To1132.block).append Rebate800OrdinaryScanReads1132To1134.block).append Rebate800OrdinaryScanReads1134To1136.block).append Rebate800OrdinaryScanReads1136To1138.block).append Rebate800OrdinaryScanReads1138To1140.block).append Rebate800OrdinaryScanReads1140To1142.block).append Rebate800OrdinaryScanReads1142To1144.block).append Rebate800OrdinaryScanReads1144To1146.block).append Rebate800OrdinaryScanReads1146To1148.block).append Rebate800OrdinaryScanReads1148To1150.block).append Rebate800OrdinaryScanReads1150To1152.block).append Rebate800OrdinaryScanReads1152To1154.block).append Rebate800OrdinaryScanReads1154To1156.block).append Rebate800OrdinaryScanReads1156To1158.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1126To1158
