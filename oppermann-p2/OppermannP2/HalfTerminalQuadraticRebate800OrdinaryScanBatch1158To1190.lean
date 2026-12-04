import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1158
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1190

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1158To1160

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1159

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21281,.truncation 4⟩, ⟨26881,.truncation 2⟩, ⟨31179,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24122,.truncation 3⟩, ⟨29220,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21264,.truncation 4⟩, ⟨26073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31979,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23921,.truncation 3⟩, ⟨24122,.neighbor⟩, ⟨28831,.truncation 1⟩, ⟨29220,.neighbor⟩, ⟨29640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21248,.truncation 4⟩, ⟨26073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32779,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23918,.truncation 3⟩, ⟨23920,.neighbor⟩, ⟨23921,.truncation 3⟩, ⟨24122,.neighbor⟩, ⟨28831,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21232,.truncation 4⟩, ⟨26073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33579,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23858,.truncation 3⟩, ⟨24122,.neighbor⟩, ⟨28831,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1159

namespace Stage1160

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21278,.truncation 4⟩, ⟨26879,.truncation 2⟩, ⟨31178,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24119,.truncation 3⟩, ⟨29218,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21261,.truncation 4⟩, ⟨26070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31978,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23915,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23918,.truncation 3⟩, ⟨23920,.neighbor⟩, ⟨23921,.truncation 3⟩, ⟨24119,.neighbor⟩, ⟨28829,.truncation 1⟩, ⟨29218,.neighbor⟩, ⟨29638,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21245,.truncation 4⟩, ⟨26070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23917,.truncation 3⟩, ⟨24119,.neighbor⟩, ⟨28829,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21229,.truncation 4⟩, ⟨26070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33578,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23858,.truncation 3⟩, ⟨24119,.neighbor⟩, ⟨28829,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1160

private def plans : List Plan := [⟨Stage1159.overrides,Stage1159.pieces⟩, ⟨Stage1160.overrides,Stage1160.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1160 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2759 (ordinaryHeadBands% 2759,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1158 Rebate800OrdinaryBoundary1158.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1158<headSlot k) (high : headSlot k≤1160) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1159 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1160 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1159=2759 by decide +kernel] at lower
  rw [show firstHeadScore 1160=2760 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2759≤k := lower.trans starts
  have beforeEnd : k<2768 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1158 1160
    Rebate800OrdinaryBoundary1158.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1158To1160

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1160To1162

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1161

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21265,.truncation 4⟩, ⟨26877,.truncation 2⟩, ⟨31177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24116,.truncation 3⟩, ⟨29216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21247,.truncation 4⟩, ⟨26067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23917,.truncation 3⟩, ⟨23920,.neighbor⟩, ⟨23921,.truncation 3⟩, ⟨24116,.neighbor⟩, ⟨28827,.truncation 1⟩, ⟨29216,.neighbor⟩, ⟨29637,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21229,.truncation 4⟩, ⟨26067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23909,.truncation 3⟩, ⟨23912,.neighbor⟩, ⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23917,.truncation 3⟩, ⟨24116,.neighbor⟩, ⟨28827,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21211,.truncation 4⟩, ⟨26067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23856,.truncation 3⟩, ⟨23857,.neighbor⟩, ⟨23858,.truncation 3⟩, ⟨24116,.neighbor⟩, ⟨28827,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1161

namespace Stage1162

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21266,.truncation 4⟩, ⟨26874,.truncation 2⟩, ⟨31176,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24112,.truncation 3⟩, ⟨29214,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21250,.truncation 4⟩, ⟨26064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31976,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23910,.truncation 3⟩, ⟨23911,.neighbor⟩, ⟨23913,.truncation 3⟩, ⟨23916,.neighbor⟩, ⟨23917,.truncation 3⟩, ⟨24112,.neighbor⟩, ⟨28825,.truncation 1⟩, ⟨29214,.neighbor⟩, ⟨29636,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21233,.truncation 4⟩, ⟨26064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32776,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23908,.truncation 3⟩, ⟨24112,.neighbor⟩, ⟨28825,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21217,.truncation 4⟩, ⟨26064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33576,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23850,.truncation 3⟩, ⟨23852,.neighbor⟩, ⟨23854,.truncation 3⟩, ⟨24112,.neighbor⟩, ⟨28825,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1162

private def plans : List Plan := [⟨Stage1161.overrides,Stage1161.pieces⟩, ⟨Stage1162.overrides,Stage1162.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1162 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2761 (ordinaryHeadBands% 2761,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1160 Rebate800OrdinaryScanReads1158To1160.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1160<headSlot k) (high : headSlot k≤1162) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1161 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1162 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1161=2761 by decide +kernel] at lower
  rw [show firstHeadScore 1162=2762 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2761≤k := lower.trans starts
  have beforeEnd : k<2770 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1160 1162
    Rebate800OrdinaryScanReads1158To1160.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1160To1162

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1162To1164

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1163

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21254,.truncation 4⟩, ⟨26872,.truncation 2⟩, ⟨31175,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24109,.truncation 3⟩, ⟨29212,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21236,.truncation 4⟩, ⟨26061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31975,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23909,.truncation 3⟩, ⟨24109,.neighbor⟩, ⟨28823,.truncation 1⟩, ⟨29212,.neighbor⟩, ⟨29634,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21218,.truncation 4⟩, ⟨26061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32775,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23902,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23908,.truncation 3⟩, ⟨24109,.neighbor⟩, ⟨28823,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21201,.truncation 4⟩, ⟨26061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33575,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23845,.truncation 3⟩, ⟨23846,.neighbor⟩, ⟨23848,.truncation 3⟩, ⟨23849,.neighbor⟩, ⟨23850,.truncation 3⟩, ⟨24109,.neighbor⟩, ⟨28823,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1163

namespace Stage1164

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21257,.truncation 4⟩, ⟨26870,.truncation 2⟩, ⟨31174,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24106,.truncation 3⟩, ⟨29210,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21240,.truncation 4⟩, ⟨26058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31974,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23902,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23908,.truncation 3⟩, ⟨24106,.neighbor⟩, ⟨28821,.truncation 1⟩, ⟨29210,.neighbor⟩, ⟨29633,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21223,.truncation 4⟩, ⟨26058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23901,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23905,.truncation 3⟩, ⟨24106,.neighbor⟩, ⟨28821,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21206,.truncation 4⟩, ⟨26058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33574,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23843,.truncation 3⟩, ⟨23844,.neighbor⟩, ⟨23845,.truncation 3⟩, ⟨23846,.neighbor⟩, ⟨23847,.truncation 3⟩, ⟨24106,.neighbor⟩, ⟨28821,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1164

private def plans : List Plan := [⟨Stage1163.overrides,Stage1163.pieces⟩, ⟨Stage1164.overrides,Stage1164.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1164 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2763 (ordinaryHeadBands% 2763,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1162 Rebate800OrdinaryScanReads1160To1162.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1162<headSlot k) (high : headSlot k≤1164) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1163 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1164 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1163=2763 by decide +kernel] at lower
  rw [show firstHeadScore 1164=2764 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2763≤k := lower.trans starts
  have beforeEnd : k<2772 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1162 1164
    Rebate800OrdinaryScanReads1160To1162.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1162To1164

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1164To1166

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1165

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21251,.truncation 4⟩, ⟨26867,.truncation 2⟩, ⟨31173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24102,.truncation 3⟩, ⟨29208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21234,.truncation 4⟩, ⟨26055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23902,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23906,.truncation 3⟩, ⟨24102,.neighbor⟩, ⟨28819,.truncation 1⟩, ⟨29208,.neighbor⟩, ⟨29632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21217,.truncation 4⟩, ⟨26055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨23904,.neighbor⟩, ⟨23905,.truncation 3⟩, ⟨24102,.neighbor⟩, ⟨28819,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21200,.truncation 4⟩, ⟨26055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23842,.truncation 3⟩, ⟨24102,.neighbor⟩, ⟨28819,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1165

namespace Stage1166

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21253,.truncation 4⟩, ⟨26865,.truncation 2⟩, ⟨31172,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24099,.truncation 3⟩, ⟨29206,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21236,.truncation 4⟩, ⟨26052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31972,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨23903,.neighbor⟩, ⟨23905,.truncation 3⟩, ⟨24099,.neighbor⟩, ⟨28817,.truncation 1⟩, ⟨29206,.neighbor⟩, ⟨29630,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21220,.truncation 4⟩, ⟨26052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32772,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23896,.truncation 3⟩, ⟨23897,.neighbor⟩, ⟨23899,.truncation 3⟩, ⟨23900,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨24099,.neighbor⟩, ⟨28817,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21205,.truncation 4⟩, ⟨26052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33572,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23837,.truncation 3⟩, ⟨23838,.neighbor⟩, ⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23842,.truncation 3⟩, ⟨24099,.neighbor⟩, ⟨28817,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1166

private def plans : List Plan := [⟨Stage1165.overrides,Stage1165.pieces⟩, ⟨Stage1166.overrides,Stage1166.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1166 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2765 (ordinaryHeadBands% 2765,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1164 Rebate800OrdinaryScanReads1162To1164.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1164<headSlot k) (high : headSlot k≤1166) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1165 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1166 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1165=2765 by decide +kernel] at lower
  rw [show firstHeadScore 1166=2766 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2765≤k := lower.trans starts
  have beforeEnd : k<2774 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1164 1166
    Rebate800OrdinaryScanReads1162To1164.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1164To1166

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1166To1168

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1167

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21248,.truncation 4⟩, ⟨26863,.truncation 2⟩, ⟨31171,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24096,.truncation 3⟩, ⟨29204,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21232,.truncation 4⟩, ⟨26049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31971,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23896,.truncation 3⟩, ⟨23897,.neighbor⟩, ⟨23899,.truncation 3⟩, ⟨23900,.neighbor⟩, ⟨23901,.truncation 3⟩, ⟨23904,.neighbor⟩, ⟨23905,.truncation 3⟩, ⟨24096,.neighbor⟩, ⟨28815,.truncation 1⟩, ⟨29204,.neighbor⟩, ⟨29629,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21216,.truncation 4⟩, ⟨26049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32771,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23896,.truncation 3⟩, ⟨23897,.neighbor⟩, ⟨23898,.truncation 3⟩, ⟨24096,.neighbor⟩, ⟨28815,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21200,.truncation 4⟩, ⟨26049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33571,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23832,.truncation 3⟩, ⟨23833,.neighbor⟩, ⟨23834,.truncation 3⟩, ⟨23835,.neighbor⟩, ⟨23837,.truncation 3⟩, ⟨24096,.neighbor⟩, ⟨28815,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1167

namespace Stage1168

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21238,.truncation 4⟩, ⟨26860,.truncation 2⟩, ⟨31170,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24092,.truncation 3⟩, ⟨29202,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21221,.truncation 4⟩, ⟨26046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31970,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23894,.truncation 3⟩, ⟨23895,.neighbor⟩, ⟨23896,.truncation 3⟩, ⟨23897,.neighbor⟩, ⟨23899,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨28813,.truncation 1⟩, ⟨29202,.neighbor⟩, ⟨29628,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21204,.truncation 4⟩, ⟨26046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23891,.truncation 3⟩, ⟨23892,.neighbor⟩, ⟨23894,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨28813,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21187,.truncation 4⟩, ⟨26046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33570,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23830,.truncation 3⟩, ⟨23833,.neighbor⟩, ⟨23834,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨28813,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1168

private def plans : List Plan := [⟨Stage1167.overrides,Stage1167.pieces⟩, ⟨Stage1168.overrides,Stage1168.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1168 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2767 (ordinaryHeadBands% 2767,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1166 Rebate800OrdinaryScanReads1164To1166.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1166<headSlot k) (high : headSlot k≤1168) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1167 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1168 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1167=2767 by decide +kernel] at lower
  rw [show firstHeadScore 1168=2768 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2767≤k := lower.trans starts
  have beforeEnd : k<2776 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1166 1168
    Rebate800OrdinaryScanReads1164To1166.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1166To1168

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1168To1170

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1169

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21234,.truncation 4⟩, ⟨26858,.truncation 2⟩, ⟨31169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24089,.truncation 3⟩, ⟨29200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21217,.truncation 4⟩, ⟨26043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23891,.truncation 3⟩, ⟨23892,.neighbor⟩, ⟨23894,.truncation 3⟩, ⟨24089,.neighbor⟩, ⟨28811,.truncation 1⟩, ⟨29200,.neighbor⟩, ⟨29626,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21199,.truncation 4⟩, ⟨26043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23891,.truncation 3⟩, ⟨24089,.neighbor⟩, ⟨28811,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21183,.truncation 4⟩, ⟨26043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23829,.truncation 3⟩, ⟨24089,.neighbor⟩, ⟨28811,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1169

namespace Stage1170

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21229,.truncation 4⟩, ⟨26856,.truncation 2⟩, ⟨31168,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24086,.truncation 3⟩, ⟨29198,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21212,.truncation 4⟩, ⟨26040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31968,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23891,.truncation 3⟩, ⟨24086,.neighbor⟩, ⟨28809,.truncation 1⟩, ⟨29198,.neighbor⟩, ⟨29625,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21195,.truncation 4⟩, ⟨26040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32768,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23884,.truncation 3⟩, ⟨23885,.neighbor⟩, ⟨23886,.truncation 3⟩, ⟨23888,.neighbor⟩, ⟨23889,.truncation 3⟩, ⟨23890,.neighbor⟩, ⟨23891,.truncation 3⟩, ⟨24086,.neighbor⟩, ⟨28809,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21178,.truncation 4⟩, ⟨26040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33568,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23820,.truncation 3⟩, ⟨23821,.neighbor⟩, ⟨23824,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨23827,.neighbor⟩, ⟨23828,.truncation 3⟩, ⟨24086,.neighbor⟩, ⟨28809,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1170

private def plans : List Plan := [⟨Stage1169.overrides,Stage1169.pieces⟩, ⟨Stage1170.overrides,Stage1170.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1170 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2769 (ordinaryHeadBands% 2769,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1168 Rebate800OrdinaryScanReads1166To1168.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1168<headSlot k) (high : headSlot k≤1170) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1169 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1170 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1169=2769 by decide +kernel] at lower
  rw [show firstHeadScore 1170=2770 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2769≤k := lower.trans starts
  have beforeEnd : k<2778 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1168 1170
    Rebate800OrdinaryScanReads1166To1168.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1168To1170

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1170To1172

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1171

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21224,.truncation 4⟩, ⟨26854,.truncation 2⟩, ⟨31167,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24083,.truncation 3⟩, ⟨29196,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21206,.truncation 4⟩, ⟨26037,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31967,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23886,.truncation 3⟩, ⟨23888,.neighbor⟩, ⟨23891,.truncation 3⟩, ⟨24083,.neighbor⟩, ⟨28807,.truncation 1⟩, ⟨29196,.neighbor⟩, ⟨29624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21189,.truncation 4⟩, ⟨26037,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32767,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23884,.truncation 3⟩, ⟨24083,.neighbor⟩, ⟨28807,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21172,.truncation 4⟩, ⟨26037,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33567,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23820,.truncation 3⟩, ⟨23822,.neighbor⟩, ⟨23823,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨24083,.neighbor⟩, ⟨28807,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1171

namespace Stage1172

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21215,.truncation 4⟩, ⟨26851,.truncation 2⟩, ⟨31166,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24079,.truncation 3⟩, ⟨29194,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21197,.truncation 4⟩, ⟨26034,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31966,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23884,.truncation 3⟩, ⟨23885,.neighbor⟩, ⟨23886,.truncation 3⟩, ⟨24079,.neighbor⟩, ⟨28805,.truncation 1⟩, ⟨29194,.neighbor⟩, ⟨29623,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21179,.truncation 4⟩, ⟨26034,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23880,.truncation 3⟩, ⟨23881,.neighbor⟩, ⟨23882,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨23884,.truncation 3⟩, ⟨24079,.neighbor⟩, ⟨28805,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21161,.truncation 4⟩, ⟨26034,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33566,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23819,.truncation 3⟩, ⟨23825,.neighbor⟩, ⟨23826,.truncation 3⟩, ⟨24079,.neighbor⟩, ⟨28805,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1172

private def plans : List Plan := [⟨Stage1171.overrides,Stage1171.pieces⟩, ⟨Stage1172.overrides,Stage1172.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1172 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2771 (ordinaryHeadBands% 2771,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1170 Rebate800OrdinaryScanReads1168To1170.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1170<headSlot k) (high : headSlot k≤1172) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1171 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1172 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1171=2771 by decide +kernel] at lower
  rw [show firstHeadScore 1172=2772 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2771≤k := lower.trans starts
  have beforeEnd : k<2780 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1170 1172
    Rebate800OrdinaryScanReads1168To1170.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1170To1172

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1172To1174

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1173

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21218,.truncation 4⟩, ⟨26849,.truncation 2⟩, ⟨31165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24076,.truncation 3⟩, ⟨29192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21201,.truncation 4⟩, ⟨26031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23884,.truncation 3⟩, ⟨24076,.neighbor⟩, ⟨28803,.truncation 1⟩, ⟨29192,.neighbor⟩, ⟨29621,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21183,.truncation 4⟩, ⟨26031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23880,.truncation 3⟩, ⟨23881,.neighbor⟩, ⟨23882,.truncation 3⟩, ⟨24076,.neighbor⟩, ⟨28803,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21167,.truncation 4⟩, ⟨26031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23808,.truncation 3⟩, ⟨23809,.neighbor⟩, ⟨23811,.truncation 3⟩, ⟨23812,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨23816,.neighbor⟩, ⟨23818,.truncation 3⟩, ⟨24076,.neighbor⟩, ⟨28803,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1173

namespace Stage1174

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21209,.truncation 4⟩, ⟨26847,.truncation 2⟩, ⟨31164,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24073,.truncation 3⟩, ⟨29190,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21192,.truncation 4⟩, ⟨26028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31964,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23880,.truncation 3⟩, ⟨23881,.neighbor⟩, ⟨23882,.truncation 3⟩, ⟨23883,.neighbor⟩, ⟨23884,.truncation 3⟩, ⟨24073,.neighbor⟩, ⟨28801,.truncation 1⟩, ⟨29190,.neighbor⟩, ⟨29620,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21174,.truncation 4⟩, ⟨26028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32764,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23876,.truncation 3⟩, ⟨23878,.neighbor⟩, ⟨23879,.truncation 3⟩, ⟨24073,.neighbor⟩, ⟨28801,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21157,.truncation 4⟩, ⟨26028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33564,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23808,.truncation 3⟩, ⟨23810,.neighbor⟩, ⟨23811,.truncation 3⟩, ⟨23813,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨24073,.neighbor⟩, ⟨28801,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1174

private def plans : List Plan := [⟨Stage1173.overrides,Stage1173.pieces⟩, ⟨Stage1174.overrides,Stage1174.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1174 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2773 (ordinaryHeadBands% 2773,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1172 Rebate800OrdinaryScanReads1170To1172.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1172<headSlot k) (high : headSlot k≤1174) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1173 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1174 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1173=2773 by decide +kernel] at lower
  rw [show firstHeadScore 1174=2774 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2773≤k := lower.trans starts
  have beforeEnd : k<2782 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1172 1174
    Rebate800OrdinaryScanReads1170To1172.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1172To1174

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1174To1176

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1175

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21196,.truncation 4⟩, ⟨26845,.truncation 2⟩, ⟨31163,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24070,.truncation 3⟩, ⟨29188,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21177,.truncation 4⟩, ⟨26025,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31963,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23880,.truncation 3⟩, ⟨23881,.neighbor⟩, ⟨23882,.truncation 3⟩, ⟨24070,.neighbor⟩, ⟨28799,.truncation 1⟩, ⟨29188,.neighbor⟩, ⟨29619,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21157,.truncation 4⟩, ⟨26025,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32763,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23876,.truncation 3⟩, ⟨23878,.neighbor⟩, ⟨23879,.truncation 3⟩, ⟨24070,.neighbor⟩, ⟨28799,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21139,.truncation 4⟩, ⟨26025,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33563,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23806,.truncation 3⟩, ⟨23807,.neighbor⟩, ⟨23808,.truncation 3⟩, ⟨23813,.neighbor⟩, ⟨23814,.truncation 3⟩, ⟨24070,.neighbor⟩, ⟨28799,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1175

namespace Stage1176

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21206,.truncation 4⟩, ⟨26842,.truncation 2⟩, ⟨31162,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24066,.truncation 3⟩, ⟨29186,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21189,.truncation 4⟩, ⟨26022,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31962,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23876,.truncation 3⟩, ⟨23878,.neighbor⟩, ⟨23879,.truncation 3⟩, ⟨24066,.neighbor⟩, ⟨28797,.truncation 1⟩, ⟨29186,.neighbor⟩, ⟨29618,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21172,.truncation 4⟩, ⟨26022,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23870,.truncation 3⟩, ⟨23871,.neighbor⟩, ⟨23872,.truncation 3⟩, ⟨24066,.neighbor⟩, ⟨28797,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21156,.truncation 4⟩, ⟨26022,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33562,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23800,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23803,.truncation 3⟩, ⟨23804,.neighbor⟩, ⟨23805,.truncation 3⟩, ⟨24066,.neighbor⟩, ⟨28797,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1176

private def plans : List Plan := [⟨Stage1175.overrides,Stage1175.pieces⟩, ⟨Stage1176.overrides,Stage1176.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1176 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2775 (ordinaryHeadBands% 2775,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1174 Rebate800OrdinaryScanReads1172To1174.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1174<headSlot k) (high : headSlot k≤1176) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1175 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1176 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1175=2775 by decide +kernel] at lower
  rw [show firstHeadScore 1176=2776 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2775≤k := lower.trans starts
  have beforeEnd : k<2784 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1174 1176
    Rebate800OrdinaryScanReads1172To1174.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1174To1176

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1176To1178

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1177

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21199,.truncation 4⟩, ⟨26840,.truncation 2⟩, ⟨31161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24063,.truncation 3⟩, ⟨29184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21182,.truncation 4⟩, ⟨26019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23873,.truncation 3⟩, ⟨23874,.neighbor⟩, ⟨23875,.truncation 3⟩, ⟨24063,.neighbor⟩, ⟨28795,.truncation 1⟩, ⟨29184,.neighbor⟩, ⟨29616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21165,.truncation 4⟩, ⟨26019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23870,.truncation 3⟩, ⟨24063,.neighbor⟩, ⟨28795,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21148,.truncation 4⟩, ⟨26019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23800,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23802,.truncation 3⟩, ⟨24063,.neighbor⟩, ⟨28795,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1177

namespace Stage1178

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21198,.truncation 4⟩, ⟨26838,.truncation 2⟩, ⟨31160,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24060,.truncation 3⟩, ⟨29182,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21182,.truncation 4⟩, ⟨26016,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31960,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23870,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨28793,.truncation 1⟩, ⟨29182,.neighbor⟩, ⟨29615,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21165,.truncation 4⟩, ⟨26016,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32760,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23861,.truncation 3⟩, ⟨23862,.neighbor⟩, ⟨23865,.truncation 3⟩, ⟨23867,.neighbor⟩, ⟨23870,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨28793,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21149,.truncation 4⟩, ⟨26016,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33560,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23797,.truncation 3⟩, ⟨23798,.neighbor⟩, ⟨23799,.truncation 3⟩, ⟨23801,.neighbor⟩, ⟨23802,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨28793,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1178

private def plans : List Plan := [⟨Stage1177.overrides,Stage1177.pieces⟩, ⟨Stage1178.overrides,Stage1178.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1178 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2777 (ordinaryHeadBands% 2777,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1176 Rebate800OrdinaryScanReads1174To1176.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1176<headSlot k) (high : headSlot k≤1178) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1177 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1178 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1177=2777 by decide +kernel] at lower
  rw [show firstHeadScore 1178=2778 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2777≤k := lower.trans starts
  have beforeEnd : k<2786 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1176 1178
    Rebate800OrdinaryScanReads1174To1176.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1176To1178

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1178To1180

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1179

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21186,.truncation 4⟩, ⟨26835,.truncation 2⟩, ⟨31159,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24056,.truncation 3⟩, ⟨29180,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21168,.truncation 4⟩, ⟨26013,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31959,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23870,.truncation 3⟩, ⟨24056,.neighbor⟩, ⟨28791,.truncation 1⟩, ⟨29180,.neighbor⟩, ⟨29614,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21151,.truncation 4⟩, ⟨26013,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32759,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23861,.truncation 3⟩, ⟨23867,.neighbor⟩, ⟨23870,.truncation 3⟩, ⟨24056,.neighbor⟩, ⟨28791,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21133,.truncation 4⟩, ⟨26013,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33559,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23793,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨24056,.neighbor⟩, ⟨28791,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1179

namespace Stage1180

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21191,.truncation 4⟩, ⟨26833,.truncation 2⟩, ⟨31158,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24053,.truncation 3⟩, ⟨29178,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21174,.truncation 4⟩, ⟨26010,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31958,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23861,.truncation 3⟩, ⟨23862,.neighbor⟩, ⟨23865,.truncation 3⟩, ⟨23867,.neighbor⟩, ⟨23870,.truncation 3⟩, ⟨24053,.neighbor⟩, ⟨28789,.truncation 1⟩, ⟨29178,.neighbor⟩, ⟨29612,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21158,.truncation 4⟩, ⟨26010,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23859,.truncation 3⟩, ⟨23860,.neighbor⟩, ⟨23861,.truncation 3⟩, ⟨24053,.neighbor⟩, ⟨28789,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21142,.truncation 4⟩, ⟨26010,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33558,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23790,.truncation 3⟩, ⟨23791,.neighbor⟩, ⟨23792,.truncation 3⟩, ⟨23795,.neighbor⟩, ⟨23796,.truncation 3⟩, ⟨24053,.neighbor⟩, ⟨28789,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1180

private def plans : List Plan := [⟨Stage1179.overrides,Stage1179.pieces⟩, ⟨Stage1180.overrides,Stage1180.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1180 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2779 (ordinaryHeadBands% 2779,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1178 Rebate800OrdinaryScanReads1176To1178.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1178<headSlot k) (high : headSlot k≤1180) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1179 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1180 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1179=2779 by decide +kernel] at lower
  rw [show firstHeadScore 1180=2780 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2779≤k := lower.trans starts
  have beforeEnd : k<2788 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1178 1180
    Rebate800OrdinaryScanReads1176To1178.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1178To1180

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1180To1182

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1181

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21173,.truncation 4⟩, ⟨26831,.truncation 2⟩, ⟨31157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24050,.truncation 3⟩, ⟨29176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21154,.truncation 4⟩, ⟨26007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23861,.truncation 3⟩, ⟨24050,.neighbor⟩, ⟨28787,.truncation 1⟩, ⟨29176,.neighbor⟩, ⟨29611,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21136,.truncation 4⟩, ⟨26007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23859,.truncation 3⟩, ⟨24050,.neighbor⟩, ⟨28787,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21117,.truncation 4⟩, ⟨26007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23788,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨24050,.neighbor⟩, ⟨28787,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1181

namespace Stage1182

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21161,.truncation 4⟩, ⟨26828,.truncation 2⟩, ⟨31156,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24046,.truncation 3⟩, ⟨29174,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21140,.truncation 4⟩, ⟨26004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31956,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23859,.truncation 3⟩, ⟨23860,.neighbor⟩, ⟨23861,.truncation 3⟩, ⟨24046,.neighbor⟩, ⟨28785,.truncation 1⟩, ⟨29174,.neighbor⟩, ⟨29610,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21120,.truncation 4⟩, ⟨26004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32756,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23858,.truncation 3⟩, ⟨24046,.neighbor⟩, ⟨28785,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21100,.truncation 4⟩, ⟨26004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33556,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23784,.truncation 3⟩, ⟨23785,.neighbor⟩, ⟨23788,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨24046,.neighbor⟩, ⟨28785,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1182

private def plans : List Plan := [⟨Stage1181.overrides,Stage1181.pieces⟩, ⟨Stage1182.overrides,Stage1182.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1182 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2781 (ordinaryHeadBands% 2781,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1180 Rebate800OrdinaryScanReads1178To1180.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1180<headSlot k) (high : headSlot k≤1182) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1181 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1182 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1181=2781 by decide +kernel] at lower
  rw [show firstHeadScore 1182=2782 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2781≤k := lower.trans starts
  have beforeEnd : k<2790 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1180 1182
    Rebate800OrdinaryScanReads1178To1180.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1180To1182

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1182To1184

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1183

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21169,.truncation 4⟩, ⟨26826,.truncation 2⟩, ⟨31155,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24043,.truncation 3⟩, ⟨29172,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21151,.truncation 4⟩, ⟨26001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31955,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23858,.truncation 3⟩, ⟨24043,.neighbor⟩, ⟨28783,.truncation 1⟩, ⟨29172,.neighbor⟩, ⟨29608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21133,.truncation 4⟩, ⟨26001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32755,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23858,.truncation 3⟩, ⟨24043,.neighbor⟩, ⟨28783,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21116,.truncation 4⟩, ⟨26001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33555,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23779,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23784,.truncation 3⟩, ⟨23785,.neighbor⟩, ⟨23787,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨24043,.neighbor⟩, ⟨28783,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1183

namespace Stage1184

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21159,.truncation 4⟩, ⟨26824,.truncation 2⟩, ⟨31154,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24040,.truncation 3⟩, ⟨29170,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21140,.truncation 4⟩, ⟨25999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31954,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23858,.truncation 3⟩, ⟨24040,.neighbor⟩, ⟨28782,.truncation 1⟩, ⟨29170,.neighbor⟩, ⟨29607,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21121,.truncation 4⟩, ⟨25999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23850,.truncation 3⟩, ⟨23852,.neighbor⟩, ⟨23854,.truncation 3⟩, ⟨24040,.neighbor⟩, ⟨28782,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21102,.truncation 4⟩, ⟨25999,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33554,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23779,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23783,.truncation 3⟩, ⟨23789,.neighbor⟩, ⟨23790,.truncation 3⟩, ⟨24040,.neighbor⟩, ⟨28782,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1184

private def plans : List Plan := [⟨Stage1183.overrides,Stage1183.pieces⟩, ⟨Stage1184.overrides,Stage1184.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1184 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2783 (ordinaryHeadBands% 2783,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1182 Rebate800OrdinaryScanReads1180To1182.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1182<headSlot k) (high : headSlot k≤1184) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1183 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1184 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1183=2783 by decide +kernel] at lower
  rw [show firstHeadScore 1184=2784 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2783≤k := lower.trans starts
  have beforeEnd : k<2792 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1182 1184
    Rebate800OrdinaryScanReads1180To1182.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1182To1184

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1184To1186

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1185

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21159,.truncation 4⟩, ⟨26821,.truncation 2⟩, ⟨31153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24036,.truncation 3⟩, ⟨29168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21141,.truncation 4⟩, ⟨25996,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23856,.truncation 3⟩, ⟨23857,.neighbor⟩, ⟨23858,.truncation 3⟩, ⟨24036,.neighbor⟩, ⟨28780,.truncation 1⟩, ⟨29168,.neighbor⟩, ⟨29606,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21123,.truncation 4⟩, ⟨25996,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23848,.truncation 3⟩, ⟨23849,.neighbor⟩, ⟨23850,.truncation 3⟩, ⟨24036,.neighbor⟩, ⟨28780,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21105,.truncation 4⟩, ⟨25996,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23776,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨23778,.truncation 3⟩, ⟨23781,.neighbor⟩, ⟨23782,.truncation 3⟩, ⟨24036,.neighbor⟩, ⟨28780,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1185

namespace Stage1186

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21159,.truncation 4⟩, ⟨26819,.truncation 2⟩, ⟨31152,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24033,.truncation 3⟩, ⟨29166,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21141,.truncation 4⟩, ⟨25993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31952,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23850,.truncation 3⟩, ⟨23852,.neighbor⟩, ⟨23854,.truncation 3⟩, ⟨24033,.neighbor⟩, ⟨28778,.truncation 1⟩, ⟨29166,.neighbor⟩, ⟨29604,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21124,.truncation 4⟩, ⟨25993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32752,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23845,.truncation 3⟩, ⟨23846,.neighbor⟩, ⟨23847,.truncation 3⟩, ⟨23849,.neighbor⟩, ⟨23850,.truncation 3⟩, ⟨24033,.neighbor⟩, ⟨28778,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21107,.truncation 4⟩, ⟨25993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33552,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23776,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨23778,.truncation 3⟩, ⟨24033,.neighbor⟩, ⟨28778,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1186

private def plans : List Plan := [⟨Stage1185.overrides,Stage1185.pieces⟩, ⟨Stage1186.overrides,Stage1186.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1186 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2785 (ordinaryHeadBands% 2785,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1184 Rebate800OrdinaryScanReads1182To1184.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1184<headSlot k) (high : headSlot k≤1186) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1185 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1186 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1185=2785 by decide +kernel] at lower
  rw [show firstHeadScore 1186=2786 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2785≤k := lower.trans starts
  have beforeEnd : k<2794 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1184 1186
    Rebate800OrdinaryScanReads1182To1184.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1184To1186

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1186To1188

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1187

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21152,.truncation 4⟩, ⟨26817,.truncation 2⟩, ⟨31151,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24030,.truncation 3⟩, ⟨29164,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21133,.truncation 4⟩, ⟨25990,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31951,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23845,.truncation 3⟩, ⟨23846,.neighbor⟩, ⟨23848,.truncation 3⟩, ⟨23849,.neighbor⟩, ⟨23850,.truncation 3⟩, ⟨24030,.neighbor⟩, ⟨28776,.truncation 1⟩, ⟨29164,.neighbor⟩, ⟨29603,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21116,.truncation 4⟩, ⟨25990,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32751,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23843,.truncation 3⟩, ⟨23844,.neighbor⟩, ⟨23845,.truncation 3⟩, ⟨23846,.neighbor⟩, ⟨23847,.truncation 3⟩, ⟨24030,.neighbor⟩, ⟨28776,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21098,.truncation 4⟩, ⟨25990,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33551,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23772,.truncation 3⟩, ⟨23773,.neighbor⟩, ⟨23775,.truncation 3⟩, ⟨24030,.neighbor⟩, ⟨28776,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1187

namespace Stage1188

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21152,.truncation 4⟩, ⟨26814,.truncation 2⟩, ⟨31150,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24026,.truncation 3⟩, ⟨29162,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21134,.truncation 4⟩, ⟨25987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31950,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23845,.truncation 3⟩, ⟨23846,.neighbor⟩, ⟨23847,.truncation 3⟩, ⟨23849,.neighbor⟩, ⟨23850,.truncation 3⟩, ⟨24026,.neighbor⟩, ⟨28774,.truncation 1⟩, ⟨29162,.neighbor⟩, ⟨29602,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21117,.truncation 4⟩, ⟨25987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23842,.truncation 3⟩, ⟨24026,.neighbor⟩, ⟨28774,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21100,.truncation 4⟩, ⟨25987,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33550,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23772,.truncation 3⟩, ⟨23773,.neighbor⟩, ⟨23775,.truncation 3⟩, ⟨24026,.neighbor⟩, ⟨28774,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1188

private def plans : List Plan := [⟨Stage1187.overrides,Stage1187.pieces⟩, ⟨Stage1188.overrides,Stage1188.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1188 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2787 (ordinaryHeadBands% 2787,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1186 Rebate800OrdinaryScanReads1184To1186.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1186<headSlot k) (high : headSlot k≤1188) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1187 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1188 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1187=2787 by decide +kernel] at lower
  rw [show firstHeadScore 1188=2788 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2787≤k := lower.trans starts
  have beforeEnd : k<2796 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1186 1188
    Rebate800OrdinaryScanReads1184To1186.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1186To1188

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1188To1190

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1189

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21154,.truncation 4⟩, ⟨26812,.truncation 2⟩, ⟨31149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24023,.truncation 3⟩, ⟨29160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21138,.truncation 4⟩, ⟨25984,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23843,.truncation 3⟩, ⟨24023,.neighbor⟩, ⟨28771,.truncation 1⟩, ⟨29160,.neighbor⟩, ⟨29600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21122,.truncation 4⟩, ⟨25984,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23837,.truncation 3⟩, ⟨23838,.neighbor⟩, ⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23842,.truncation 3⟩, ⟨24023,.neighbor⟩, ⟨28771,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21107,.truncation 4⟩, ⟨25984,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23771,.truncation 3⟩, ⟨24023,.neighbor⟩, ⟨28771,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1189

namespace Stage1190

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21139,.truncation 4⟩, ⟨26810,.truncation 2⟩, ⟨31148,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24020,.truncation 3⟩, ⟨29158,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21120,.truncation 4⟩, ⟨25980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31948,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨23837,.truncation 3⟩, ⟨23838,.neighbor⟩, ⟨23840,.truncation 3⟩, ⟨23841,.neighbor⟩, ⟨23842,.truncation 3⟩, ⟨24020,.neighbor⟩, ⟨28769,.truncation 1⟩, ⟨29158,.neighbor⟩, ⟨29599,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21103,.truncation 4⟩, ⟨25980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32748,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23832,.truncation 3⟩, ⟨23833,.neighbor⟩, ⟨23834,.truncation 3⟩, ⟨23835,.neighbor⟩, ⟨23837,.truncation 3⟩, ⟨24020,.neighbor⟩, ⟨28769,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21085,.truncation 4⟩, ⟨25980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33548,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23763,.truncation 3⟩, ⟨23764,.neighbor⟩, ⟨23767,.truncation 3⟩, ⟨24020,.neighbor⟩, ⟨28769,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1190

private def plans : List Plan := [⟨Stage1189.overrides,Stage1189.pieces⟩, ⟨Stage1190.overrides,Stage1190.pieces⟩]

def packed := Rebate800OrdinaryBoundary1190.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2789 (ordinaryHeadBands% 2789,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1188 Rebate800OrdinaryScanReads1186To1188.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1188<headSlot k) (high : headSlot k≤1190) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1189 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1190 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1189=2789 by decide +kernel] at lower
  rw [show firstHeadScore 1190=2790 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2789≤k := lower.trans starts
  have beforeEnd : k<2798 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1188 1190
    Rebate800OrdinaryScanReads1186To1188.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1188To1190

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1158To1190

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1158 1190 Rebate800OrdinaryBoundary1158.packed Rebate800OrdinaryBoundary1190.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1158To1160.block).append Rebate800OrdinaryScanReads1160To1162.block).append Rebate800OrdinaryScanReads1162To1164.block).append Rebate800OrdinaryScanReads1164To1166.block).append Rebate800OrdinaryScanReads1166To1168.block).append Rebate800OrdinaryScanReads1168To1170.block).append Rebate800OrdinaryScanReads1170To1172.block).append Rebate800OrdinaryScanReads1172To1174.block).append Rebate800OrdinaryScanReads1174To1176.block).append Rebate800OrdinaryScanReads1176To1178.block).append Rebate800OrdinaryScanReads1178To1180.block).append Rebate800OrdinaryScanReads1180To1182.block).append Rebate800OrdinaryScanReads1182To1184.block).append Rebate800OrdinaryScanReads1184To1186.block).append Rebate800OrdinaryScanReads1186To1188.block).append Rebate800OrdinaryScanReads1188To1190.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1158To1190
