import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1224
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1256

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1224To1226

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1225

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20964,.truncation 4⟩, ⟨26669,.truncation 2⟩, ⟨31086,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11781,.truncation 5⟩, ⟨23817,.truncation 3⟩, ⟨29034,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20964,.truncation 4⟩, ⟨25797,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11651,.truncation 5⟩, ⟨23011,.truncation 3⟩, ⟨23817,.neighbor⟩, ⟨28645,.truncation 1⟩, ⟨29034,.neighbor⟩, ⟨29518,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20963,.truncation 4⟩, ⟨25797,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32686,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11522,.truncation 5⟩, ⟨23011,.truncation 3⟩, ⟨23817,.neighbor⟩, ⟨28645,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20962,.truncation 4⟩, ⟨25797,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33486,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22996,.truncation 3⟩, ⟨23817,.neighbor⟩, ⟨28645,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1225

namespace Stage1226

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20947,.truncation 4⟩, ⟨26660,.truncation 2⟩, ⟨31082,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11749,.truncation 5⟩, ⟨23804,.truncation 3⟩, ⟨29026,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20946,.truncation 4⟩, ⟨25785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11617,.truncation 5⟩, ⟨22995,.truncation 3⟩, ⟨23804,.neighbor⟩, ⟨28637,.truncation 1⟩, ⟨29026,.neighbor⟩, ⟨29513,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20946,.truncation 4⟩, ⟨25785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32682,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11487,.truncation 5⟩, ⟨22995,.truncation 3⟩, ⟨23804,.neighbor⟩, ⟨28637,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20945,.truncation 4⟩, ⟨25785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33482,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22980,.truncation 3⟩, ⟨23804,.neighbor⟩, ⟨28637,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1226

private def plans : List Plan := [⟨Stage1225.overrides,Stage1225.pieces⟩, ⟨Stage1226.overrides,Stage1226.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1226 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2852 (ordinaryHeadBands% 2852,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1224 Rebate800OrdinaryBoundary1224.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1224<headSlot k) (high : headSlot k≤1226) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1225 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1226 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1225=2852 by decide +kernel] at lower
  rw [show firstHeadScore 1226=2856 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2852≤k := lower.trans starts
  have beforeEnd : k<2864 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1224 1226
    Rebate800OrdinaryBoundary1224.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1224To1226

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1226To1228

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1227

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20930,.truncation 4⟩, ⟨26650,.truncation 2⟩, ⟨31078,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11717,.truncation 5⟩, ⟨23790,.truncation 3⟩, ⟨29018,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20929,.truncation 4⟩, ⟨25773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11584,.truncation 5⟩, ⟨22980,.truncation 3⟩, ⟨23790,.neighbor⟩, ⟨28629,.truncation 1⟩, ⟨29018,.neighbor⟩, ⟨29508,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20928,.truncation 4⟩, ⟨25773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32678,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11453,.truncation 5⟩, ⟨22979,.truncation 3⟩, ⟨23790,.neighbor⟩, ⟨28629,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20928,.truncation 4⟩, ⟨25773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33478,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22964,.truncation 3⟩, ⟨23790,.neighbor⟩, ⟨28629,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1227

namespace Stage1228

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20912,.truncation 4⟩, ⟨26641,.truncation 2⟩, ⟨31074,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11695,.truncation 5⟩, ⟨23777,.truncation 3⟩, ⟨29010,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20912,.truncation 4⟩, ⟨25761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11550,.truncation 5⟩, ⟨22964,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨28621,.truncation 1⟩, ⟨29010,.neighbor⟩, ⟨29502,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20911,.truncation 4⟩, ⟨25761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32674,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11440,.truncation 5⟩, ⟨22964,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨28621,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20910,.truncation 4⟩, ⟨25761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33474,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22948,.truncation 3⟩, ⟨23777,.neighbor⟩, ⟨28621,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1228

private def plans : List Plan := [⟨Stage1227.overrides,Stage1227.pieces⟩, ⟨Stage1228.overrides,Stage1228.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1228 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2860 (ordinaryHeadBands% 2860,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1226 Rebate800OrdinaryScanReads1224To1226.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1226<headSlot k) (high : headSlot k≤1228) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1227 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1228 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1227=2860 by decide +kernel] at lower
  rw [show firstHeadScore 1228=2864 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2860≤k := lower.trans starts
  have beforeEnd : k<2872 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1226 1228
    Rebate800OrdinaryScanReads1224To1226.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1226To1228

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1228To1230

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1229

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20895,.truncation 4⟩, ⟨26632,.truncation 2⟩, ⟨31070,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11675,.truncation 5⟩, ⟨23764,.truncation 3⟩, ⟨29002,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20894,.truncation 4⟩, ⟨25749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11517,.truncation 5⟩, ⟨22948,.truncation 3⟩, ⟨23764,.neighbor⟩, ⟨28613,.truncation 1⟩, ⟨29002,.neighbor⟩, ⟨29497,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20894,.truncation 4⟩, ⟨25749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32670,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11407,.truncation 5⟩, ⟨22948,.truncation 3⟩, ⟨23764,.neighbor⟩, ⟨28613,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20893,.truncation 4⟩, ⟨25749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33470,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22932,.truncation 3⟩, ⟨23764,.neighbor⟩, ⟨28613,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1229

namespace Stage1230

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20878,.truncation 4⟩, ⟨26623,.truncation 2⟩, ⟨31066,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11643,.truncation 5⟩, ⟨23751,.truncation 3⟩, ⟨28994,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20877,.truncation 4⟩, ⟨25737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11499,.truncation 5⟩, ⟨22932,.truncation 3⟩, ⟨23751,.neighbor⟩, ⟨28605,.truncation 1⟩, ⟨28994,.neighbor⟩, ⟨29492,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20877,.truncation 4⟩, ⟨25737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32666,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11372,.truncation 5⟩, ⟨22932,.truncation 3⟩, ⟨23751,.neighbor⟩, ⟨28605,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20876,.truncation 4⟩, ⟨25737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33466,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22916,.truncation 3⟩, ⟨23751,.neighbor⟩, ⟨28605,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1230

private def plans : List Plan := [⟨Stage1229.overrides,Stage1229.pieces⟩, ⟨Stage1230.overrides,Stage1230.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1230 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2868 (ordinaryHeadBands% 2868,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1228 Rebate800OrdinaryScanReads1226To1228.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1228<headSlot k) (high : headSlot k≤1230) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1229 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1230 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1229=2868 by decide +kernel] at lower
  rw [show firstHeadScore 1230=2872 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2868≤k := lower.trans starts
  have beforeEnd : k<2880 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1228 1230
    Rebate800OrdinaryScanReads1226To1228.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1228To1230

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1230To1232

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1231

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20861,.truncation 4⟩, ⟨26614,.truncation 2⟩, ⟨31062,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11611,.truncation 5⟩, ⟨23738,.truncation 3⟩, ⟨28986,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20860,.truncation 4⟩, ⟨25725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11474,.truncation 5⟩, ⟨22916,.truncation 3⟩, ⟨23738,.neighbor⟩, ⟨28597,.truncation 1⟩, ⟨28986,.neighbor⟩, ⟨29487,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20860,.truncation 4⟩, ⟨25725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32662,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11338,.truncation 5⟩, ⟨22916,.truncation 3⟩, ⟨23738,.neighbor⟩, ⟨28597,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20859,.truncation 4⟩, ⟨25725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33462,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22900,.truncation 3⟩, ⟨23738,.neighbor⟩, ⟨28597,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1231

namespace Stage1232

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20844,.truncation 4⟩, ⟨26604,.truncation 2⟩, ⟨31058,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11579,.truncation 5⟩, ⟨23724,.truncation 3⟩, ⟨28978,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20843,.truncation 4⟩, ⟨25713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11440,.truncation 5⟩, ⟨22900,.truncation 3⟩, ⟨23724,.neighbor⟩, ⟨28589,.truncation 1⟩, ⟨28978,.neighbor⟩, ⟨29482,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20842,.truncation 4⟩, ⟨25713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32658,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11303,.truncation 5⟩, ⟨22900,.truncation 3⟩, ⟨23724,.neighbor⟩, ⟨28589,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20842,.truncation 4⟩, ⟨25713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33458,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22884,.truncation 3⟩, ⟨23724,.neighbor⟩, ⟨28589,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1232

private def plans : List Plan := [⟨Stage1231.overrides,Stage1231.pieces⟩, ⟨Stage1232.overrides,Stage1232.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1232 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2876 (ordinaryHeadBands% 2876,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1230 Rebate800OrdinaryScanReads1228To1230.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1230<headSlot k) (high : headSlot k≤1232) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1231 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1232 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1231=2876 by decide +kernel] at lower
  rw [show firstHeadScore 1232=2880 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2876≤k := lower.trans starts
  have beforeEnd : k<2888 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1230 1232
    Rebate800OrdinaryScanReads1228To1230.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1230To1232

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1232To1234

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1233

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20826,.truncation 4⟩, ⟨26595,.truncation 2⟩, ⟨31054,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11546,.truncation 5⟩, ⟨23711,.truncation 3⟩, ⟨28970,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20826,.truncation 4⟩, ⟨25701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11407,.truncation 5⟩, ⟨22884,.truncation 3⟩, ⟨23711,.neighbor⟩, ⟨28581,.truncation 1⟩, ⟨28970,.neighbor⟩, ⟨29476,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20825,.truncation 4⟩, ⟨25701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32654,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11292,.truncation 5⟩, ⟨22884,.truncation 3⟩, ⟨23711,.neighbor⟩, ⟨28581,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20824,.truncation 4⟩, ⟨25701,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33454,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22868,.truncation 3⟩, ⟨23711,.neighbor⟩, ⟨28581,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1233

namespace Stage1234

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20809,.truncation 4⟩, ⟨26586,.truncation 2⟩, ⟨31050,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11514,.truncation 5⟩, ⟨23698,.truncation 3⟩, ⟨28962,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20808,.truncation 4⟩, ⟨25689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11373,.truncation 5⟩, ⟨22868,.truncation 3⟩, ⟨23698,.neighbor⟩, ⟨28573,.truncation 1⟩, ⟨28962,.neighbor⟩, ⟨29471,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20808,.truncation 4⟩, ⟨25689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32650,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11258,.truncation 5⟩, ⟨22868,.truncation 3⟩, ⟨23698,.neighbor⟩, ⟨28573,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20807,.truncation 4⟩, ⟨25689,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33450,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22852,.truncation 3⟩, ⟨23698,.neighbor⟩, ⟨28573,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1234

private def plans : List Plan := [⟨Stage1233.overrides,Stage1233.pieces⟩, ⟨Stage1234.overrides,Stage1234.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1234 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2884 (ordinaryHeadBands% 2884,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1232 Rebate800OrdinaryScanReads1230To1232.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1232<headSlot k) (high : headSlot k≤1234) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1233 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1234 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1233=2884 by decide +kernel] at lower
  rw [show firstHeadScore 1234=2888 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2884≤k := lower.trans starts
  have beforeEnd : k<2896 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1232 1234
    Rebate800OrdinaryScanReads1230To1232.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1232To1234

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1234To1236

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1235

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20792,.truncation 4⟩, ⟨26576,.truncation 2⟩, ⟨31046,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11482,.truncation 5⟩, ⟨23685,.truncation 3⟩, ⟨28954,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20791,.truncation 4⟩, ⟨25677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11340,.truncation 5⟩, ⟨22852,.truncation 3⟩, ⟨23685,.neighbor⟩, ⟨28565,.truncation 1⟩, ⟨28954,.neighbor⟩, ⟨29466,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20791,.truncation 4⟩, ⟨25677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32646,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11223,.truncation 5⟩, ⟨22852,.truncation 3⟩, ⟨23685,.neighbor⟩, ⟨28565,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20790,.truncation 4⟩, ⟨25677,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33446,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22836,.truncation 3⟩, ⟨23685,.neighbor⟩, ⟨28565,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1235

namespace Stage1236

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20774,.truncation 4⟩, ⟨26567,.truncation 2⟩, ⟨31042,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11473,.truncation 5⟩, ⟨23672,.truncation 3⟩, ⟨28946,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20774,.truncation 4⟩, ⟨25665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11326,.truncation 5⟩, ⟨22837,.truncation 3⟩, ⟨23672,.neighbor⟩, ⟨28557,.truncation 1⟩, ⟨28946,.neighbor⟩, ⟨29461,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20773,.truncation 4⟩, ⟨25665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32642,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11189,.truncation 5⟩, ⟨22836,.truncation 3⟩, ⟨23672,.neighbor⟩, ⟨28557,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20772,.truncation 4⟩, ⟨25665,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33442,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22821,.truncation 3⟩, ⟨23672,.neighbor⟩, ⟨28557,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1236

private def plans : List Plan := [⟨Stage1235.overrides,Stage1235.pieces⟩, ⟨Stage1236.overrides,Stage1236.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1236 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2892 (ordinaryHeadBands% 2892,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1234 Rebate800OrdinaryScanReads1232To1234.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1234<headSlot k) (high : headSlot k≤1236) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1235 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1236 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1235=2892 by decide +kernel] at lower
  rw [show firstHeadScore 1236=2896 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2892≤k := lower.trans starts
  have beforeEnd : k<2904 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1234 1236
    Rebate800OrdinaryScanReads1232To1234.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1234To1236

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1236To1238

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1237

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20758,.truncation 4⟩, ⟨26558,.truncation 2⟩, ⟨31038,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11441,.truncation 5⟩, ⟨23658,.truncation 3⟩, ⟨28938,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20757,.truncation 4⟩, ⟨25653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11297,.truncation 5⟩, ⟨22821,.truncation 3⟩, ⟨23658,.neighbor⟩, ⟨28549,.truncation 1⟩, ⟨28938,.neighbor⟩, ⟨29456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20756,.truncation 4⟩, ⟨25653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32638,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11159,.truncation 5⟩, ⟨22820,.truncation 3⟩, ⟨23658,.neighbor⟩, ⟨28549,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20756,.truncation 4⟩, ⟨25653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33438,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22805,.truncation 3⟩, ⟨23658,.neighbor⟩, ⟨28549,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1237

namespace Stage1238

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20740,.truncation 4⟩, ⟨26549,.truncation 2⟩, ⟨31034,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11409,.truncation 5⟩, ⟨23645,.truncation 3⟩, ⟨28930,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20740,.truncation 4⟩, ⟨25641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11263,.truncation 5⟩, ⟨22805,.truncation 3⟩, ⟨23645,.neighbor⟩, ⟨28541,.truncation 1⟩, ⟨28930,.neighbor⟩, ⟨29450,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20739,.truncation 4⟩, ⟨25641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32634,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11144,.truncation 5⟩, ⟨22804,.truncation 3⟩, ⟨23645,.neighbor⟩, ⟨28541,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20738,.truncation 4⟩, ⟨25641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33434,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22789,.truncation 3⟩, ⟨23645,.neighbor⟩, ⟨28541,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1238

private def plans : List Plan := [⟨Stage1237.overrides,Stage1237.pieces⟩, ⟨Stage1238.overrides,Stage1238.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1238 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2900 (ordinaryHeadBands% 2900,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1236 Rebate800OrdinaryScanReads1234To1236.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1236<headSlot k) (high : headSlot k≤1238) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1237 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1238 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1237=2900 by decide +kernel] at lower
  rw [show firstHeadScore 1238=2904 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2900≤k := lower.trans starts
  have beforeEnd : k<2912 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1236 1238
    Rebate800OrdinaryScanReads1234To1236.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1236To1238

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1238To1240

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1239

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20723,.truncation 4⟩, ⟨26540,.truncation 2⟩, ⟨31030,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11376,.truncation 5⟩, ⟨23632,.truncation 3⟩, ⟨28922,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20722,.truncation 4⟩, ⟨25629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11230,.truncation 5⟩, ⟨22789,.truncation 3⟩, ⟨23632,.neighbor⟩, ⟨28533,.truncation 1⟩, ⟨28922,.neighbor⟩, ⟨29445,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20722,.truncation 4⟩, ⟨25629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32630,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11109,.truncation 5⟩, ⟨22788,.truncation 3⟩, ⟨23632,.neighbor⟩, ⟨28533,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20721,.truncation 4⟩, ⟨25629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33430,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22773,.truncation 3⟩, ⟨23632,.neighbor⟩, ⟨28533,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1239

namespace Stage1240

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20706,.truncation 4⟩, ⟨26530,.truncation 2⟩, ⟨31026,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11344,.truncation 5⟩, ⟨23619,.truncation 3⟩, ⟨28914,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20705,.truncation 4⟩, ⟨25617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11197,.truncation 5⟩, ⟨22773,.truncation 3⟩, ⟨23619,.neighbor⟩, ⟨28525,.truncation 1⟩, ⟨28914,.neighbor⟩, ⟨29440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20704,.truncation 4⟩, ⟨25617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32626,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11075,.truncation 5⟩, ⟨22773,.truncation 3⟩, ⟨23619,.neighbor⟩, ⟨28525,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20704,.truncation 4⟩, ⟨25617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33426,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22757,.truncation 3⟩, ⟨23619,.neighbor⟩, ⟨28525,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1240

private def plans : List Plan := [⟨Stage1239.overrides,Stage1239.pieces⟩, ⟨Stage1240.overrides,Stage1240.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1240 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2908 (ordinaryHeadBands% 2908,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1238 Rebate800OrdinaryScanReads1236To1238.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1238<headSlot k) (high : headSlot k≤1240) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1239 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1240 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1239=2908 by decide +kernel] at lower
  rw [show firstHeadScore 1240=2912 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2908≤k := lower.trans starts
  have beforeEnd : k<2920 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1238 1240
    Rebate800OrdinaryScanReads1236To1238.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1238To1240

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1240To1242

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1241

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20688,.truncation 4⟩, ⟨26521,.truncation 2⟩, ⟨31022,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11312,.truncation 5⟩, ⟨23606,.truncation 3⟩, ⟨28906,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20688,.truncation 4⟩, ⟨25605,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11163,.truncation 5⟩, ⟨22757,.truncation 3⟩, ⟨23606,.neighbor⟩, ⟨28517,.truncation 1⟩, ⟨28906,.neighbor⟩, ⟨29435,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20687,.truncation 4⟩, ⟨25605,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32622,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11040,.truncation 5⟩, ⟨22757,.truncation 3⟩, ⟨23606,.neighbor⟩, ⟨28517,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20686,.truncation 4⟩, ⟨25605,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33422,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22741,.truncation 3⟩, ⟨23606,.neighbor⟩, ⟨28517,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1241

namespace Stage1242

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20671,.truncation 4⟩, ⟨26512,.truncation 2⟩, ⟨31018,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11280,.truncation 5⟩, ⟨23592,.truncation 3⟩, ⟨28898,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20671,.truncation 4⟩, ⟨25593,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11152,.truncation 5⟩, ⟨22741,.truncation 3⟩, ⟨23592,.neighbor⟩, ⟨28509,.truncation 1⟩, ⟨28898,.neighbor⟩, ⟨29430,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20670,.truncation 4⟩, ⟨25593,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32618,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨11013,.truncation 5⟩, ⟨22741,.truncation 3⟩, ⟨23592,.neighbor⟩, ⟨28509,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20669,.truncation 4⟩, ⟨25593,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33418,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22725,.truncation 3⟩, ⟨23592,.neighbor⟩, ⟨28509,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1242

private def plans : List Plan := [⟨Stage1241.overrides,Stage1241.pieces⟩, ⟨Stage1242.overrides,Stage1242.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1242 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2916 (ordinaryHeadBands% 2916,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1240 Rebate800OrdinaryScanReads1238To1240.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1240<headSlot k) (high : headSlot k≤1242) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1241 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1242 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1241=2916 by decide +kernel] at lower
  rw [show firstHeadScore 1242=2920 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2916≤k := lower.trans starts
  have beforeEnd : k<2928 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1240 1242
    Rebate800OrdinaryScanReads1238To1240.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1240To1242

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1242To1244

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1243

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20654,.truncation 4⟩, ⟨26503,.truncation 2⟩, ⟨31014,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11257,.truncation 5⟩, ⟨23579,.truncation 3⟩, ⟨28890,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20653,.truncation 4⟩, ⟨25581,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11120,.truncation 5⟩, ⟨22725,.truncation 3⟩, ⟨23579,.neighbor⟩, ⟨28501,.truncation 1⟩, ⟨28890,.neighbor⟩, ⟨29424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20653,.truncation 4⟩, ⟨25581,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32614,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10995,.truncation 5⟩, ⟨22725,.truncation 3⟩, ⟨23579,.neighbor⟩, ⟨28501,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20652,.truncation 4⟩, ⟨25581,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33414,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22709,.truncation 3⟩, ⟨23579,.neighbor⟩, ⟨28501,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1243

namespace Stage1244

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20637,.truncation 4⟩, ⟨26494,.truncation 2⟩, ⟨31010,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11239,.truncation 5⟩, ⟨23566,.truncation 3⟩, ⟨28882,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20636,.truncation 4⟩, ⟨25569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11087,.truncation 5⟩, ⟨22709,.truncation 3⟩, ⟨23566,.neighbor⟩, ⟨28493,.truncation 1⟩, ⟨28882,.neighbor⟩, ⟨29419,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20636,.truncation 4⟩, ⟨25569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32610,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10961,.truncation 5⟩, ⟨22709,.truncation 3⟩, ⟨23566,.neighbor⟩, ⟨28493,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20635,.truncation 4⟩, ⟨25569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33410,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22693,.truncation 3⟩, ⟨23566,.neighbor⟩, ⟨28493,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1244

private def plans : List Plan := [⟨Stage1243.overrides,Stage1243.pieces⟩, ⟨Stage1244.overrides,Stage1244.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1244 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2924 (ordinaryHeadBands% 2924,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1242 Rebate800OrdinaryScanReads1240To1242.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1242<headSlot k) (high : headSlot k≤1244) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1243 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1244 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1243=2924 by decide +kernel] at lower
  rw [show firstHeadScore 1244=2928 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2924≤k := lower.trans starts
  have beforeEnd : k<2936 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1242 1244
    Rebate800OrdinaryScanReads1240To1242.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1242To1244

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1244To1246

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1245

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20620,.truncation 4⟩, ⟨26484,.truncation 2⟩, ⟨31006,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11207,.truncation 5⟩, ⟨23553,.truncation 3⟩, ⟨28874,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20619,.truncation 4⟩, ⟨25557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11054,.truncation 5⟩, ⟨22693,.truncation 3⟩, ⟨22694,.neighbor⟩, ⟨22695,.truncation 3⟩, ⟨22696,.neighbor⟩, ⟨22697,.truncation 3⟩, ⟨23553,.neighbor⟩, ⟨28485,.truncation 1⟩, ⟨28874,.neighbor⟩, ⟨29414,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20618,.truncation 4⟩, ⟨25557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32606,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10926,.truncation 5⟩, ⟨22693,.truncation 3⟩, ⟨23553,.neighbor⟩, ⟨28485,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20618,.truncation 4⟩, ⟨25557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33406,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22677,.truncation 3⟩, ⟨23553,.neighbor⟩, ⟨28485,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1245

namespace Stage1246

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20602,.truncation 4⟩, ⟨26475,.truncation 2⟩, ⟨31002,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11175,.truncation 5⟩, ⟨23540,.truncation 3⟩, ⟨28866,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20602,.truncation 4⟩, ⟨25545,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨11020,.truncation 5⟩, ⟨22677,.truncation 3⟩, ⟨22679,.neighbor⟩, ⟨22680,.truncation 3⟩, ⟨22681,.neighbor⟩, ⟨22683,.truncation 3⟩, ⟨22684,.neighbor⟩, ⟨22685,.truncation 3⟩, ⟨23540,.neighbor⟩, ⟨28477,.truncation 1⟩, ⟨28866,.neighbor⟩, ⟨29409,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20601,.truncation 4⟩, ⟨25545,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32602,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10892,.truncation 5⟩, ⟨22677,.truncation 3⟩, ⟨23540,.neighbor⟩, ⟨28477,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20600,.truncation 4⟩, ⟨25545,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33402,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22661,.truncation 3⟩, ⟨23540,.neighbor⟩, ⟨28477,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1246

private def plans : List Plan := [⟨Stage1245.overrides,Stage1245.pieces⟩, ⟨Stage1246.overrides,Stage1246.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1246 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2932 (ordinaryHeadBands% 2932,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1244 Rebate800OrdinaryScanReads1242To1244.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1244<headSlot k) (high : headSlot k≤1246) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1245 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1246 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1245=2932 by decide +kernel] at lower
  rw [show firstHeadScore 1246=2936 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2932≤k := lower.trans starts
  have beforeEnd : k<2944 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1244 1246
    Rebate800OrdinaryScanReads1242To1244.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1244To1246

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1246To1248

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1247

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20585,.truncation 4⟩, ⟨26466,.truncation 2⟩, ⟨30998,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11143,.truncation 5⟩, ⟨23526,.truncation 3⟩, ⟨28858,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20584,.truncation 4⟩, ⟨25533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10987,.truncation 5⟩, ⟨22665,.truncation 3⟩, ⟨22666,.neighbor⟩, ⟨22667,.truncation 3⟩, ⟨22668,.neighbor⟩, ⟨22669,.truncation 3⟩, ⟨22670,.neighbor⟩, ⟨22673,.truncation 3⟩, ⟨22674,.neighbor⟩, ⟨22675,.truncation 3⟩, ⟨23526,.neighbor⟩, ⟨28469,.truncation 1⟩, ⟨28858,.neighbor⟩, ⟨29404,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20584,.truncation 4⟩, ⟨25533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32598,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10866,.truncation 5⟩, ⟨22662,.truncation 3⟩, ⟨22663,.neighbor⟩, ⟨22664,.truncation 3⟩, ⟨23526,.neighbor⟩, ⟨28469,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20583,.truncation 4⟩, ⟨25533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33398,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22645,.truncation 3⟩, ⟨23526,.neighbor⟩, ⟨28469,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1247

namespace Stage1248

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20568,.truncation 4⟩, ⟨26457,.truncation 2⟩, ⟨30994,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11110,.truncation 5⟩, ⟨23513,.truncation 3⟩, ⟨28850,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20567,.truncation 4⟩, ⟨25521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10976,.truncation 5⟩, ⟨22659,.truncation 3⟩, ⟨23513,.neighbor⟩, ⟨28461,.truncation 1⟩, ⟨28850,.neighbor⟩, ⟨29398,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20567,.truncation 4⟩, ⟨25521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32594,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10847,.truncation 5⟩, ⟨22648,.truncation 3⟩, ⟨22653,.neighbor⟩, ⟨22655,.truncation 3⟩, ⟨23513,.neighbor⟩, ⟨28461,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20566,.truncation 4⟩, ⟨25521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33394,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22629,.truncation 3⟩, ⟨22633,.neighbor⟩, ⟨22634,.truncation 3⟩, ⟨23513,.neighbor⟩, ⟨28461,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1248

private def plans : List Plan := [⟨Stage1247.overrides,Stage1247.pieces⟩, ⟨Stage1248.overrides,Stage1248.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1248 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2940 (ordinaryHeadBands% 2940,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1246 Rebate800OrdinaryScanReads1244To1246.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1246<headSlot k) (high : headSlot k≤1248) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1247 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1248 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1247=2940 by decide +kernel] at lower
  rw [show firstHeadScore 1248=2944 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2940≤k := lower.trans starts
  have beforeEnd : k<2952 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1246 1248
    Rebate800OrdinaryScanReads1244To1246.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1246To1248

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1248To1250

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1249

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20551,.truncation 4⟩, ⟨26448,.truncation 2⟩, ⟨30990,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11078,.truncation 5⟩, ⟨23500,.truncation 3⟩, ⟨28842,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20550,.truncation 4⟩, ⟨25509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10945,.truncation 5⟩, ⟨22643,.truncation 3⟩, ⟨23500,.neighbor⟩, ⟨28453,.truncation 1⟩, ⟨28842,.neighbor⟩, ⟨29393,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20550,.truncation 4⟩, ⟨25509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32590,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10813,.truncation 5⟩, ⟨22637,.truncation 3⟩, ⟨22638,.neighbor⟩, ⟨22643,.truncation 3⟩, ⟨23500,.neighbor⟩, ⟨28453,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20549,.truncation 4⟩, ⟨25509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33390,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22613,.truncation 3⟩, ⟨22615,.neighbor⟩, ⟨22616,.truncation 3⟩, ⟨23500,.neighbor⟩, ⟨28453,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1249

namespace Stage1250

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20534,.truncation 4⟩, ⟨26438,.truncation 2⟩, ⟨30986,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11046,.truncation 5⟩, ⟨23487,.truncation 3⟩, ⟨28834,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20533,.truncation 4⟩, ⟨25497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10911,.truncation 5⟩, ⟨22627,.truncation 3⟩, ⟨23487,.neighbor⟩, ⟨28445,.truncation 1⟩, ⟨28834,.neighbor⟩, ⟨29388,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20532,.truncation 4⟩, ⟨25497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32586,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10778,.truncation 5⟩, ⟨22621,.truncation 3⟩, ⟨22623,.neighbor⟩, ⟨22625,.truncation 3⟩, ⟨23487,.neighbor⟩, ⟨28445,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20532,.truncation 4⟩, ⟨25497,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33386,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22598,.truncation 3⟩, ⟨22605,.neighbor⟩, ⟨22606,.truncation 3⟩, ⟨23487,.neighbor⟩, ⟨28445,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1250

private def plans : List Plan := [⟨Stage1249.overrides,Stage1249.pieces⟩, ⟨Stage1250.overrides,Stage1250.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1250 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2948 (ordinaryHeadBands% 2948,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1248 Rebate800OrdinaryScanReads1246To1248.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1248<headSlot k) (high : headSlot k≤1250) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1249 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1250 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1249=2948 by decide +kernel] at lower
  rw [show firstHeadScore 1250=2952 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2948≤k := lower.trans starts
  have beforeEnd : k<2960 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1248 1250
    Rebate800OrdinaryScanReads1246To1248.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1248To1250

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1250To1252

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1251

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20516,.truncation 4⟩, ⟨26429,.truncation 2⟩, ⟨30982,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11032,.truncation 5⟩, ⟨23474,.truncation 3⟩, ⟨28826,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20516,.truncation 4⟩, ⟨25485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10878,.truncation 5⟩, ⟨22611,.truncation 3⟩, ⟨23474,.neighbor⟩, ⟨28437,.truncation 1⟩, ⟨28826,.neighbor⟩, ⟨29383,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20515,.truncation 4⟩, ⟨25485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32582,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10744,.truncation 5⟩, ⟨22611,.truncation 3⟩, ⟨23474,.neighbor⟩, ⟨28437,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20514,.truncation 4⟩, ⟨25485,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33382,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22582,.truncation 3⟩, ⟨22586,.neighbor⟩, ⟨22588,.truncation 3⟩, ⟨22593,.neighbor⟩, ⟨22595,.truncation 3⟩, ⟨23474,.neighbor⟩, ⟨28437,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1251

namespace Stage1252

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20499,.truncation 4⟩, ⟨26420,.truncation 2⟩, ⟨30978,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11006,.truncation 5⟩, ⟨23460,.truncation 3⟩, ⟨28818,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20498,.truncation 4⟩, ⟨25473,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10845,.truncation 5⟩, ⟨22595,.truncation 3⟩, ⟨23460,.neighbor⟩, ⟨28429,.truncation 1⟩, ⟨28818,.neighbor⟩, ⟨29378,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20498,.truncation 4⟩, ⟨25473,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32578,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10719,.truncation 5⟩, ⟨22595,.truncation 3⟩, ⟨23460,.neighbor⟩, ⟨28429,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20497,.truncation 4⟩, ⟨25473,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33378,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22568,.truncation 3⟩, ⟨22569,.neighbor⟩, ⟨22570,.truncation 3⟩, ⟨22571,.neighbor⟩, ⟨22573,.truncation 3⟩, ⟨22576,.neighbor⟩, ⟨22577,.truncation 3⟩, ⟨22578,.neighbor⟩, ⟨22579,.truncation 3⟩, ⟨23460,.neighbor⟩, ⟨28429,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1252

private def plans : List Plan := [⟨Stage1251.overrides,Stage1251.pieces⟩, ⟨Stage1252.overrides,Stage1252.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1252 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2956 (ordinaryHeadBands% 2956,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1250 Rebate800OrdinaryScanReads1248To1250.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1250<headSlot k) (high : headSlot k≤1252) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1251 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1252 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1251=2956 by decide +kernel] at lower
  rw [show firstHeadScore 1252=2960 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2956≤k := lower.trans starts
  have beforeEnd : k<2968 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1250 1252
    Rebate800OrdinaryScanReads1248To1250.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1250To1252

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1252To1254

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1253

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20482,.truncation 4⟩, ⟨26411,.truncation 2⟩, ⟨30974,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10974,.truncation 5⟩, ⟨23447,.truncation 3⟩, ⟨28810,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20481,.truncation 4⟩, ⟨25461,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10811,.truncation 5⟩, ⟨22579,.truncation 3⟩, ⟨23447,.neighbor⟩, ⟨28421,.truncation 1⟩, ⟨28810,.neighbor⟩, ⟨29372,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20481,.truncation 4⟩, ⟨25461,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32574,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10699,.truncation 5⟩, ⟨22579,.truncation 3⟩, ⟨23447,.neighbor⟩, ⟨28421,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20480,.truncation 4⟩, ⟨25461,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33374,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22561,.truncation 3⟩, ⟨22562,.neighbor⟩, ⟨22563,.truncation 3⟩, ⟨23447,.neighbor⟩, ⟨28421,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1253

namespace Stage1254

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20465,.truncation 4⟩, ⟨26402,.truncation 2⟩, ⟨30970,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10941,.truncation 5⟩, ⟨23434,.truncation 3⟩, ⟨28802,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20464,.truncation 4⟩, ⟨25449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10797,.truncation 5⟩, ⟨22563,.truncation 3⟩, ⟨23434,.neighbor⟩, ⟨28413,.truncation 1⟩, ⟨28802,.neighbor⟩, ⟨29367,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20463,.truncation 4⟩, ⟨25449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32570,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10665,.truncation 5⟩, ⟨22563,.truncation 3⟩, ⟨23434,.neighbor⟩, ⟨28413,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20463,.truncation 4⟩, ⟨25449,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33370,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22547,.truncation 3⟩, ⟨23434,.neighbor⟩, ⟨28413,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1254

private def plans : List Plan := [⟨Stage1253.overrides,Stage1253.pieces⟩, ⟨Stage1254.overrides,Stage1254.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1254 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2964 (ordinaryHeadBands% 2964,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1252 Rebate800OrdinaryScanReads1250To1252.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1252<headSlot k) (high : headSlot k≤1254) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1253 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1254 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1253=2964 by decide +kernel] at lower
  rw [show firstHeadScore 1254=2968 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2964≤k := lower.trans starts
  have beforeEnd : k<2976 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1252 1254
    Rebate800OrdinaryScanReads1250To1252.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1252To1254

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1254To1256

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1255

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20448,.truncation 4⟩, ⟨26393,.truncation 2⟩, ⟨30966,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10909,.truncation 5⟩, ⟨23421,.truncation 3⟩, ⟨28794,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20447,.truncation 4⟩, ⟨25437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10769,.truncation 5⟩, ⟨22548,.truncation 3⟩, ⟨23421,.neighbor⟩, ⟨28405,.truncation 1⟩, ⟨28794,.neighbor⟩, ⟨29362,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20446,.truncation 4⟩, ⟨25437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32566,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10631,.truncation 5⟩, ⟨22547,.truncation 3⟩, ⟨23421,.neighbor⟩, ⟨28405,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20446,.truncation 4⟩, ⟨25437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33366,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22531,.truncation 3⟩, ⟨23421,.neighbor⟩, ⟨28405,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1255

namespace Stage1256

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨20430,.truncation 4⟩, ⟨26384,.truncation 2⟩, ⟨30962,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10877,.truncation 5⟩, ⟨23408,.truncation 3⟩, ⟨28786,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨20430,.truncation 4⟩, ⟨25425,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨10736,.truncation 5⟩, ⟨22532,.truncation 3⟩, ⟨23408,.neighbor⟩, ⟨28397,.truncation 1⟩, ⟨28786,.neighbor⟩, ⟨29357,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20429,.truncation 4⟩, ⟨25425,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32562,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨10596,.truncation 5⟩, ⟨22531,.truncation 3⟩, ⟨23408,.neighbor⟩, ⟨28397,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20428,.truncation 4⟩, ⟨25425,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33362,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22515,.truncation 3⟩, ⟨23408,.neighbor⟩, ⟨28397,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1256

private def plans : List Plan := [⟨Stage1255.overrides,Stage1255.pieces⟩, ⟨Stage1256.overrides,Stage1256.pieces⟩]

def packed := Rebate800OrdinaryBoundary1256.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2972 (ordinaryHeadBands% 2972,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1254 Rebate800OrdinaryScanReads1252To1254.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1254<headSlot k) (high : headSlot k≤1256) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1255 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1256 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1255=2972 by decide +kernel] at lower
  rw [show firstHeadScore 1256=2976 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2972≤k := lower.trans starts
  have beforeEnd : k<2984 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1254 1256
    Rebate800OrdinaryScanReads1252To1254.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1254To1256

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1224To1256

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1224 1256 Rebate800OrdinaryBoundary1224.packed Rebate800OrdinaryBoundary1256.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1224To1226.block).append Rebate800OrdinaryScanReads1226To1228.block).append Rebate800OrdinaryScanReads1228To1230.block).append Rebate800OrdinaryScanReads1230To1232.block).append Rebate800OrdinaryScanReads1232To1234.block).append Rebate800OrdinaryScanReads1234To1236.block).append Rebate800OrdinaryScanReads1236To1238.block).append Rebate800OrdinaryScanReads1238To1240.block).append Rebate800OrdinaryScanReads1240To1242.block).append Rebate800OrdinaryScanReads1242To1244.block).append Rebate800OrdinaryScanReads1244To1246.block).append Rebate800OrdinaryScanReads1246To1248.block).append Rebate800OrdinaryScanReads1248To1250.block).append Rebate800OrdinaryScanReads1250To1252.block).append Rebate800OrdinaryScanReads1252To1254.block).append Rebate800OrdinaryScanReads1254To1256.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1224To1256
