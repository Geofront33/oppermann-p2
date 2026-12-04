import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary326
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary358

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads326To328

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage327

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24895,.truncation 4⟩, ⟨28790,.truncation 2⟩, ⟨32011,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26863,.truncation 3⟩, ⟨30717,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24887,.truncation 4⟩, ⟨28541,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32811,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26656,.truncation 3⟩, ⟨26863,.neighbor⟩, ⟨30467,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24878,.truncation 4⟩, ⟨28541,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33611,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26656,.truncation 3⟩, ⟨26863,.neighbor⟩, ⟨30467,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24869,.truncation 4⟩, ⟨28541,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26655,.truncation 3⟩, ⟨26863,.neighbor⟩, ⟨30467,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage327

namespace Stage328

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24869,.truncation 4⟩, ⟨28788,.truncation 2⟩, ⟨32010,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26860,.truncation 3⟩, ⟨30716,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24856,.truncation 4⟩, ⟨28538,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26656,.truncation 3⟩, ⟨26860,.neighbor⟩, ⟨30466,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24843,.truncation 4⟩, ⟨28538,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33610,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26656,.truncation 3⟩, ⟨26860,.neighbor⟩, ⟨30466,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24830,.truncation 4⟩, ⟨28538,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26652,.truncation 3⟩, ⟨26653,.neighbor⟩, ⟨26654,.truncation 3⟩, ⟨26860,.neighbor⟩, ⟨30466,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage328

private def plans : List Plan := [⟨Stage327.overrides,Stage327.pieces⟩, ⟨Stage328.overrides,Stage328.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 328 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1927 (ordinaryHeadBands% 1927,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 326 Rebate800OrdinaryBoundary326.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 326<headSlot k) (high : headSlot k≤328) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 327 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 328 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 327=1927 by decide +kernel] at lower
  rw [show firstHeadScore 328=1928 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1927≤k := lower.trans starts
  have beforeEnd : k<1936 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 326 328
    Rebate800OrdinaryBoundary326.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads326To328

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads328To330

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage329

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24903,.truncation 4⟩, ⟨28786,.truncation 2⟩, ⟨32009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26857,.truncation 3⟩, ⟨30715,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24898,.truncation 4⟩, ⟨28536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26651,.truncation 3⟩, ⟨26857,.neighbor⟩, ⟨30463,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24892,.truncation 4⟩, ⟨28536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26651,.truncation 3⟩, ⟨26857,.neighbor⟩, ⟨30463,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24887,.truncation 4⟩, ⟨28536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26651,.truncation 3⟩, ⟨26857,.neighbor⟩, ⟨30463,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage329

namespace Stage330

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24894,.truncation 4⟩, ⟨28784,.truncation 2⟩, ⟨32008,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26854,.truncation 3⟩, ⟨30713,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24887,.truncation 4⟩, ⟨28532,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32808,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26651,.truncation 3⟩, ⟨26854,.neighbor⟩, ⟨30461,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24881,.truncation 4⟩, ⟨28532,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33608,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26651,.truncation 3⟩, ⟨26854,.neighbor⟩, ⟨30461,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24874,.truncation 4⟩, ⟨28532,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26647,.truncation 3⟩, ⟨26854,.neighbor⟩, ⟨30461,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage330

private def plans : List Plan := [⟨Stage329.overrides,Stage329.pieces⟩, ⟨Stage330.overrides,Stage330.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 330 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1929 (ordinaryHeadBands% 1929,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 328 Rebate800OrdinaryScanReads326To328.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 328<headSlot k) (high : headSlot k≤330) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 329 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 330 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 329=1929 by decide +kernel] at lower
  rw [show firstHeadScore 330=1930 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1929≤k := lower.trans starts
  have beforeEnd : k<1938 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 328 330
    Rebate800OrdinaryScanReads326To328.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads328To330

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads330To332

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage331

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24889,.truncation 4⟩, ⟨28781,.truncation 2⟩, ⟨32007,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26850,.truncation 3⟩, ⟨30712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24882,.truncation 4⟩, ⟨28529,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32807,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26647,.truncation 3⟩, ⟨26850,.neighbor⟩, ⟨30459,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24876,.truncation 4⟩, ⟨28529,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33607,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26647,.truncation 3⟩, ⟨26850,.neighbor⟩, ⟨30459,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24869,.truncation 4⟩, ⟨28529,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26644,.truncation 3⟩, ⟨26645,.neighbor⟩, ⟨26646,.truncation 3⟩, ⟨26850,.neighbor⟩, ⟨30459,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage331

namespace Stage332

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24871,.truncation 4⟩, ⟨28779,.truncation 2⟩, ⟨32006,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26847,.truncation 3⟩, ⟨30711,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24861,.truncation 4⟩, ⟨28526,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26644,.truncation 3⟩, ⟨26645,.neighbor⟩, ⟨26646,.truncation 3⟩, ⟨26847,.neighbor⟩, ⟨30458,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24851,.truncation 4⟩, ⟨28526,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33606,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26644,.truncation 3⟩, ⟨26645,.neighbor⟩, ⟨26646,.truncation 3⟩, ⟨26847,.neighbor⟩, ⟨30458,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24842,.truncation 4⟩, ⟨28526,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26639,.truncation 3⟩, ⟨26641,.neighbor⟩, ⟨26643,.truncation 3⟩, ⟨26847,.neighbor⟩, ⟨30458,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage332

private def plans : List Plan := [⟨Stage331.overrides,Stage331.pieces⟩, ⟨Stage332.overrides,Stage332.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 332 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1931 (ordinaryHeadBands% 1931,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 330 Rebate800OrdinaryScanReads328To330.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 330<headSlot k) (high : headSlot k≤332) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 331 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 332 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 331=1931 by decide +kernel] at lower
  rw [show firstHeadScore 332=1932 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1931≤k := lower.trans starts
  have beforeEnd : k<1940 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 330 332
    Rebate800OrdinaryScanReads328To330.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads330To332

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads332To334

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage333

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24874,.truncation 4⟩, ⟨28777,.truncation 2⟩, ⟨32005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26844,.truncation 3⟩, ⟨30710,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24865,.truncation 4⟩, ⟨28524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26639,.truncation 3⟩, ⟨26844,.neighbor⟩, ⟨30456,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24857,.truncation 4⟩, ⟨28524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26639,.truncation 3⟩, ⟨26844,.neighbor⟩, ⟨30456,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24849,.truncation 4⟩, ⟨28524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26635,.truncation 3⟩, ⟨26636,.neighbor⟩, ⟨26639,.truncation 3⟩, ⟨26844,.neighbor⟩, ⟨30456,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage333

namespace Stage334

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24851,.truncation 4⟩, ⟨28775,.truncation 2⟩, ⟨32004,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26841,.truncation 3⟩, ⟨30709,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24839,.truncation 4⟩, ⟨28521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32804,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26639,.truncation 3⟩, ⟨26841,.neighbor⟩, ⟨30454,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24827,.truncation 4⟩, ⟨28521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33604,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26639,.truncation 3⟩, ⟨26841,.neighbor⟩, ⟨30454,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24816,.truncation 4⟩, ⟨28521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26635,.truncation 3⟩, ⟨26841,.neighbor⟩, ⟨30454,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage334

private def plans : List Plan := [⟨Stage333.overrides,Stage333.pieces⟩, ⟨Stage334.overrides,Stage334.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 334 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1933 (ordinaryHeadBands% 1933,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 332 Rebate800OrdinaryScanReads330To332.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 332<headSlot k) (high : headSlot k≤334) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 333 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 334 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 333=1933 by decide +kernel] at lower
  rw [show firstHeadScore 334=1934 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1933≤k := lower.trans starts
  have beforeEnd : k<1942 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 332 334
    Rebate800OrdinaryScanReads330To332.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads332To334

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads334To336

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage335

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24875,.truncation 4⟩, ⟨28773,.truncation 2⟩, ⟨32003,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26838,.truncation 3⟩, ⟨30708,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24869,.truncation 4⟩, ⟨28518,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32803,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26635,.truncation 3⟩, ⟨26838,.neighbor⟩, ⟨30452,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24863,.truncation 4⟩, ⟨28518,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33603,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26635,.truncation 3⟩, ⟨26838,.neighbor⟩, ⟨30452,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24857,.truncation 4⟩, ⟨28518,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26633,.truncation 3⟩, ⟨26838,.neighbor⟩, ⟨30452,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage335

namespace Stage336

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24751,.truncation 4⟩, ⟨28771,.truncation 2⟩, ⟨32002,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26835,.truncation 3⟩, ⟨30707,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24721,.truncation 4⟩, ⟨28515,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26635,.truncation 3⟩, ⟨26835,.neighbor⟩, ⟨30451,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24692,.truncation 4⟩, ⟨28515,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33602,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26635,.truncation 3⟩, ⟨26835,.neighbor⟩, ⟨30451,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24665,.truncation 4⟩, ⟨28515,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26631,.truncation 3⟩, ⟨26835,.neighbor⟩, ⟨30451,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage336

private def plans : List Plan := [⟨Stage335.overrides,Stage335.pieces⟩, ⟨Stage336.overrides,Stage336.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 336 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1935 (ordinaryHeadBands% 1935,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 334 Rebate800OrdinaryScanReads332To334.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 334<headSlot k) (high : headSlot k≤336) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 335 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 336 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 335=1935 by decide +kernel] at lower
  rw [show firstHeadScore 336=1936 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1935≤k := lower.trans starts
  have beforeEnd : k<1944 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 334 336
    Rebate800OrdinaryScanReads332To334.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads334To336

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads336To338

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage337

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24861,.truncation 4⟩, ⟨28769,.truncation 2⟩, ⟨32001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26832,.truncation 3⟩, ⟨30706,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24854,.truncation 4⟩, ⟨28513,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26627,.truncation 3⟩, ⟨26628,.neighbor⟩, ⟨26629,.truncation 3⟩, ⟨26630,.neighbor⟩, ⟨26631,.truncation 3⟩, ⟨26832,.neighbor⟩, ⟨30449,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24847,.truncation 4⟩, ⟨28513,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26627,.truncation 3⟩, ⟨26628,.neighbor⟩, ⟨26629,.truncation 3⟩, ⟨26630,.neighbor⟩, ⟨26631,.truncation 3⟩, ⟨26832,.neighbor⟩, ⟨30449,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24839,.truncation 4⟩, ⟨28513,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26627,.truncation 3⟩, ⟨26832,.neighbor⟩, ⟨30449,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage337

namespace Stage338

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24862,.truncation 4⟩, ⟨28767,.truncation 2⟩, ⟨32000,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26829,.truncation 3⟩, ⟨30704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24855,.truncation 4⟩, ⟨28510,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32800,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26624,.truncation 3⟩, ⟨26625,.neighbor⟩, ⟨26626,.truncation 3⟩, ⟨26829,.neighbor⟩, ⟨30447,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24849,.truncation 4⟩, ⟨28510,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33600,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26624,.truncation 3⟩, ⟨26625,.neighbor⟩, ⟨26626,.truncation 3⟩, ⟨26829,.neighbor⟩, ⟨30447,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24843,.truncation 4⟩, ⟨28510,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26623,.truncation 3⟩, ⟨26829,.neighbor⟩, ⟨30447,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage338

private def plans : List Plan := [⟨Stage337.overrides,Stage337.pieces⟩, ⟨Stage338.overrides,Stage338.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 338 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1937 (ordinaryHeadBands% 1937,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 336 Rebate800OrdinaryScanReads334To336.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 336<headSlot k) (high : headSlot k≤338) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 337 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 338 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 337=1937 by decide +kernel] at lower
  rw [show firstHeadScore 338=1938 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1937≤k := lower.trans starts
  have beforeEnd : k<1946 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 336 338
    Rebate800OrdinaryScanReads334To336.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads336To338

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads338To340

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage339

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24852,.truncation 4⟩, ⟨28764,.truncation 2⟩, ⟨31999,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26826,.truncation 3⟩, ⟨30703,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24844,.truncation 4⟩, ⟨28507,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32799,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26623,.truncation 3⟩, ⟨26826,.neighbor⟩, ⟨30445,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24836,.truncation 4⟩, ⟨28507,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33599,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26623,.truncation 3⟩, ⟨26826,.neighbor⟩, ⟨30445,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24829,.truncation 4⟩, ⟨28507,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26623,.truncation 3⟩, ⟨26826,.neighbor⟩, ⟨30445,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage339

namespace Stage340

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24806,.truncation 4⟩, ⟨28762,.truncation 2⟩, ⟨31998,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26823,.truncation 3⟩, ⟨30702,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24790,.truncation 4⟩, ⟨28504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26623,.truncation 3⟩, ⟨26823,.neighbor⟩, ⟨30443,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24774,.truncation 4⟩, ⟨28504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33598,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26623,.truncation 3⟩, ⟨26823,.neighbor⟩, ⟨30443,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24759,.truncation 4⟩, ⟨28504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26619,.truncation 3⟩, ⟨26620,.neighbor⟩, ⟨26623,.truncation 3⟩, ⟨26823,.neighbor⟩, ⟨30443,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage340

private def plans : List Plan := [⟨Stage339.overrides,Stage339.pieces⟩, ⟨Stage340.overrides,Stage340.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 340 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1939 (ordinaryHeadBands% 1939,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 338 Rebate800OrdinaryScanReads336To338.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 338<headSlot k) (high : headSlot k≤340) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 339 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 340 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 339=1939 by decide +kernel] at lower
  rw [show firstHeadScore 340=1940 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1939≤k := lower.trans starts
  have beforeEnd : k<1948 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 338 340
    Rebate800OrdinaryScanReads336To338.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads338To340

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads340To342

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage341

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24859,.truncation 4⟩, ⟨28760,.truncation 2⟩, ⟨31997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26819,.truncation 3⟩, ⟨30701,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24855,.truncation 4⟩, ⟨28501,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26616,.truncation 3⟩, ⟨26617,.neighbor⟩, ⟨26618,.truncation 3⟩, ⟨26819,.neighbor⟩, ⟨30441,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24850,.truncation 4⟩, ⟨28501,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26615,.truncation 3⟩, ⟨26617,.neighbor⟩, ⟨26618,.truncation 3⟩, ⟨26819,.neighbor⟩, ⟨30441,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24846,.truncation 4⟩, ⟨28501,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26612,.truncation 3⟩, ⟨26613,.neighbor⟩, ⟨26614,.truncation 3⟩, ⟨26819,.neighbor⟩, ⟨30441,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage341

namespace Stage342

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24847,.truncation 4⟩, ⟨28758,.truncation 2⟩, ⟨31996,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26816,.truncation 3⟩, ⟨30700,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24842,.truncation 4⟩, ⟨28498,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32796,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26610,.truncation 3⟩, ⟨26816,.neighbor⟩, ⟨30439,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24836,.truncation 4⟩, ⟨28498,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33596,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26610,.truncation 3⟩, ⟨26816,.neighbor⟩, ⟨30439,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24830,.truncation 4⟩, ⟨28498,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26607,.truncation 3⟩, ⟨26816,.neighbor⟩, ⟨30439,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage342

private def plans : List Plan := [⟨Stage341.overrides,Stage341.pieces⟩, ⟨Stage342.overrides,Stage342.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 342 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1941 (ordinaryHeadBands% 1941,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 340 Rebate800OrdinaryScanReads338To340.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 340<headSlot k) (high : headSlot k≤342) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 341 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 342 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 341=1941 by decide +kernel] at lower
  rw [show firstHeadScore 342=1942 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1941≤k := lower.trans starts
  have beforeEnd : k<1950 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 340 342
    Rebate800OrdinaryScanReads338To340.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads340To342

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads342To344

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage343

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24832,.truncation 4⟩, ⟨28756,.truncation 2⟩, ⟨31995,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26813,.truncation 3⟩, ⟨30698,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24824,.truncation 4⟩, ⟨28495,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32795,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26607,.truncation 3⟩, ⟨26813,.neighbor⟩, ⟨30437,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24816,.truncation 4⟩, ⟨28495,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33595,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26607,.truncation 3⟩, ⟨26813,.neighbor⟩, ⟨30437,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24808,.truncation 4⟩, ⟨28495,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26603,.truncation 3⟩, ⟨26604,.neighbor⟩, ⟨26605,.truncation 3⟩, ⟨26813,.neighbor⟩, ⟨30437,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage343

namespace Stage344

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24820,.truncation 4⟩, ⟨28754,.truncation 2⟩, ⟨31994,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26810,.truncation 3⟩, ⟨30697,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24810,.truncation 4⟩, ⟨28492,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26603,.truncation 3⟩, ⟨26604,.neighbor⟩, ⟨26605,.truncation 3⟩, ⟨26810,.neighbor⟩, ⟨30435,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24801,.truncation 4⟩, ⟨28492,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33594,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26603,.truncation 3⟩, ⟨26604,.neighbor⟩, ⟨26605,.truncation 3⟩, ⟨26810,.neighbor⟩, ⟨30435,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24791,.truncation 4⟩, ⟨28492,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26603,.truncation 3⟩, ⟨26810,.neighbor⟩, ⟨30435,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage344

private def plans : List Plan := [⟨Stage343.overrides,Stage343.pieces⟩, ⟨Stage344.overrides,Stage344.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 344 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1943 (ordinaryHeadBands% 1943,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 342 Rebate800OrdinaryScanReads340To342.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 342<headSlot k) (high : headSlot k≤344) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 343 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 344 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 343=1943 by decide +kernel] at lower
  rw [show firstHeadScore 344=1944 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1943≤k := lower.trans starts
  have beforeEnd : k<1952 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 342 344
    Rebate800OrdinaryScanReads340To342.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads342To344

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads344To346

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage345

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24833,.truncation 4⟩, ⟨28751,.truncation 2⟩, ⟨31993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26806,.truncation 3⟩, ⟨30696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24827,.truncation 4⟩, ⟨28489,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26600,.truncation 3⟩, ⟨26806,.neighbor⟩, ⟨30433,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24821,.truncation 4⟩, ⟨28489,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26599,.truncation 3⟩, ⟨26806,.neighbor⟩, ⟨30433,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24815,.truncation 4⟩, ⟨28489,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26598,.truncation 3⟩, ⟨26806,.neighbor⟩, ⟨30433,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage345

namespace Stage346

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24833,.truncation 4⟩, ⟨28749,.truncation 2⟩, ⟨31992,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26803,.truncation 3⟩, ⟨30695,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24827,.truncation 4⟩, ⟨28486,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32792,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26595,.truncation 3⟩, ⟨26803,.neighbor⟩, ⟨30430,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24822,.truncation 4⟩, ⟨28486,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33592,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26595,.truncation 3⟩, ⟨26803,.neighbor⟩, ⟨30430,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24817,.truncation 4⟩, ⟨28486,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26592,.truncation 3⟩, ⟨26803,.neighbor⟩, ⟨30430,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage346

private def plans : List Plan := [⟨Stage345.overrides,Stage345.pieces⟩, ⟨Stage346.overrides,Stage346.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 346 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1945 (ordinaryHeadBands% 1945,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 344 Rebate800OrdinaryScanReads342To344.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 344<headSlot k) (high : headSlot k≤346) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 345 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 346 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 345=1945 by decide +kernel] at lower
  rw [show firstHeadScore 346=1946 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1945≤k := lower.trans starts
  have beforeEnd : k<1954 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 344 346
    Rebate800OrdinaryScanReads342To344.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads344To346

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads346To348

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage347

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24767,.truncation 4⟩, ⟨28747,.truncation 2⟩, ⟨31991,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26800,.truncation 3⟩, ⟨30694,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24749,.truncation 4⟩, ⟨28483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32791,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26592,.truncation 3⟩, ⟨26594,.neighbor⟩, ⟨26595,.truncation 3⟩, ⟨26800,.neighbor⟩, ⟨30429,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24732,.truncation 4⟩, ⟨28483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33591,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26592,.truncation 3⟩, ⟨26800,.neighbor⟩, ⟨30429,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24714,.truncation 4⟩, ⟨28483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26591,.truncation 3⟩, ⟨26800,.neighbor⟩, ⟨30429,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage347

namespace Stage348

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24778,.truncation 4⟩, ⟨28745,.truncation 2⟩, ⟨31990,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26797,.truncation 3⟩, ⟨30693,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24763,.truncation 4⟩, ⟨28480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26592,.truncation 3⟩, ⟨26797,.neighbor⟩, ⟨30427,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24749,.truncation 4⟩, ⟨28480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33590,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26592,.truncation 3⟩, ⟨26797,.neighbor⟩, ⟨30427,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24735,.truncation 4⟩, ⟨28480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26588,.truncation 3⟩, ⟨26589,.neighbor⟩, ⟨26591,.truncation 3⟩, ⟨26797,.neighbor⟩, ⟨30427,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage348

private def plans : List Plan := [⟨Stage347.overrides,Stage347.pieces⟩, ⟨Stage348.overrides,Stage348.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 348 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1947 (ordinaryHeadBands% 1947,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 346 Rebate800OrdinaryScanReads344To346.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 346<headSlot k) (high : headSlot k≤348) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 347 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 348 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 347=1947 by decide +kernel] at lower
  rw [show firstHeadScore 348=1948 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1947≤k := lower.trans starts
  have beforeEnd : k<1956 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 346 348
    Rebate800OrdinaryScanReads344To346.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads346To348

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads348To350

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage349

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24823,.truncation 4⟩, ⟨28743,.truncation 2⟩, ⟨31989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26794,.truncation 3⟩, ⟨30691,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24818,.truncation 4⟩, ⟨28477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26584,.truncation 3⟩, ⟨26585,.neighbor⟩, ⟨26586,.truncation 3⟩, ⟨26794,.neighbor⟩, ⟨30425,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24813,.truncation 4⟩, ⟨28477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26584,.truncation 3⟩, ⟨26585,.neighbor⟩, ⟨26586,.truncation 3⟩, ⟨26794,.neighbor⟩, ⟨30425,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24808,.truncation 4⟩, ⟨28477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26580,.truncation 3⟩, ⟨26581,.neighbor⟩, ⟨26583,.truncation 3⟩, ⟨26794,.neighbor⟩, ⟨30425,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage349

namespace Stage350

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24658,.truncation 4⟩, ⟨28741,.truncation 2⟩, ⟨31988,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26791,.truncation 3⟩, ⟨30691,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24622,.truncation 4⟩, ⟨28475,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32788,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26584,.truncation 3⟩, ⟨26791,.neighbor⟩, ⟨30424,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24588,.truncation 4⟩, ⟨28475,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33588,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26584,.truncation 3⟩, ⟨26791,.neighbor⟩, ⟨30424,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24568,.truncation 4⟩, ⟨28475,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26580,.truncation 3⟩, ⟨26581,.neighbor⟩, ⟨26583,.truncation 3⟩, ⟨26791,.neighbor⟩, ⟨30424,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage350

private def plans : List Plan := [⟨Stage349.overrides,Stage349.pieces⟩, ⟨Stage350.overrides,Stage350.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 350 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1949 (ordinaryHeadBands% 1949,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 348 Rebate800OrdinaryScanReads346To348.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 348<headSlot k) (high : headSlot k≤350) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 349 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 350 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 349=1949 by decide +kernel] at lower
  rw [show firstHeadScore 350=1950 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1949≤k := lower.trans starts
  have beforeEnd : k<1958 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 348 350
    Rebate800OrdinaryScanReads346To348.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads348To350

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads350To352

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage351

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24819,.truncation 4⟩, ⟨28739,.truncation 2⟩, ⟨31987,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26788,.truncation 3⟩, ⟨30689,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24815,.truncation 4⟩, ⟨28472,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32787,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26576,.truncation 3⟩, ⟨26788,.neighbor⟩, ⟨30422,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24811,.truncation 4⟩, ⟨28472,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33587,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26576,.truncation 3⟩, ⟨26788,.neighbor⟩, ⟨30422,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24808,.truncation 4⟩, ⟨28472,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26572,.truncation 3⟩, ⟨26788,.neighbor⟩, ⟨30422,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage351

namespace Stage352

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24789,.truncation 4⟩, ⟨28736,.truncation 2⟩, ⟨31986,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26785,.truncation 3⟩, ⟨30688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24780,.truncation 4⟩, ⟨28469,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26572,.truncation 3⟩, ⟨26785,.neighbor⟩, ⟨30420,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24770,.truncation 4⟩, ⟨28469,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33586,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26572,.truncation 3⟩, ⟨26785,.neighbor⟩, ⟨30420,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24761,.truncation 4⟩, ⟨28469,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26569,.truncation 3⟩, ⟨26785,.neighbor⟩, ⟨30420,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage352

private def plans : List Plan := [⟨Stage351.overrides,Stage351.pieces⟩, ⟨Stage352.overrides,Stage352.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 352 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1951 (ordinaryHeadBands% 1951,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 350 Rebate800OrdinaryScanReads348To350.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 350<headSlot k) (high : headSlot k≤352) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 351 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 352 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 351=1951 by decide +kernel] at lower
  rw [show firstHeadScore 352=1952 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1951≤k := lower.trans starts
  have beforeEnd : k<1960 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 350 352
    Rebate800OrdinaryScanReads348To350.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads350To352

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads352To354

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage353

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24791,.truncation 4⟩, ⟨28734,.truncation 2⟩, ⟨31985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26781,.truncation 3⟩, ⟨30687,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24783,.truncation 4⟩, ⟨28466,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26568,.truncation 3⟩, ⟨26781,.neighbor⟩, ⟨30418,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24774,.truncation 4⟩, ⟨28466,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26568,.truncation 3⟩, ⟨26781,.neighbor⟩, ⟨30418,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24766,.truncation 4⟩, ⟨28466,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26566,.truncation 3⟩, ⟨26781,.neighbor⟩, ⟨30418,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage353

namespace Stage354

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24800,.truncation 4⟩, ⟨28732,.truncation 2⟩, ⟨31984,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26778,.truncation 3⟩, ⟨30686,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24794,.truncation 4⟩, ⟨28463,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32784,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26562,.truncation 3⟩, ⟨26778,.neighbor⟩, ⟨30416,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24789,.truncation 4⟩, ⟨28463,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33584,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26562,.truncation 3⟩, ⟨26778,.neighbor⟩, ⟨30416,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24784,.truncation 4⟩, ⟨28463,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26561,.truncation 3⟩, ⟨26778,.neighbor⟩, ⟨30416,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage354

private def plans : List Plan := [⟨Stage353.overrides,Stage353.pieces⟩, ⟨Stage354.overrides,Stage354.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 354 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1953 (ordinaryHeadBands% 1953,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 352 Rebate800OrdinaryScanReads350To352.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 352<headSlot k) (high : headSlot k≤354) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 353 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 354 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 353=1953 by decide +kernel] at lower
  rw [show firstHeadScore 354=1954 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1953≤k := lower.trans starts
  have beforeEnd : k<1962 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 352 354
    Rebate800OrdinaryScanReads350To352.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads352To354

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads354To356

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage355

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24754,.truncation 4⟩, ⟨28730,.truncation 2⟩, ⟨31983,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26775,.truncation 3⟩, ⟨30685,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24741,.truncation 4⟩, ⟨28460,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32783,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26561,.truncation 3⟩, ⟨26775,.neighbor⟩, ⟨30414,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24728,.truncation 4⟩, ⟨28460,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33583,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26561,.truncation 3⟩, ⟨26775,.neighbor⟩, ⟨30414,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24714,.truncation 4⟩, ⟨28460,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26557,.truncation 3⟩, ⟨26558,.neighbor⟩, ⟨26560,.truncation 3⟩, ⟨26775,.neighbor⟩, ⟨30414,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage355

namespace Stage356

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24776,.truncation 4⟩, ⟨28728,.truncation 2⟩, ⟨31982,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26772,.truncation 3⟩, ⟨30684,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24768,.truncation 4⟩, ⟨28457,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26560,.truncation 3⟩, ⟨26772,.neighbor⟩, ⟨30412,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24759,.truncation 4⟩, ⟨28457,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33582,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26557,.truncation 3⟩, ⟨26558,.neighbor⟩, ⟨26560,.truncation 3⟩, ⟨26772,.neighbor⟩, ⟨30412,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24751,.truncation 4⟩, ⟨28457,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26556,.truncation 3⟩, ⟨26772,.neighbor⟩, ⟨30412,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage356

private def plans : List Plan := [⟨Stage355.overrides,Stage355.pieces⟩, ⟨Stage356.overrides,Stage356.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 356 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1955 (ordinaryHeadBands% 1955,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 354 Rebate800OrdinaryScanReads352To354.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 354<headSlot k) (high : headSlot k≤356) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 355 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 356 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 355=1955 by decide +kernel] at lower
  rw [show firstHeadScore 356=1956 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1955≤k := lower.trans starts
  have beforeEnd : k<1964 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 354 356
    Rebate800OrdinaryScanReads352To354.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads354To356

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads356To358

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage357

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24786,.truncation 4⟩, ⟨28726,.truncation 2⟩, ⟨31981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26769,.truncation 3⟩, ⟨30682,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24780,.truncation 4⟩, ⟨28454,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26555,.truncation 3⟩, ⟨26769,.neighbor⟩, ⟨30410,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24775,.truncation 4⟩, ⟨28454,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26555,.truncation 3⟩, ⟨26769,.neighbor⟩, ⟨30410,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24769,.truncation 4⟩, ⟨28454,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26552,.truncation 3⟩, ⟨26769,.neighbor⟩, ⟨30410,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage357

namespace Stage358

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24772,.truncation 4⟩, ⟨28723,.truncation 2⟩, ⟨31980,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26765,.truncation 3⟩, ⟨30681,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24765,.truncation 4⟩, ⟨28451,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32780,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26552,.truncation 3⟩, ⟨26765,.neighbor⟩, ⟨30408,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24757,.truncation 4⟩, ⟨28451,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33580,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26552,.truncation 3⟩, ⟨26765,.neighbor⟩, ⟨30408,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24750,.truncation 4⟩, ⟨28451,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26546,.truncation 3⟩, ⟨26765,.neighbor⟩, ⟨30408,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage358

private def plans : List Plan := [⟨Stage357.overrides,Stage357.pieces⟩, ⟨Stage358.overrides,Stage358.pieces⟩]

def packed := Rebate800OrdinaryBoundary358.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1957 (ordinaryHeadBands% 1957,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 356 Rebate800OrdinaryScanReads354To356.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 356<headSlot k) (high : headSlot k≤358) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 357 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 358 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 357=1957 by decide +kernel] at lower
  rw [show firstHeadScore 358=1958 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1957≤k := lower.trans starts
  have beforeEnd : k<1966 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 356 358
    Rebate800OrdinaryScanReads354To356.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads356To358

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch326To358

theorem certified : Rebate800StageReads.CertifiedBlock 25000 326 358 Rebate800OrdinaryBoundary326.packed Rebate800OrdinaryBoundary358.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads326To328.block).append Rebate800OrdinaryScanReads328To330.block).append Rebate800OrdinaryScanReads330To332.block).append Rebate800OrdinaryScanReads332To334.block).append Rebate800OrdinaryScanReads334To336.block).append Rebate800OrdinaryScanReads336To338.block).append Rebate800OrdinaryScanReads338To340.block).append Rebate800OrdinaryScanReads340To342.block).append Rebate800OrdinaryScanReads342To344.block).append Rebate800OrdinaryScanReads344To346.block).append Rebate800OrdinaryScanReads346To348.block).append Rebate800OrdinaryScanReads348To350.block).append Rebate800OrdinaryScanReads350To352.block).append Rebate800OrdinaryScanReads352To354.block).append Rebate800OrdinaryScanReads354To356.block).append Rebate800OrdinaryScanReads356To358.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch326To358
