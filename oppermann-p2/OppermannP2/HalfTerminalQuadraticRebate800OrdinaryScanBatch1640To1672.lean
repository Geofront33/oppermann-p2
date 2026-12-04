import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1640
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1672

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1640To1642

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1641

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13751,.truncation 4⟩, ⟨21987,.truncation 2⟩, ⟨22787,.fallback⟩, ⟨29421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18270,.truncation 3⟩, ⟨25704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13749,.truncation 4⟩, ⟨20807,.truncation 2⟩, ⟨21987,.neighbor⟩, ⟨22787,.truncation 2⟩, ⟨30221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17029,.truncation 3⟩, ⟨18270,.neighbor⟩, ⟨18272,.truncation 3⟩, ⟨25320,.truncation 1⟩, ⟨25704,.neighbor⟩, ⟨26504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13748,.truncation 4⟩, ⟨20807,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16996,.truncation 3⟩, ⟨18272,.neighbor⟩, ⟨25320,.truncation 1⟩, ⟨26504,.neighbor⟩, ⟨27304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20807,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18272,.neighbor⟩, ⟨25320,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21987,22787)]
  | _, _ => []

end Stage1641

namespace Stage1642

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31821,31823)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13733,.truncation 4⟩, ⟨21975,.truncation 2⟩, ⟨22779,.fallback⟩, ⟨29417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18254,.truncation 3⟩, ⟨25696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13733,.truncation 4⟩, ⟨20795,.truncation 2⟩, ⟨21975,.neighbor⟩, ⟨22775,.truncation 2⟩, ⟨22778,.fallback⟩, ⟨30217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17013,.truncation 3⟩, ⟨17018,.neighbor⟩, ⟨17021,.truncation 3⟩, ⟨17023,.neighbor⟩, ⟨17024,.truncation 3⟩, ⟨18254,.neighbor⟩, ⟨18260,.truncation 3⟩, ⟨25312,.truncation 1⟩, ⟨25696,.neighbor⟩, ⟨26496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13731,.truncation 4⟩, ⟨20795,.truncation 2⟩, ⟨22775,.neighbor⟩, ⟨22779,.truncation 2⟩, ⟨31017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16981,.truncation 3⟩, ⟨18260,.neighbor⟩, ⟨25312,.truncation 1⟩, ⟨26496,.neighbor⟩, ⟨27296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20795,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18260,.neighbor⟩, ⟨25312,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21975,22779)]
  | 1, true => [(22775,22778)]
  | _, _ => []

end Stage1642

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1641.overrides,Stage1641.pieces⟩,Stage1641.quadraticRuns⟩,Stage1641.fullRuns⟩, ⟨⟨⟨Stage1642.overrides,Stage1642.pieces⟩,Stage1642.quadraticRuns⟩,Stage1642.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1642 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4517 (ordinaryHeadBands% 4517,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1640 Rebate800OrdinaryBoundary1640.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1640<headSlot k) (high : headSlot k≤1642) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1641 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1642 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1641=4517 by decide +kernel] at lower
  rw [show firstHeadScore 1642=4521 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4517≤k := lower.trans starts
  have beforeEnd : k<4529 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1640 1642
    Rebate800OrdinaryBoundary1640.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1640To1642

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1642To1644

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1643

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31817,31821)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13716,.truncation 4⟩, ⟨21963,.truncation 2⟩, ⟨22771,.fallback⟩, ⟨29413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18238,.truncation 3⟩, ⟨25688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13714,.truncation 4⟩, ⟨20783,.truncation 2⟩, ⟨21963,.neighbor⟩, ⟨22763,.truncation 2⟩, ⟨22770,.fallback⟩, ⟨30213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17004,.truncation 3⟩, ⟨17005,.neighbor⟩, ⟨17011,.truncation 3⟩, ⟨18238,.neighbor⟩, ⟨18246,.truncation 3⟩, ⟨25304,.truncation 1⟩, ⟨25688,.neighbor⟩, ⟨26488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13713,.truncation 4⟩, ⟨20783,.truncation 2⟩, ⟨22763,.neighbor⟩, ⟨22771,.truncation 2⟩, ⟨31013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16965,.truncation 3⟩, ⟨18246,.neighbor⟩, ⟨25304,.truncation 1⟩, ⟨26488,.neighbor⟩, ⟨27288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20783,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18246,.neighbor⟩, ⟨25304,.truncation 1⟩, ⟨27288,.neighbor⟩, ⟨27292,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21963,22771)]
  | 1, true => [(22763,22770)]
  | _, _ => []

end Stage1643

namespace Stage1644

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31813,31818)]
  | 5 => [(31813,31814)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13699,.truncation 4⟩, ⟨21951,.truncation 2⟩, ⟨22759,.fallback⟩, ⟨29409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18222,.truncation 3⟩, ⟨25680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13698,.truncation 4⟩, ⟨20771,.truncation 2⟩, ⟨21951,.neighbor⟩, ⟨22751,.truncation 2⟩, ⟨22759,.fallback⟩, ⟨30209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16995,.truncation 3⟩, ⟨18222,.neighbor⟩, ⟨18231,.truncation 3⟩, ⟨25296,.truncation 1⟩, ⟨25680,.neighbor⟩, ⟨26480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13696,.truncation 4⟩, ⟨20771,.truncation 2⟩, ⟨22751,.neighbor⟩, ⟨22759,.truncation 2⟩, ⟨31009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16950,.truncation 3⟩, ⟨16951,.neighbor⟩, ⟨16952,.truncation 3⟩, ⟨16955,.neighbor⟩, ⟨16959,.truncation 3⟩, ⟨18231,.neighbor⟩, ⟨25296,.truncation 1⟩, ⟨26480,.neighbor⟩, ⟨27280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20771,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18231,.neighbor⟩, ⟨25296,.truncation 1⟩, ⟨27280,.neighbor⟩, ⟨27287,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21951,22759)]
  | 1, true => [(22751,22759)]
  | _, _ => []

end Stage1644

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1643.overrides,Stage1643.pieces⟩,Stage1643.quadraticRuns⟩,Stage1643.fullRuns⟩, ⟨⟨⟨Stage1644.overrides,Stage1644.pieces⟩,Stage1644.quadraticRuns⟩,Stage1644.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1644 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4525 (ordinaryHeadBands% 4525,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1642 Rebate800OrdinaryScanReads1640To1642.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1642<headSlot k) (high : headSlot k≤1644) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1643 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1644 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1643=4525 by decide +kernel] at lower
  rw [show firstHeadScore 1644=4529 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4525≤k := lower.trans starts
  have beforeEnd : k<4537 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1642 1644
    Rebate800OrdinaryScanReads1640To1642.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1642To1644

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1644To1646

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1645

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31809,31818)]
  | 5 => [(31809,31813)]
  | 6 => [(31809,31812)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13681,.truncation 4⟩, ⟨21939,.truncation 2⟩, ⟨22750,.fallback⟩, ⟨29405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18206,.truncation 3⟩, ⟨25672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13681,.truncation 4⟩, ⟨20759,.truncation 2⟩, ⟨21939,.neighbor⟩, ⟨22739,.truncation 2⟩, ⟨22749,.fallback⟩, ⟨30205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16980,.truncation 3⟩, ⟨18206,.neighbor⟩, ⟨18219,.truncation 3⟩, ⟨25288,.truncation 1⟩, ⟨25672,.neighbor⟩, ⟨26472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13680,.truncation 4⟩, ⟨20759,.truncation 2⟩, ⟨22739,.neighbor⟩, ⟨22750,.truncation 2⟩, ⟨31005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16948,.truncation 3⟩, ⟨18219,.neighbor⟩, ⟨25288,.truncation 1⟩, ⟨26472,.neighbor⟩, ⟨27272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20759,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18219,.neighbor⟩, ⟨25288,.truncation 1⟩, ⟨27272,.neighbor⟩, ⟨27280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21939,22750)]
  | 1, true => [(22739,22749)]
  | _, _ => []

end Stage1645

namespace Stage1646

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31805,31817)]
  | 5 => [(31805,31809)]
  | 6 => [(31805,31809)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13663,.truncation 4⟩, ⟨21927,.truncation 2⟩, ⟨22742,.fallback⟩, ⟨29401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18190,.truncation 3⟩, ⟨25664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13661,.truncation 4⟩, ⟨20747,.truncation 2⟩, ⟨21927,.neighbor⟩, ⟨22727,.truncation 2⟩, ⟨22741,.fallback⟩, ⟨30201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16965,.truncation 3⟩, ⟨18190,.neighbor⟩, ⟨18206,.truncation 3⟩, ⟨25280,.truncation 1⟩, ⟨25664,.neighbor⟩, ⟨26464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13661,.truncation 4⟩, ⟨20747,.truncation 2⟩, ⟨22727,.neighbor⟩, ⟨22742,.truncation 2⟩, ⟨31001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16932,.truncation 3⟩, ⟨18206,.neighbor⟩, ⟨25280,.truncation 1⟩, ⟨26464,.neighbor⟩, ⟨27264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20747,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18206,.neighbor⟩, ⟨25280,.truncation 1⟩, ⟨27264,.neighbor⟩, ⟨27275,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21927,22742)]
  | 1, true => [(22727,22741)]
  | _, _ => []

end Stage1646

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1645.overrides,Stage1645.pieces⟩,Stage1645.quadraticRuns⟩,Stage1645.fullRuns⟩, ⟨⟨⟨Stage1646.overrides,Stage1646.pieces⟩,Stage1646.quadraticRuns⟩,Stage1646.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1646 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4533 (ordinaryHeadBands% 4533,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1644 Rebate800OrdinaryScanReads1642To1644.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1644<headSlot k) (high : headSlot k≤1646) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1645 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1646 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1645=4533 by decide +kernel] at lower
  rw [show firstHeadScore 1646=4537 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4533≤k := lower.trans starts
  have beforeEnd : k<4545 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1644 1646
    Rebate800OrdinaryScanReads1642To1644.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1644To1646

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1646To1648

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1647

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31801,31813)]
  | 5 => [(31801,31809)]
  | 6 => [(31801,31807)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13646,.truncation 4⟩, ⟨21915,.truncation 2⟩, ⟨22731,.fallback⟩, ⟨29397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18174,.truncation 3⟩, ⟨25656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13645,.truncation 4⟩, ⟨20735,.truncation 2⟩, ⟨21915,.neighbor⟩, ⟨22715,.truncation 2⟩, ⟨22731,.fallback⟩, ⟨30197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16950,.truncation 3⟩, ⟨16951,.neighbor⟩, ⟨16952,.truncation 3⟩, ⟨16955,.neighbor⟩, ⟨16957,.truncation 3⟩, ⟨18174,.neighbor⟩, ⟨18190,.truncation 3⟩, ⟨25272,.truncation 1⟩, ⟨25656,.neighbor⟩, ⟨26456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨13643,.truncation 4⟩, ⟨20735,.truncation 2⟩, ⟨22715,.neighbor⟩, ⟨22731,.truncation 2⟩, ⟨30997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16916,.truncation 3⟩, ⟨18190,.neighbor⟩, ⟨25272,.truncation 1⟩, ⟨26456,.neighbor⟩, ⟨27256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20735,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨18190,.neighbor⟩, ⟨25272,.truncation 1⟩, ⟨27256,.neighbor⟩, ⟨27270,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21915,22731)]
  | 1, true => [(22715,22731)]
  | _, _ => []

end Stage1647

namespace Stage1648

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31797,31813)]
  | 5 => [(31797,31808)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13629,.truncation 4⟩, ⟨21903,.truncation 2⟩, ⟨22721,.fallback⟩, ⟨29393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18158,.truncation 3⟩, ⟨25648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13628,.truncation 4⟩, ⟨20724,.truncation 2⟩, ⟨21903,.neighbor⟩, ⟨22703,.truncation 2⟩, ⟨22720,.fallback⟩, ⟨30193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16948,.truncation 3⟩, ⟨18158,.neighbor⟩, ⟨18178,.truncation 3⟩, ⟨25264,.truncation 1⟩, ⟨25648,.neighbor⟩, ⟨26448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20724,.truncation 2⟩, ⟨22703,.neighbor⟩, ⟨22721,.truncation 2⟩, ⟨30993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16901,.truncation 3⟩, ⟨18178,.neighbor⟩, ⟨25264,.truncation 1⟩, ⟨26448,.neighbor⟩, ⟨27248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20723,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25264,.truncation 1⟩, ⟨27248,.neighbor⟩, ⟨27264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21903,22721)]
  | 1, true => [(22703,22720)]
  | _, _ => []

end Stage1648

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1647.overrides,Stage1647.pieces⟩,Stage1647.quadraticRuns⟩,Stage1647.fullRuns⟩, ⟨⟨⟨Stage1648.overrides,Stage1648.pieces⟩,Stage1648.quadraticRuns⟩,Stage1648.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1648 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4541 (ordinaryHeadBands% 4541,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1646 Rebate800OrdinaryScanReads1644To1646.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1646<headSlot k) (high : headSlot k≤1648) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1647 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1648 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1647=4541 by decide +kernel] at lower
  rw [show firstHeadScore 1648=4545 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4541≤k := lower.trans starts
  have beforeEnd : k<4553 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1646 1648
    Rebate800OrdinaryScanReads1644To1646.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1646To1648

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1648To1650

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1649

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31793,31812)]
  | 5 => [(31793,31805)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13610,.truncation 4⟩, ⟨21891,.truncation 2⟩, ⟨22713,.fallback⟩, ⟨29389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18142,.truncation 3⟩, ⟨25640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13609,.truncation 4⟩, ⟨20712,.truncation 2⟩, ⟨21891,.neighbor⟩, ⟨22691,.truncation 2⟩, ⟨22712,.fallback⟩, ⟨30189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16923,.truncation 3⟩, ⟨16924,.neighbor⟩, ⟨16932,.truncation 3⟩, ⟨18142,.neighbor⟩, ⟨18165,.truncation 3⟩, ⟨25256,.truncation 1⟩, ⟨25640,.neighbor⟩, ⟨26440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20712,.truncation 2⟩, ⟨22691,.neighbor⟩, ⟨22713,.truncation 2⟩, ⟨30989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16885,.truncation 3⟩, ⟨16891,.neighbor⟩, ⟨16892,.truncation 3⟩, ⟨18165,.neighbor⟩, ⟨25256,.truncation 1⟩, ⟨26440,.neighbor⟩, ⟨27240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20712,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25256,.truncation 1⟩, ⟨27240,.neighbor⟩, ⟨27258,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21891,22713)]
  | 1, true => [(22691,22712)]
  | _, _ => []

end Stage1649

namespace Stage1650

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31789,31809)]
  | 5 => [(31789,31804)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13593,.truncation 4⟩, ⟨21879,.truncation 2⟩, ⟨22703,.fallback⟩, ⟨29385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18126,.truncation 3⟩, ⟨25632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13592,.truncation 4⟩, ⟨20700,.truncation 2⟩, ⟨21879,.neighbor⟩, ⟨22679,.truncation 2⟩, ⟨22703,.fallback⟩, ⟨30185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16916,.truncation 3⟩, ⟨18126,.neighbor⟩, ⟨18150,.truncation 3⟩, ⟨25248,.truncation 1⟩, ⟨25632,.neighbor⟩, ⟨26432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20700,.truncation 2⟩, ⟨22679,.neighbor⟩, ⟨22703,.truncation 2⟩, ⟨30985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16871,.truncation 3⟩, ⟨16872,.neighbor⟩, ⟨16874,.truncation 3⟩, ⟨18150,.neighbor⟩, ⟨25248,.truncation 1⟩, ⟨26432,.neighbor⟩, ⟨27232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20700,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25248,.truncation 1⟩, ⟨27232,.neighbor⟩, ⟨27253,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21879,22703)]
  | 1, true => [(22679,22703)]
  | _, _ => []

end Stage1650

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1649.overrides,Stage1649.pieces⟩,Stage1649.quadraticRuns⟩,Stage1649.fullRuns⟩, ⟨⟨⟨Stage1650.overrides,Stage1650.pieces⟩,Stage1650.quadraticRuns⟩,Stage1650.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1650 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4549 (ordinaryHeadBands% 4549,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1648 Rebate800OrdinaryScanReads1646To1648.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1648<headSlot k) (high : headSlot k≤1650) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1649 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1650 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1649=4549 by decide +kernel] at lower
  rw [show firstHeadScore 1650=4553 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4549≤k := lower.trans starts
  have beforeEnd : k<4561 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1648 1650
    Rebate800OrdinaryScanReads1646To1648.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1648To1650

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1650To1652

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1651

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31785,31808)]
  | 5 => [(31785,31803)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13577,.truncation 4⟩, ⟨21867,.truncation 2⟩, ⟨22692,.fallback⟩, ⟨29381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18110,.truncation 3⟩, ⟨25624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13575,.truncation 4⟩, ⟨20688,.truncation 2⟩, ⟨21867,.neighbor⟩, ⟨22667,.truncation 2⟩, ⟨22691,.fallback⟩, ⟨30181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16901,.truncation 3⟩, ⟨18110,.neighbor⟩, ⟨18137,.truncation 3⟩, ⟨25241,.truncation 1⟩, ⟨25624,.neighbor⟩, ⟨26424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20688,.truncation 2⟩, ⟨22667,.neighbor⟩, ⟨22692,.truncation 2⟩, ⟨30981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16868,.truncation 3⟩, ⟨18137,.neighbor⟩, ⟨25241,.truncation 1⟩, ⟨26424,.neighbor⟩, ⟨27224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20688,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25241,.truncation 1⟩, ⟨27224,.neighbor⟩, ⟨27248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21867,22692)]
  | 1, true => [(22667,22691)]
  | _, _ => []

end Stage1651

namespace Stage1652

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31781,31807)]
  | 5 => [(31781,31801)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13557,.truncation 4⟩, ⟨21855,.truncation 2⟩, ⟨22684,.fallback⟩, ⟨29377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18094,.truncation 3⟩, ⟨25616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13557,.truncation 4⟩, ⟨20676,.truncation 2⟩, ⟨21855,.neighbor⟩, ⟨22655,.truncation 2⟩, ⟨22683,.fallback⟩, ⟨30177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16885,.truncation 3⟩, ⟨16891,.neighbor⟩, ⟨16892,.truncation 3⟩, ⟨18094,.neighbor⟩, ⟨18124,.truncation 3⟩, ⟨25233,.truncation 1⟩, ⟨25616,.neighbor⟩, ⟨26416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20676,.truncation 2⟩, ⟨22655,.neighbor⟩, ⟨22684,.truncation 2⟩, ⟨30977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16852,.truncation 3⟩, ⟨18124,.neighbor⟩, ⟨25233,.truncation 1⟩, ⟨26416,.neighbor⟩, ⟨27216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20676,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25233,.truncation 1⟩, ⟨27216,.neighbor⟩, ⟨27241,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21855,22684)]
  | 1, true => [(22655,22683)]
  | _, _ => []

end Stage1652

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1651.overrides,Stage1651.pieces⟩,Stage1651.quadraticRuns⟩,Stage1651.fullRuns⟩, ⟨⟨⟨Stage1652.overrides,Stage1652.pieces⟩,Stage1652.quadraticRuns⟩,Stage1652.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1652 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4557 (ordinaryHeadBands% 4557,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1650 Rebate800OrdinaryScanReads1648To1650.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1650<headSlot k) (high : headSlot k≤1652) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1651 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1652 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1651=4557 by decide +kernel] at lower
  rw [show firstHeadScore 1652=4561 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4557≤k := lower.trans starts
  have beforeEnd : k<4569 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1650 1652
    Rebate800OrdinaryScanReads1648To1650.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1650To1652

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1652To1654

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1653

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31777,31805)]
  | 5 => [(31777,31799)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13540,.truncation 4⟩, ⟨21843,.truncation 2⟩, ⟨22675,.fallback⟩, ⟨29373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18078,.truncation 3⟩, ⟨25608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13539,.truncation 4⟩, ⟨20664,.truncation 2⟩, ⟨21843,.neighbor⟩, ⟨22643,.truncation 2⟩, ⟨22675,.fallback⟩, ⟨30173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16871,.truncation 3⟩, ⟨16872,.neighbor⟩, ⟨16874,.truncation 3⟩, ⟨16876,.neighbor⟩, ⟨16877,.truncation 3⟩, ⟨18078,.neighbor⟩, ⟨18110,.truncation 3⟩, ⟨25225,.truncation 1⟩, ⟨25608,.neighbor⟩, ⟨26408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20664,.truncation 2⟩, ⟨22643,.neighbor⟩, ⟨22675,.truncation 2⟩, ⟨30973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16837,.truncation 3⟩, ⟨18110,.neighbor⟩, ⟨25225,.truncation 1⟩, ⟨26408,.neighbor⟩, ⟨27208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20664,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25225,.truncation 1⟩, ⟨27208,.neighbor⟩, ⟨27237,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21843,22675)]
  | 1, true => [(22643,22675)]
  | _, _ => []

end Stage1653

namespace Stage1654

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31773,31803)]
  | 5 => [(31773,31798)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13524,.truncation 4⟩, ⟨21831,.truncation 2⟩, ⟨22663,.fallback⟩, ⟨29369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18062,.truncation 3⟩, ⟨25600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13522,.truncation 4⟩, ⟨20652,.truncation 2⟩, ⟨21831,.neighbor⟩, ⟨22631,.truncation 2⟩, ⟨22663,.fallback⟩, ⟨30169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16868,.truncation 3⟩, ⟨18062,.neighbor⟩, ⟨18096,.truncation 3⟩, ⟨25217,.truncation 1⟩, ⟨25600,.neighbor⟩, ⟨26400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20652,.truncation 2⟩, ⟨22631,.neighbor⟩, ⟨22663,.truncation 2⟩, ⟨30969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16821,.truncation 3⟩, ⟨18096,.neighbor⟩, ⟨25217,.truncation 1⟩, ⟨26400,.neighbor⟩, ⟨27200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20652,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25217,.truncation 1⟩, ⟨27200,.neighbor⟩, ⟨27232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21831,22663)]
  | 1, true => [(22631,22663)]
  | _, _ => []

end Stage1654

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1653.overrides,Stage1653.pieces⟩,Stage1653.quadraticRuns⟩,Stage1653.fullRuns⟩, ⟨⟨⟨Stage1654.overrides,Stage1654.pieces⟩,Stage1654.quadraticRuns⟩,Stage1654.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1654 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4565 (ordinaryHeadBands% 4565,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1652 Rebate800OrdinaryScanReads1650To1652.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1652<headSlot k) (high : headSlot k≤1654) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1653 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1654 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1653=4565 by decide +kernel] at lower
  rw [show firstHeadScore 1654=4569 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4565≤k := lower.trans starts
  have beforeEnd : k<4577 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1652 1654
    Rebate800OrdinaryScanReads1650To1652.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1652To1654

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1654To1656

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1655

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31769,31802)]
  | 5 => [(31769,31797)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13505,.truncation 4⟩, ⟨21819,.truncation 2⟩, ⟨22655,.fallback⟩, ⟨29365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18046,.truncation 3⟩, ⟨25592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13505,.truncation 4⟩, ⟨20640,.truncation 2⟩, ⟨21819,.neighbor⟩, ⟨22619,.truncation 2⟩, ⟨22654,.fallback⟩, ⟨30165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16852,.truncation 3⟩, ⟨18046,.neighbor⟩, ⟨18083,.truncation 3⟩, ⟨25209,.truncation 1⟩, ⟨25592,.neighbor⟩, ⟨26392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20640,.truncation 2⟩, ⟨22619,.neighbor⟩, ⟨22655,.truncation 2⟩, ⟨30965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16805,.truncation 3⟩, ⟨16806,.neighbor⟩, ⟨16808,.truncation 3⟩, ⟨16809,.neighbor⟩, ⟨16813,.truncation 3⟩, ⟨16814,.neighbor⟩, ⟨16815,.truncation 3⟩, ⟨16816,.neighbor⟩, ⟨16817,.truncation 3⟩, ⟨18083,.neighbor⟩, ⟨25209,.truncation 1⟩, ⟨26392,.neighbor⟩, ⟨27192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20640,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25209,.truncation 1⟩, ⟨27192,.neighbor⟩, ⟨27224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21819,22655)]
  | 1, true => [(22619,22654)]
  | _, _ => []

end Stage1655

namespace Stage1656

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31765,31801)]
  | 5 => [(31765,31793)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13487,.truncation 4⟩, ⟨21807,.truncation 2⟩, ⟨22647,.fallback⟩, ⟨29361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18030,.truncation 3⟩, ⟨25584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13485,.truncation 4⟩, ⟨20628,.truncation 2⟩, ⟨21807,.neighbor⟩, ⟨22607,.truncation 2⟩, ⟨22646,.fallback⟩, ⟨30161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16837,.truncation 3⟩, ⟨18030,.neighbor⟩, ⟨18070,.truncation 3⟩, ⟨25201,.truncation 1⟩, ⟨25584,.neighbor⟩, ⟨26384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20628,.truncation 2⟩, ⟨22607,.neighbor⟩, ⟨22647,.truncation 2⟩, ⟨30961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16804,.truncation 3⟩, ⟨18070,.neighbor⟩, ⟨25201,.truncation 1⟩, ⟨26384,.neighbor⟩, ⟨27184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20628,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25201,.truncation 1⟩, ⟨27184,.neighbor⟩, ⟨27220,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21807,22647)]
  | 1, true => [(22607,22646)]
  | _, _ => []

end Stage1656

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1655.overrides,Stage1655.pieces⟩,Stage1655.quadraticRuns⟩,Stage1655.fullRuns⟩, ⟨⟨⟨Stage1656.overrides,Stage1656.pieces⟩,Stage1656.quadraticRuns⟩,Stage1656.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1656 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4573 (ordinaryHeadBands% 4573,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1654 Rebate800OrdinaryScanReads1652To1654.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1654<headSlot k) (high : headSlot k≤1656) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1655 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1656 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1655=4573 by decide +kernel] at lower
  rw [show firstHeadScore 1656=4577 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4573≤k := lower.trans starts
  have beforeEnd : k<4585 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1654 1656
    Rebate800OrdinaryScanReads1652To1654.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1654To1656

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1656To1658

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1657

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31761,31798)]
  | 5 => [(31761,31793)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13471,.truncation 4⟩, ⟨21795,.truncation 2⟩, ⟨22635,.fallback⟩, ⟨29357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18014,.truncation 3⟩, ⟨25576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13469,.truncation 4⟩, ⟨20616,.truncation 2⟩, ⟨21795,.neighbor⟩, ⟨22595,.truncation 2⟩, ⟨22635,.fallback⟩, ⟨30157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16822,.truncation 3⟩, ⟨16824,.neighbor⟩, ⟨16825,.truncation 3⟩, ⟨16834,.neighbor⟩, ⟨16835,.truncation 3⟩, ⟨18014,.neighbor⟩, ⟨18055,.truncation 3⟩, ⟨25193,.truncation 1⟩, ⟨25576,.neighbor⟩, ⟨26376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20616,.truncation 2⟩, ⟨22595,.neighbor⟩, ⟨22635,.truncation 2⟩, ⟨30957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16788,.truncation 3⟩, ⟨18055,.neighbor⟩, ⟨25193,.truncation 1⟩, ⟨26376,.neighbor⟩, ⟨27176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20616,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25193,.truncation 1⟩, ⟨27176,.neighbor⟩, ⟨27215,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21795,22635)]
  | 1, true => [(22595,22635)]
  | _, _ => []

end Stage1657

namespace Stage1658

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31757,31798)]
  | 5 => [(31757,31793)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13453,.truncation 4⟩, ⟨21783,.truncation 2⟩, ⟨22626,.fallback⟩, ⟨29353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17998,.truncation 3⟩, ⟨25568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13453,.truncation 4⟩, ⟨20604,.truncation 2⟩, ⟨21783,.neighbor⟩, ⟨22583,.truncation 2⟩, ⟨22625,.fallback⟩, ⟨30153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16818,.truncation 3⟩, ⟨17998,.neighbor⟩, ⟨18043,.truncation 3⟩, ⟨25185,.truncation 1⟩, ⟨25568,.neighbor⟩, ⟨26368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20604,.truncation 2⟩, ⟨22583,.neighbor⟩, ⟨22626,.truncation 2⟩, ⟨30953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16774,.truncation 3⟩, ⟨18043,.neighbor⟩, ⟨25185,.truncation 1⟩, ⟨26368,.neighbor⟩, ⟨27168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20604,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25185,.truncation 1⟩, ⟨27168,.neighbor⟩, ⟨27208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21783,22626)]
  | 1, true => [(22583,22625)]
  | _, _ => []

end Stage1658

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1657.overrides,Stage1657.pieces⟩,Stage1657.quadraticRuns⟩,Stage1657.fullRuns⟩, ⟨⟨⟨Stage1658.overrides,Stage1658.pieces⟩,Stage1658.quadraticRuns⟩,Stage1658.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1658 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4581 (ordinaryHeadBands% 4581,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1656 Rebate800OrdinaryScanReads1654To1656.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1656<headSlot k) (high : headSlot k≤1658) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1657 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1658 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1657=4581 by decide +kernel] at lower
  rw [show firstHeadScore 1658=4585 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4581≤k := lower.trans starts
  have beforeEnd : k<4593 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1656 1658
    Rebate800OrdinaryScanReads1654To1656.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1656To1658

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1658To1660

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1659

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31753,31797)]
  | 5 => [(31753,31789)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13434,.truncation 4⟩, ⟨21771,.truncation 2⟩, ⟨22618,.fallback⟩, ⟨29349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17982,.truncation 3⟩, ⟨25560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13433,.truncation 4⟩, ⟨20592,.truncation 2⟩, ⟨21771,.neighbor⟩, ⟨22571,.truncation 2⟩, ⟨22617,.fallback⟩, ⟨30149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16804,.truncation 3⟩, ⟨17982,.neighbor⟩, ⟨18030,.truncation 3⟩, ⟨25177,.truncation 1⟩, ⟨25560,.neighbor⟩, ⟨26360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20592,.truncation 2⟩, ⟨22571,.neighbor⟩, ⟨22618,.truncation 2⟩, ⟨30949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16758,.truncation 3⟩, ⟨16760,.neighbor⟩, ⟨16764,.truncation 3⟩, ⟨16765,.neighbor⟩, ⟨16766,.truncation 3⟩, ⟨18030,.neighbor⟩, ⟨25177,.truncation 1⟩, ⟨26360,.neighbor⟩, ⟨27160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25177,.truncation 1⟩, ⟨27160,.neighbor⟩, ⟨27203,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21771,22618)]
  | 1, true => [(22571,22617)]
  | _, _ => []

end Stage1659

namespace Stage1660

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31749,31793)]
  | 5 => [(31749,31788)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13418,.truncation 4⟩, ⟨21759,.truncation 2⟩, ⟨22607,.fallback⟩, ⟨29345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17966,.truncation 3⟩, ⟨25552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13416,.truncation 4⟩, ⟨20580,.truncation 2⟩, ⟨21759,.neighbor⟩, ⟨22559,.truncation 2⟩, ⟨22607,.fallback⟩, ⟨30145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16788,.truncation 3⟩, ⟨17966,.neighbor⟩, ⟨18014,.truncation 3⟩, ⟨25169,.truncation 1⟩, ⟨25552,.neighbor⟩, ⟨26352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20580,.truncation 2⟩, ⟨22559,.neighbor⟩, ⟨22607,.truncation 2⟩, ⟨30945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16749,.truncation 3⟩, ⟨16750,.neighbor⟩, ⟨16752,.truncation 3⟩, ⟨18014,.neighbor⟩, ⟨25169,.truncation 1⟩, ⟨26352,.neighbor⟩, ⟨27152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25169,.truncation 1⟩, ⟨27152,.neighbor⟩, ⟨27198,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21759,22607)]
  | 1, true => [(22559,22607)]
  | _, _ => []

end Stage1660

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1659.overrides,Stage1659.pieces⟩,Stage1659.quadraticRuns⟩,Stage1659.fullRuns⟩, ⟨⟨⟨Stage1660.overrides,Stage1660.pieces⟩,Stage1660.quadraticRuns⟩,Stage1660.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1660 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4589 (ordinaryHeadBands% 4589,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1658 Rebate800OrdinaryScanReads1656To1658.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1658<headSlot k) (high : headSlot k≤1660) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1659 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1660 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1659=4589 by decide +kernel] at lower
  rw [show firstHeadScore 1660=4593 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4589≤k := lower.trans starts
  have beforeEnd : k<4601 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1658 1660
    Rebate800OrdinaryScanReads1656To1658.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1658To1660

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1660To1662

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1661

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31745,31793)]
  | 5 => [(31745,31788)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13401,.truncation 4⟩, ⟨21747,.truncation 2⟩, ⟨22597,.fallback⟩, ⟨29341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17950,.truncation 3⟩, ⟨25544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13400,.truncation 4⟩, ⟨20568,.truncation 2⟩, ⟨21747,.neighbor⟩, ⟨22547,.truncation 2⟩, ⟨22596,.fallback⟩, ⟨30141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16775,.truncation 3⟩, ⟨16778,.neighbor⟩, ⟨16779,.truncation 3⟩, ⟨17950,.neighbor⟩, ⟨18002,.truncation 3⟩, ⟨25161,.truncation 1⟩, ⟨25544,.neighbor⟩, ⟨26344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20568,.truncation 2⟩, ⟨22547,.neighbor⟩, ⟨22597,.truncation 2⟩, ⟨30941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16740,.truncation 3⟩, ⟨18002,.neighbor⟩, ⟨25161,.truncation 1⟩, ⟨26344,.neighbor⟩, ⟨27144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20568,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25161,.truncation 1⟩, ⟨27144,.neighbor⟩, ⟨27192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21747,22597)]
  | 1, true => [(22547,22596)]
  | _, _ => []

end Stage1661

namespace Stage1662

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31741,31792)]
  | 5 => [(31741,31785)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13381,.truncation 4⟩, ⟨21735,.truncation 2⟩, ⟨22589,.fallback⟩, ⟨29337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17934,.truncation 3⟩, ⟨25536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13381,.truncation 4⟩, ⟨20556,.truncation 2⟩, ⟨21735,.neighbor⟩, ⟨22535,.truncation 2⟩, ⟨22588,.fallback⟩, ⟨30137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16767,.truncation 3⟩, ⟨17934,.neighbor⟩, ⟨17989,.truncation 3⟩, ⟨25153,.truncation 1⟩, ⟨25536,.neighbor⟩, ⟨26336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20556,.truncation 2⟩, ⟨22535,.neighbor⟩, ⟨22589,.truncation 2⟩, ⟨30937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16724,.truncation 3⟩, ⟨17989,.neighbor⟩, ⟨25153,.truncation 1⟩, ⟨26336,.neighbor⟩, ⟨27136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20556,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25153,.truncation 1⟩, ⟨27136,.neighbor⟩, ⟨27186,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21735,22589)]
  | 1, true => [(22535,22588)]
  | _, _ => []

end Stage1662

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1661.overrides,Stage1661.pieces⟩,Stage1661.quadraticRuns⟩,Stage1661.fullRuns⟩, ⟨⟨⟨Stage1662.overrides,Stage1662.pieces⟩,Stage1662.quadraticRuns⟩,Stage1662.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1662 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4597 (ordinaryHeadBands% 4597,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1660 Rebate800OrdinaryScanReads1658To1660.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1660<headSlot k) (high : headSlot k≤1662) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1661 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1662 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1661=4597 by decide +kernel] at lower
  rw [show firstHeadScore 1662=4601 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4597≤k := lower.trans starts
  have beforeEnd : k<4609 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1660 1662
    Rebate800OrdinaryScanReads1658To1660.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1660To1662

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1662To1664

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1663

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31737,31789)]
  | 5 => [(31737,31783)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13365,.truncation 4⟩, ⟨21723,.truncation 2⟩, ⟨22579,.fallback⟩, ⟨29333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17918,.truncation 3⟩, ⟨25528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13363,.truncation 4⟩, ⟨20544,.truncation 2⟩, ⟨21723,.neighbor⟩, ⟨22523,.truncation 2⟩, ⟨22579,.fallback⟩, ⟨30133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16756,.truncation 3⟩, ⟨17918,.neighbor⟩, ⟨17974,.truncation 3⟩, ⟨25145,.truncation 1⟩, ⟨25528,.neighbor⟩, ⟨26328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20544,.truncation 2⟩, ⟨22523,.neighbor⟩, ⟨22579,.truncation 2⟩, ⟨30933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16708,.truncation 3⟩, ⟨17974,.neighbor⟩, ⟨25145,.truncation 1⟩, ⟨26328,.neighbor⟩, ⟨27128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25145,.truncation 1⟩, ⟨27128,.neighbor⟩, ⟨27182,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21723,22579)]
  | 1, true => [(22523,22579)]
  | _, _ => []

end Stage1663

namespace Stage1664

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31733,31788)]
  | 5 => [(31733,31783)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13349,.truncation 4⟩, ⟨21711,.truncation 2⟩, ⟨22568,.fallback⟩, ⟨29329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17902,.truncation 3⟩, ⟨25520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13347,.truncation 4⟩, ⟨20532,.truncation 2⟩, ⟨21711,.neighbor⟩, ⟨22511,.truncation 2⟩, ⟨22567,.fallback⟩, ⟨30129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16741,.truncation 3⟩, ⟨17902,.neighbor⟩, ⟨17961,.truncation 3⟩, ⟨25137,.truncation 1⟩, ⟨25520,.neighbor⟩, ⟨26320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20532,.truncation 2⟩, ⟨22511,.neighbor⟩, ⟨22568,.truncation 2⟩, ⟨30929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16694,.truncation 3⟩, ⟨17961,.neighbor⟩, ⟨25137,.truncation 1⟩, ⟨26320,.neighbor⟩, ⟨27120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20532,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25137,.truncation 1⟩, ⟨27120,.neighbor⟩, ⟨27176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21711,22568)]
  | 1, true => [(22511,22567)]
  | _, _ => []

end Stage1664

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1663.overrides,Stage1663.pieces⟩,Stage1663.quadraticRuns⟩,Stage1663.fullRuns⟩, ⟨⟨⟨Stage1664.overrides,Stage1664.pieces⟩,Stage1664.quadraticRuns⟩,Stage1664.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1664 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4605 (ordinaryHeadBands% 4605,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1662 Rebate800OrdinaryScanReads1660To1662.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1662<headSlot k) (high : headSlot k≤1664) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1663 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1664 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1663=4605 by decide +kernel] at lower
  rw [show firstHeadScore 1664=4609 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4605≤k := lower.trans starts
  have beforeEnd : k<4617 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1662 1664
    Rebate800OrdinaryScanReads1660To1662.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1662To1664

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1664To1666

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1665

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31729,31788)]
  | 5 => [(31729,31781)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13329,.truncation 4⟩, ⟨21699,.truncation 2⟩, ⟨22560,.fallback⟩, ⟨29325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17886,.truncation 3⟩, ⟨25512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13329,.truncation 4⟩, ⟨20520,.truncation 2⟩, ⟨21699,.neighbor⟩, ⟨22499,.truncation 2⟩, ⟨22559,.fallback⟩, ⟨30125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16725,.truncation 3⟩, ⟨17886,.neighbor⟩, ⟨17949,.truncation 3⟩, ⟨25129,.truncation 1⟩, ⟨25512,.neighbor⟩, ⟨26312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20520,.truncation 2⟩, ⟨22499,.neighbor⟩, ⟨22560,.truncation 2⟩, ⟨30925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16683,.truncation 3⟩, ⟨16686,.neighbor⟩, ⟨16687,.truncation 3⟩, ⟨16688,.neighbor⟩, ⟨16689,.truncation 3⟩, ⟨17949,.neighbor⟩, ⟨25129,.truncation 1⟩, ⟨26312,.neighbor⟩, ⟨27112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20520,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25129,.truncation 1⟩, ⟨27112,.neighbor⟩, ⟨27169,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21699,22560)]
  | 1, true => [(22499,22559)]
  | _, _ => []

end Stage1665

namespace Stage1666

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31725,31785)]
  | 5 => [(31725,31778)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13312,.truncation 4⟩, ⟨21687,.truncation 2⟩, ⟨22551,.fallback⟩, ⟨29321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17870,.truncation 3⟩, ⟨25504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13310,.truncation 4⟩, ⟨20508,.truncation 2⟩, ⟨21687,.neighbor⟩, ⟨22487,.truncation 2⟩, ⟨22551,.fallback⟩, ⟨30121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16709,.truncation 3⟩, ⟨17870,.neighbor⟩, ⟨17934,.truncation 3⟩, ⟨25121,.truncation 1⟩, ⟨25504,.neighbor⟩, ⟨26304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20508,.truncation 2⟩, ⟨22487,.neighbor⟩, ⟨22551,.truncation 2⟩, ⟨30921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16664,.truncation 3⟩, ⟨16665,.neighbor⟩, ⟨16676,.truncation 3⟩, ⟨17934,.neighbor⟩, ⟨25121,.truncation 1⟩, ⟨26304,.neighbor⟩, ⟨27104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20508,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25121,.truncation 1⟩, ⟨27104,.neighbor⟩, ⟨27165,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21687,22551)]
  | 1, true => [(22487,22551)]
  | _, _ => []

end Stage1666

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1665.overrides,Stage1665.pieces⟩,Stage1665.quadraticRuns⟩,Stage1665.fullRuns⟩, ⟨⟨⟨Stage1666.overrides,Stage1666.pieces⟩,Stage1666.quadraticRuns⟩,Stage1666.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1666 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4613 (ordinaryHeadBands% 4613,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1664 Rebate800OrdinaryScanReads1662To1664.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1664<headSlot k) (high : headSlot k≤1666) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1665 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1666 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1665=4613 by decide +kernel] at lower
  rw [show firstHeadScore 1666=4617 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4613≤k := lower.trans starts
  have beforeEnd : k<4625 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1664 1666
    Rebate800OrdinaryScanReads1662To1664.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1664To1666

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1666To1668

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1667

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31721,31783)]
  | 5 => [(31721,31778)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13296,.truncation 4⟩, ⟨21675,.truncation 2⟩, ⟨22539,.fallback⟩, ⟨29317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17854,.truncation 3⟩, ⟨25496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13294,.truncation 4⟩, ⟨20496,.truncation 2⟩, ⟨21675,.neighbor⟩, ⟨22475,.truncation 2⟩, ⟨22539,.fallback⟩, ⟨30117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16697,.truncation 3⟩, ⟨16698,.neighbor⟩, ⟨16700,.truncation 3⟩, ⟨17854,.neighbor⟩, ⟨17920,.truncation 3⟩, ⟨25113,.truncation 1⟩, ⟨25496,.neighbor⟩, ⟨26296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20496,.truncation 2⟩, ⟨22475,.neighbor⟩, ⟨22539,.truncation 2⟩, ⟨30917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16646,.truncation 3⟩, ⟨16647,.neighbor⟩, ⟨16650,.truncation 3⟩, ⟨16651,.neighbor⟩, ⟨16654,.truncation 3⟩, ⟨16655,.neighbor⟩, ⟨16660,.truncation 3⟩, ⟨17920,.neighbor⟩, ⟨25113,.truncation 1⟩, ⟨26296,.neighbor⟩, ⟨27096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20496,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25113,.truncation 1⟩, ⟨27096,.neighbor⟩, ⟨27160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21675,22539)]
  | 1, true => [(22475,22539)]
  | _, _ => []

end Stage1667

namespace Stage1668

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31717,31783)]
  | 5 => [(31717,31777)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13277,.truncation 4⟩, ⟨21663,.truncation 2⟩, ⟨22531,.fallback⟩, ⟨29313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17838,.truncation 3⟩, ⟨25488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13277,.truncation 4⟩, ⟨20484,.truncation 2⟩, ⟨21663,.neighbor⟩, ⟨22463,.truncation 2⟩, ⟨22530,.fallback⟩, ⟨30113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16691,.truncation 3⟩, ⟨17838,.neighbor⟩, ⟨17908,.truncation 3⟩, ⟨25105,.truncation 1⟩, ⟨25488,.neighbor⟩, ⟨26288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20484,.truncation 2⟩, ⟨22463,.neighbor⟩, ⟨22531,.truncation 2⟩, ⟨30913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16644,.truncation 3⟩, ⟨17908,.neighbor⟩, ⟨25105,.truncation 1⟩, ⟨26288,.neighbor⟩, ⟨27088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20484,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25105,.truncation 1⟩, ⟨27088,.neighbor⟩, ⟨27152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21663,22531)]
  | 1, true => [(22463,22530)]
  | _, _ => []

end Stage1668

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1667.overrides,Stage1667.pieces⟩,Stage1667.quadraticRuns⟩,Stage1667.fullRuns⟩, ⟨⟨⟨Stage1668.overrides,Stage1668.pieces⟩,Stage1668.quadraticRuns⟩,Stage1668.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1668 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4621 (ordinaryHeadBands% 4621,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1666 Rebate800OrdinaryScanReads1664To1666.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1666<headSlot k) (high : headSlot k≤1668) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1667 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1668 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1667=4621 by decide +kernel] at lower
  rw [show firstHeadScore 1668=4625 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4621≤k := lower.trans starts
  have beforeEnd : k<4633 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1666 1668
    Rebate800OrdinaryScanReads1664To1666.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1666To1668

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1668To1670

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1669

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31713,31781)]
  | 5 => [(31713,31773)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13259,.truncation 4⟩, ⟨21651,.truncation 2⟩, ⟨22523,.fallback⟩, ⟨29309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17822,.truncation 3⟩, ⟨25480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13257,.truncation 4⟩, ⟨20472,.truncation 2⟩, ⟨21651,.neighbor⟩, ⟨22451,.truncation 2⟩, ⟨22522,.fallback⟩, ⟨30109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16677,.truncation 3⟩, ⟨17822,.neighbor⟩, ⟨17894,.truncation 3⟩, ⟨25097,.truncation 1⟩, ⟨25480,.neighbor⟩, ⟨26280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20472,.truncation 2⟩, ⟨22451,.neighbor⟩, ⟨22523,.truncation 2⟩, ⟨30909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16629,.truncation 3⟩, ⟨17894,.neighbor⟩, ⟨25097,.truncation 1⟩, ⟨26280,.neighbor⟩, ⟨27080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20472,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25097,.truncation 1⟩, ⟨27080,.neighbor⟩, ⟨27148,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21651,22523)]
  | 1, true => [(22451,22522)]
  | _, _ => []

end Stage1669

namespace Stage1670

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31709,31778)]
  | 5 => [(31709,31773)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13243,.truncation 4⟩, ⟨21639,.truncation 2⟩, ⟨22511,.fallback⟩, ⟨29305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17806,.truncation 3⟩, ⟨25472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13241,.truncation 4⟩, ⟨20460,.truncation 2⟩, ⟨21639,.neighbor⟩, ⟨22439,.truncation 2⟩, ⟨22511,.fallback⟩, ⟨30105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16661,.truncation 3⟩, ⟨17806,.neighbor⟩, ⟨17879,.truncation 3⟩, ⟨25089,.truncation 1⟩, ⟨25472,.neighbor⟩, ⟨26272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20460,.truncation 2⟩, ⟨22439,.neighbor⟩, ⟨22511,.truncation 2⟩, ⟨30905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16614,.truncation 3⟩, ⟨17879,.neighbor⟩, ⟨25089,.truncation 1⟩, ⟨26272,.neighbor⟩, ⟨27072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20460,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25089,.truncation 1⟩, ⟨27072,.neighbor⟩, ⟨27144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21639,22511)]
  | 1, true => [(22439,22511)]
  | _, _ => []

end Stage1670

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1669.overrides,Stage1669.pieces⟩,Stage1669.quadraticRuns⟩,Stage1669.fullRuns⟩, ⟨⟨⟨Stage1670.overrides,Stage1670.pieces⟩,Stage1670.quadraticRuns⟩,Stage1670.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1670 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4629 (ordinaryHeadBands% 4629,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1668 Rebate800OrdinaryScanReads1666To1668.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1668<headSlot k) (high : headSlot k≤1670) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1669 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1670 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1669=4629 by decide +kernel] at lower
  rw [show firstHeadScore 1670=4633 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4629≤k := lower.trans starts
  have beforeEnd : k<4641 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1668 1670
    Rebate800OrdinaryScanReads1666To1668.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1668To1670

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1670To1672

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1671

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31705,31778)]
  | 5 => [(31705,31773)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13225,.truncation 4⟩, ⟨21627,.truncation 2⟩, ⟨22502,.fallback⟩, ⟨29301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17790,.truncation 3⟩, ⟨25464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13225,.truncation 4⟩, ⟨20448,.truncation 2⟩, ⟨21627,.neighbor⟩, ⟨22427,.truncation 2⟩, ⟨22501,.fallback⟩, ⟨30101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16644,.truncation 3⟩, ⟨17790,.neighbor⟩, ⟨17867,.truncation 3⟩, ⟨25081,.truncation 1⟩, ⟨25464,.neighbor⟩, ⟨26264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20448,.truncation 2⟩, ⟨22427,.neighbor⟩, ⟨22502,.truncation 2⟩, ⟨30901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16599,.truncation 3⟩, ⟨16600,.neighbor⟩, ⟨16609,.truncation 3⟩, ⟨17867,.neighbor⟩, ⟨25081,.truncation 1⟩, ⟨26264,.neighbor⟩, ⟨27064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20448,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25081,.truncation 1⟩, ⟨27064,.neighbor⟩, ⟨27136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21627,22502)]
  | 1, true => [(22427,22501)]
  | _, _ => []

end Stage1671

namespace Stage1672

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31701,31777)]
  | 5 => [(31701,31769)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13206,.truncation 4⟩, ⟨21615,.truncation 2⟩, ⟨22494,.fallback⟩, ⟨29297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17774,.truncation 3⟩, ⟨25456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13205,.truncation 4⟩, ⟨20436,.truncation 2⟩, ⟨21615,.neighbor⟩, ⟨22415,.truncation 2⟩, ⟨22493,.fallback⟩, ⟨30097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16631,.truncation 3⟩, ⟨16633,.neighbor⟩, ⟨16634,.truncation 3⟩, ⟨16640,.neighbor⟩, ⟨16641,.truncation 3⟩, ⟨17774,.neighbor⟩, ⟨17854,.truncation 3⟩, ⟨25073,.truncation 1⟩, ⟨25456,.neighbor⟩, ⟨26256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20436,.truncation 2⟩, ⟨22415,.neighbor⟩, ⟨22494,.truncation 2⟩, ⟨30897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16587,.truncation 3⟩, ⟨16588,.neighbor⟩, ⟨16591,.truncation 3⟩, ⟨16592,.neighbor⟩, ⟨16594,.truncation 3⟩, ⟨17854,.neighbor⟩, ⟨25073,.truncation 1⟩, ⟨26256,.neighbor⟩, ⟨27056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20436,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25073,.truncation 1⟩, ⟨27056,.neighbor⟩, ⟨27131,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21615,22494)]
  | 1, true => [(22415,22493)]
  | _, _ => []

end Stage1672

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1671.overrides,Stage1671.pieces⟩,Stage1671.quadraticRuns⟩,Stage1671.fullRuns⟩, ⟨⟨⟨Stage1672.overrides,Stage1672.pieces⟩,Stage1672.quadraticRuns⟩,Stage1672.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1672.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4637 (ordinaryHeadBands% 4637,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1670 Rebate800OrdinaryScanReads1668To1670.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1670<headSlot k) (high : headSlot k≤1672) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1671 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1672 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1671=4637 by decide +kernel] at lower
  rw [show firstHeadScore 1672=4641 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4637≤k := lower.trans starts
  have beforeEnd : k<4649 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1670 1672
    Rebate800OrdinaryScanReads1668To1670.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1670To1672

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1640To1672

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1640 1672 Rebate800OrdinaryBoundary1640.packed Rebate800OrdinaryBoundary1672.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1640To1642.block).append Rebate800OrdinaryScanReads1642To1644.block).append Rebate800OrdinaryScanReads1644To1646.block).append Rebate800OrdinaryScanReads1646To1648.block).append Rebate800OrdinaryScanReads1648To1650.block).append Rebate800OrdinaryScanReads1650To1652.block).append Rebate800OrdinaryScanReads1652To1654.block).append Rebate800OrdinaryScanReads1654To1656.block).append Rebate800OrdinaryScanReads1656To1658.block).append Rebate800OrdinaryScanReads1658To1660.block).append Rebate800OrdinaryScanReads1660To1662.block).append Rebate800OrdinaryScanReads1662To1664.block).append Rebate800OrdinaryScanReads1664To1666.block).append Rebate800OrdinaryScanReads1666To1668.block).append Rebate800OrdinaryScanReads1668To1670.block).append Rebate800OrdinaryScanReads1670To1672.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1640To1672
