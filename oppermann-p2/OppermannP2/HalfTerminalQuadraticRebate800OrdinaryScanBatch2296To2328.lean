import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2296
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2328

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2296To2298

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2297

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11895,.truncation 2⟩, ⟨11911,.fallback⟩, ⟨26057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18586,.truncation 1⟩, ⟨18976,.neighbor⟩, ⟨19776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11895,11911)]
  | _, _ => []

end Stage2297

namespace Stage2298

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11871,.truncation 2⟩, ⟨11887,.fallback⟩, ⟨26049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18570,.truncation 1⟩, ⟨18960,.neighbor⟩, ⟨19760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11871,11887)]
  | _, _ => []

end Stage2298

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2297.overrides,Stage2297.pieces⟩,Stage2297.quadraticRuns⟩,Stage2297.fullRuns⟩, ⟨⟨⟨Stage2298.overrides,Stage2298.pieces⟩,Stage2298.quadraticRuns⟩,Stage2298.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2298 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7881 (ordinaryHeadBands% 7881,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2296 Rebate800OrdinaryBoundary2296.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2296<headSlot k) (high : headSlot k≤2298) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2297 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2298 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2297=7881 by decide +kernel] at lower
  rw [show firstHeadScore 2298=7889 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7881≤k := lower.trans starts
  have beforeEnd : k<7897 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2296 2298
    Rebate800OrdinaryBoundary2296.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2296To2298

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2298To2300

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2299

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11847,.truncation 2⟩, ⟨11863,.fallback⟩, ⟨26041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18554,.truncation 1⟩, ⟨18944,.neighbor⟩, ⟨19744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11847,11863)]
  | _, _ => []

end Stage2299

namespace Stage2300

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11823,.truncation 2⟩, ⟨11839,.fallback⟩, ⟨26033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18538,.truncation 1⟩, ⟨18928,.neighbor⟩, ⟨19728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11823,11839)]
  | _, _ => []

end Stage2300

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2299.overrides,Stage2299.pieces⟩,Stage2299.quadraticRuns⟩,Stage2299.fullRuns⟩, ⟨⟨⟨Stage2300.overrides,Stage2300.pieces⟩,Stage2300.quadraticRuns⟩,Stage2300.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2300 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7897 (ordinaryHeadBands% 7897,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2298 Rebate800OrdinaryScanReads2296To2298.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2298<headSlot k) (high : headSlot k≤2300) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2299 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2300 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2299=7897 by decide +kernel] at lower
  rw [show firstHeadScore 2300=7905 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7897≤k := lower.trans starts
  have beforeEnd : k<7913 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2298 2300
    Rebate800OrdinaryScanReads2296To2298.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2298To2300

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2300To2302

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2301

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11799,.truncation 2⟩, ⟨11815,.fallback⟩, ⟨26025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18522,.truncation 1⟩, ⟨18912,.neighbor⟩, ⟨19712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11799,11815)]
  | _, _ => []

end Stage2301

namespace Stage2302

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11775,.truncation 2⟩, ⟨11791,.fallback⟩, ⟨26017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18506,.truncation 1⟩, ⟨18896,.neighbor⟩, ⟨19696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11775,11791)]
  | _, _ => []

end Stage2302

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2301.overrides,Stage2301.pieces⟩,Stage2301.quadraticRuns⟩,Stage2301.fullRuns⟩, ⟨⟨⟨Stage2302.overrides,Stage2302.pieces⟩,Stage2302.quadraticRuns⟩,Stage2302.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2302 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7913 (ordinaryHeadBands% 7913,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2300 Rebate800OrdinaryScanReads2298To2300.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2300<headSlot k) (high : headSlot k≤2302) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2301 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2302 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2301=7913 by decide +kernel] at lower
  rw [show firstHeadScore 2302=7921 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7913≤k := lower.trans starts
  have beforeEnd : k<7929 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2300 2302
    Rebate800OrdinaryScanReads2298To2300.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2300To2302

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2302To2304

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2303

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11751,.truncation 2⟩, ⟨11767,.fallback⟩, ⟨26009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18490,.truncation 1⟩, ⟨18880,.neighbor⟩, ⟨19680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11751,11767)]
  | _, _ => []

end Stage2303

namespace Stage2304

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11727,.truncation 2⟩, ⟨11743,.fallback⟩, ⟨26001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18474,.truncation 1⟩, ⟨18864,.neighbor⟩, ⟨19664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11727,11743)]
  | _, _ => []

end Stage2304

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2303.overrides,Stage2303.pieces⟩,Stage2303.quadraticRuns⟩,Stage2303.fullRuns⟩, ⟨⟨⟨Stage2304.overrides,Stage2304.pieces⟩,Stage2304.quadraticRuns⟩,Stage2304.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2304 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7929 (ordinaryHeadBands% 7929,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2302 Rebate800OrdinaryScanReads2300To2302.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2302<headSlot k) (high : headSlot k≤2304) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2303 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2304 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2303=7929 by decide +kernel] at lower
  rw [show firstHeadScore 2304=7937 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7929≤k := lower.trans starts
  have beforeEnd : k<7945 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2302 2304
    Rebate800OrdinaryScanReads2300To2302.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2302To2304

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2304To2306

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2305

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11703,.truncation 2⟩, ⟨11719,.fallback⟩, ⟨25993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18458,.truncation 1⟩, ⟨18848,.neighbor⟩, ⟨19648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11703,11719)]
  | _, _ => []

end Stage2305

namespace Stage2306

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11679,.truncation 2⟩, ⟨11695,.fallback⟩, ⟨25985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18442,.truncation 1⟩, ⟨18832,.neighbor⟩, ⟨19632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11679,11695)]
  | _, _ => []

end Stage2306

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2305.overrides,Stage2305.pieces⟩,Stage2305.quadraticRuns⟩,Stage2305.fullRuns⟩, ⟨⟨⟨Stage2306.overrides,Stage2306.pieces⟩,Stage2306.quadraticRuns⟩,Stage2306.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2306 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7945 (ordinaryHeadBands% 7945,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2304 Rebate800OrdinaryScanReads2302To2304.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2304<headSlot k) (high : headSlot k≤2306) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2305 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2306 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2305=7945 by decide +kernel] at lower
  rw [show firstHeadScore 2306=7953 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7945≤k := lower.trans starts
  have beforeEnd : k<7961 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2304 2306
    Rebate800OrdinaryScanReads2302To2304.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2304To2306

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2306To2308

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2307

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11655,.truncation 2⟩, ⟨11671,.fallback⟩, ⟨25977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18426,.truncation 1⟩, ⟨18816,.neighbor⟩, ⟨19616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11655,11671)]
  | _, _ => []

end Stage2307

namespace Stage2308

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11631,.truncation 2⟩, ⟨11647,.fallback⟩, ⟨25969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18410,.truncation 1⟩, ⟨18800,.neighbor⟩, ⟨19600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11631,11647)]
  | _, _ => []

end Stage2308

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2307.overrides,Stage2307.pieces⟩,Stage2307.quadraticRuns⟩,Stage2307.fullRuns⟩, ⟨⟨⟨Stage2308.overrides,Stage2308.pieces⟩,Stage2308.quadraticRuns⟩,Stage2308.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2308 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7961 (ordinaryHeadBands% 7961,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2306 Rebate800OrdinaryScanReads2304To2306.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2306<headSlot k) (high : headSlot k≤2308) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2307 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2308 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2307=7961 by decide +kernel] at lower
  rw [show firstHeadScore 2308=7969 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7961≤k := lower.trans starts
  have beforeEnd : k<7977 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2306 2308
    Rebate800OrdinaryScanReads2304To2306.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2306To2308

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2308To2310

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2309

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11607,.truncation 2⟩, ⟨11623,.fallback⟩, ⟨25961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18394,.truncation 1⟩, ⟨18784,.neighbor⟩, ⟨19584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11607,11623)]
  | _, _ => []

end Stage2309

namespace Stage2310

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11583,.truncation 2⟩, ⟨11599,.fallback⟩, ⟨25953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18378,.truncation 1⟩, ⟨18768,.neighbor⟩, ⟨19568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11583,11599)]
  | _, _ => []

end Stage2310

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2309.overrides,Stage2309.pieces⟩,Stage2309.quadraticRuns⟩,Stage2309.fullRuns⟩, ⟨⟨⟨Stage2310.overrides,Stage2310.pieces⟩,Stage2310.quadraticRuns⟩,Stage2310.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2310 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7977 (ordinaryHeadBands% 7977,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2308 Rebate800OrdinaryScanReads2306To2308.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2308<headSlot k) (high : headSlot k≤2310) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2309 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2310 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2309=7977 by decide +kernel] at lower
  rw [show firstHeadScore 2310=7985 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7977≤k := lower.trans starts
  have beforeEnd : k<7993 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2308 2310
    Rebate800OrdinaryScanReads2306To2308.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2308To2310

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2310To2312

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2311

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11559,.truncation 2⟩, ⟨11575,.fallback⟩, ⟨25945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18362,.truncation 1⟩, ⟨18752,.neighbor⟩, ⟨19552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11559,11575)]
  | _, _ => []

end Stage2311

namespace Stage2312

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11535,.truncation 2⟩, ⟨11551,.fallback⟩, ⟨25937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18346,.truncation 1⟩, ⟨18736,.neighbor⟩, ⟨19536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11535,11551)]
  | _, _ => []

end Stage2312

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2311.overrides,Stage2311.pieces⟩,Stage2311.quadraticRuns⟩,Stage2311.fullRuns⟩, ⟨⟨⟨Stage2312.overrides,Stage2312.pieces⟩,Stage2312.quadraticRuns⟩,Stage2312.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2312 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7993 (ordinaryHeadBands% 7993,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2310 Rebate800OrdinaryScanReads2308To2310.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2310<headSlot k) (high : headSlot k≤2312) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2311 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2312 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2311=7993 by decide +kernel] at lower
  rw [show firstHeadScore 2312=8001 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7993≤k := lower.trans starts
  have beforeEnd : k<8009 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2310 2312
    Rebate800OrdinaryScanReads2308To2310.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2310To2312

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2312To2314

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2313

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11511,.truncation 2⟩, ⟨11527,.fallback⟩, ⟨25929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18330,.truncation 1⟩, ⟨18720,.neighbor⟩, ⟨19520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11511,11527)]
  | _, _ => []

end Stage2313

namespace Stage2314

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11487,.truncation 2⟩, ⟨11503,.fallback⟩, ⟨25921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18314,.truncation 1⟩, ⟨18704,.neighbor⟩, ⟨19504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11487,11503)]
  | _, _ => []

end Stage2314

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2313.overrides,Stage2313.pieces⟩,Stage2313.quadraticRuns⟩,Stage2313.fullRuns⟩, ⟨⟨⟨Stage2314.overrides,Stage2314.pieces⟩,Stage2314.quadraticRuns⟩,Stage2314.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2314 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8009 (ordinaryHeadBands% 8009,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2312 Rebate800OrdinaryScanReads2310To2312.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2312<headSlot k) (high : headSlot k≤2314) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2313 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2314 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2313=8009 by decide +kernel] at lower
  rw [show firstHeadScore 2314=8017 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8009≤k := lower.trans starts
  have beforeEnd : k<8025 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2312 2314
    Rebate800OrdinaryScanReads2310To2312.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2312To2314

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2314To2316

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2315

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11463,.truncation 2⟩, ⟨11479,.fallback⟩, ⟨25913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18298,.truncation 1⟩, ⟨18688,.neighbor⟩, ⟨19488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11463,11479)]
  | _, _ => []

end Stage2315

namespace Stage2316

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11439,.truncation 2⟩, ⟨11455,.fallback⟩, ⟨25905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18282,.truncation 1⟩, ⟨18672,.neighbor⟩, ⟨19472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11439,11455)]
  | _, _ => []

end Stage2316

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2315.overrides,Stage2315.pieces⟩,Stage2315.quadraticRuns⟩,Stage2315.fullRuns⟩, ⟨⟨⟨Stage2316.overrides,Stage2316.pieces⟩,Stage2316.quadraticRuns⟩,Stage2316.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2316 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8025 (ordinaryHeadBands% 8025,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2314 Rebate800OrdinaryScanReads2312To2314.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2314<headSlot k) (high : headSlot k≤2316) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2315 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2316 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2315=8025 by decide +kernel] at lower
  rw [show firstHeadScore 2316=8033 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8025≤k := lower.trans starts
  have beforeEnd : k<8041 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2314 2316
    Rebate800OrdinaryScanReads2312To2314.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2314To2316

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2316To2318

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2317

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11415,.truncation 2⟩, ⟨11431,.fallback⟩, ⟨25897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18266,.truncation 1⟩, ⟨18656,.neighbor⟩, ⟨19456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11415,11431)]
  | _, _ => []

end Stage2317

namespace Stage2318

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11391,.truncation 2⟩, ⟨11407,.fallback⟩, ⟨25889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18250,.truncation 1⟩, ⟨18640,.neighbor⟩, ⟨19440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11391,11407)]
  | _, _ => []

end Stage2318

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2317.overrides,Stage2317.pieces⟩,Stage2317.quadraticRuns⟩,Stage2317.fullRuns⟩, ⟨⟨⟨Stage2318.overrides,Stage2318.pieces⟩,Stage2318.quadraticRuns⟩,Stage2318.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2318 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8041 (ordinaryHeadBands% 8041,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2316 Rebate800OrdinaryScanReads2314To2316.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2316<headSlot k) (high : headSlot k≤2318) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2317 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2318 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2317=8041 by decide +kernel] at lower
  rw [show firstHeadScore 2318=8049 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8041≤k := lower.trans starts
  have beforeEnd : k<8057 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2316 2318
    Rebate800OrdinaryScanReads2314To2316.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2316To2318

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2318To2320

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2319

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11367,.truncation 2⟩, ⟨11383,.fallback⟩, ⟨25881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18234,.truncation 1⟩, ⟨18624,.neighbor⟩, ⟨19424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11367,11383)]
  | _, _ => []

end Stage2319

namespace Stage2320

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11343,.truncation 2⟩, ⟨11359,.fallback⟩, ⟨25873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18218,.truncation 1⟩, ⟨18608,.neighbor⟩, ⟨19408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11343,11359)]
  | _, _ => []

end Stage2320

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2319.overrides,Stage2319.pieces⟩,Stage2319.quadraticRuns⟩,Stage2319.fullRuns⟩, ⟨⟨⟨Stage2320.overrides,Stage2320.pieces⟩,Stage2320.quadraticRuns⟩,Stage2320.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2320 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8057 (ordinaryHeadBands% 8057,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2318 Rebate800OrdinaryScanReads2316To2318.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2318<headSlot k) (high : headSlot k≤2320) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2319 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2320 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2319=8057 by decide +kernel] at lower
  rw [show firstHeadScore 2320=8065 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8057≤k := lower.trans starts
  have beforeEnd : k<8073 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2318 2320
    Rebate800OrdinaryScanReads2316To2318.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2318To2320

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2320To2322

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2321

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11319,.truncation 2⟩, ⟨11335,.fallback⟩, ⟨25865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18202,.truncation 1⟩, ⟨18592,.neighbor⟩, ⟨19392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11319,11335)]
  | _, _ => []

end Stage2321

namespace Stage2322

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11295,.truncation 2⟩, ⟨11311,.fallback⟩, ⟨25857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18186,.truncation 1⟩, ⟨18576,.neighbor⟩, ⟨19376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11295,11311)]
  | _, _ => []

end Stage2322

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2321.overrides,Stage2321.pieces⟩,Stage2321.quadraticRuns⟩,Stage2321.fullRuns⟩, ⟨⟨⟨Stage2322.overrides,Stage2322.pieces⟩,Stage2322.quadraticRuns⟩,Stage2322.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2322 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8073 (ordinaryHeadBands% 8073,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2320 Rebate800OrdinaryScanReads2318To2320.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2320<headSlot k) (high : headSlot k≤2322) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2321 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2322 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2321=8073 by decide +kernel] at lower
  rw [show firstHeadScore 2322=8081 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8073≤k := lower.trans starts
  have beforeEnd : k<8089 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2320 2322
    Rebate800OrdinaryScanReads2318To2320.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2320To2322

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2322To2324

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2323

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11271,.truncation 2⟩, ⟨11287,.fallback⟩, ⟨25849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18170,.truncation 1⟩, ⟨18560,.neighbor⟩, ⟨19360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11271,11287)]
  | _, _ => []

end Stage2323

namespace Stage2324

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11247,.truncation 2⟩, ⟨11263,.fallback⟩, ⟨25841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18154,.truncation 1⟩, ⟨18544,.neighbor⟩, ⟨19344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11247,11263)]
  | _, _ => []

end Stage2324

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2323.overrides,Stage2323.pieces⟩,Stage2323.quadraticRuns⟩,Stage2323.fullRuns⟩, ⟨⟨⟨Stage2324.overrides,Stage2324.pieces⟩,Stage2324.quadraticRuns⟩,Stage2324.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2324 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8089 (ordinaryHeadBands% 8089,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2322 Rebate800OrdinaryScanReads2320To2322.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2322<headSlot k) (high : headSlot k≤2324) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2323 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2324 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2323=8089 by decide +kernel] at lower
  rw [show firstHeadScore 2324=8097 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8089≤k := lower.trans starts
  have beforeEnd : k<8105 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2322 2324
    Rebate800OrdinaryScanReads2320To2322.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2322To2324

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2324To2326

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2325

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11223,.truncation 2⟩, ⟨11239,.fallback⟩, ⟨25833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18138,.truncation 1⟩, ⟨18528,.neighbor⟩, ⟨19328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11223,11239)]
  | _, _ => []

end Stage2325

namespace Stage2326

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11199,.truncation 2⟩, ⟨11215,.fallback⟩, ⟨25825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18122,.truncation 1⟩, ⟨18512,.neighbor⟩, ⟨19312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11199,11215)]
  | _, _ => []

end Stage2326

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2325.overrides,Stage2325.pieces⟩,Stage2325.quadraticRuns⟩,Stage2325.fullRuns⟩, ⟨⟨⟨Stage2326.overrides,Stage2326.pieces⟩,Stage2326.quadraticRuns⟩,Stage2326.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2326 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8105 (ordinaryHeadBands% 8105,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2324 Rebate800OrdinaryScanReads2322To2324.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2324<headSlot k) (high : headSlot k≤2326) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2325 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2326 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2325=8105 by decide +kernel] at lower
  rw [show firstHeadScore 2326=8113 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8105≤k := lower.trans starts
  have beforeEnd : k<8121 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2324 2326
    Rebate800OrdinaryScanReads2322To2324.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2324To2326

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2326To2328

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2327

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11175,.truncation 2⟩, ⟨11191,.fallback⟩, ⟨25817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18105,.truncation 1⟩, ⟨18496,.neighbor⟩, ⟨19296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11175,11191)]
  | _, _ => []

end Stage2327

namespace Stage2328

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11151,.truncation 2⟩, ⟨11167,.fallback⟩, ⟨25809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18089,.truncation 1⟩, ⟨18480,.neighbor⟩, ⟨19280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11151,11167)]
  | _, _ => []

end Stage2328

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2327.overrides,Stage2327.pieces⟩,Stage2327.quadraticRuns⟩,Stage2327.fullRuns⟩, ⟨⟨⟨Stage2328.overrides,Stage2328.pieces⟩,Stage2328.quadraticRuns⟩,Stage2328.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2328.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8121 (ordinaryHeadBands% 8121,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2326 Rebate800OrdinaryScanReads2324To2326.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2326<headSlot k) (high : headSlot k≤2328) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2327 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2328 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2327=8121 by decide +kernel] at lower
  rw [show firstHeadScore 2328=8129 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8121≤k := lower.trans starts
  have beforeEnd : k<8137 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2326 2328
    Rebate800OrdinaryScanReads2324To2326.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2326To2328

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2296To2328

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2296 2328 Rebate800OrdinaryBoundary2296.packed Rebate800OrdinaryBoundary2328.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads2296To2298.block).append Rebate800OrdinaryScanReads2298To2300.block).append Rebate800OrdinaryScanReads2300To2302.block).append Rebate800OrdinaryScanReads2302To2304.block).append Rebate800OrdinaryScanReads2304To2306.block).append Rebate800OrdinaryScanReads2306To2308.block).append Rebate800OrdinaryScanReads2308To2310.block).append Rebate800OrdinaryScanReads2310To2312.block).append Rebate800OrdinaryScanReads2312To2314.block).append Rebate800OrdinaryScanReads2314To2316.block).append Rebate800OrdinaryScanReads2316To2318.block).append Rebate800OrdinaryScanReads2318To2320.block).append Rebate800OrdinaryScanReads2320To2322.block).append Rebate800OrdinaryScanReads2322To2324.block).append Rebate800OrdinaryScanReads2324To2326.block).append Rebate800OrdinaryScanReads2326To2328.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2296To2328
