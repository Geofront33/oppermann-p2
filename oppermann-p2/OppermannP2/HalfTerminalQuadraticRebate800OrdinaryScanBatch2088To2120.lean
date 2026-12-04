import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2088
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2120

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2088To2089

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2089

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16611,.truncation 2⟩, ⟨17419,.fallback⟩, ⟨27629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11102,.truncation 3⟩, ⟨22120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15430,.truncation 2⟩, ⟨16611,.neighbor⟩, ⟨17411,.truncation 2⟩, ⟨17419,.fallback⟩, ⟨28429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21735,.truncation 1⟩, ⟨22120,.neighbor⟩, ⟨22920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21735,.truncation 1⟩, ⟨22920,.neighbor⟩, ⟨23720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16611,17419)]
  | 1, true => [(17411,17419)]
  | _, _ => []

end Stage2089

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2089.overrides,Stage2089.pieces⟩,Stage2089.quadraticRuns⟩,Stage2089.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2089 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6309 (ordinaryHeadBands% 6309,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2088 Rebate800OrdinaryBoundary2088.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2088<headSlot k) (high : headSlot k≤2089) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2089 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2089 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2089=6309 by decide +kernel] at lower
  rw [show firstHeadScore 2089=6309 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6309≤k := lower.trans starts
  have beforeEnd : k<6317 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2088 2089
    Rebate800OrdinaryBoundary2088.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2088To2089

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2089To2090

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2090

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16599,.truncation 2⟩, ⟨17407,.fallback⟩, ⟨27625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11086,.truncation 3⟩, ⟨22112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15418,.truncation 2⟩, ⟨16599,.neighbor⟩, ⟨17399,.truncation 2⟩, ⟨17407,.fallback⟩, ⟨28425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21727,.truncation 1⟩, ⟨22112,.neighbor⟩, ⟨22912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21727,.truncation 1⟩, ⟨22912,.neighbor⟩, ⟨23712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16599,17407)]
  | 1, true => [(17399,17407)]
  | _, _ => []

end Stage2090

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2090.overrides,Stage2090.pieces⟩,Stage2090.quadraticRuns⟩,Stage2090.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2090 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6313 (ordinaryHeadBands% 6313,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2089 Rebate800OrdinaryScanReads2088To2089.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2089<headSlot k) (high : headSlot k≤2090) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2090 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2090 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2090=6313 by decide +kernel] at lower
  rw [show firstHeadScore 2090=6313 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6313≤k := lower.trans starts
  have beforeEnd : k<6321 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2089 2090
    Rebate800OrdinaryScanReads2088To2089.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2089To2090

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2090To2091

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2091

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16587,.truncation 2⟩, ⟨17395,.fallback⟩, ⟨27621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11070,.truncation 3⟩, ⟨22104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15406,.truncation 2⟩, ⟨16587,.neighbor⟩, ⟨17387,.truncation 2⟩, ⟨17395,.fallback⟩, ⟨28421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21719,.truncation 1⟩, ⟨22104,.neighbor⟩, ⟨22904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21719,.truncation 1⟩, ⟨22904,.neighbor⟩, ⟨23704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16587,17395)]
  | 1, true => [(17387,17395)]
  | _, _ => []

end Stage2091

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2091.overrides,Stage2091.pieces⟩,Stage2091.quadraticRuns⟩,Stage2091.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2091 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6317 (ordinaryHeadBands% 6317,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2090 Rebate800OrdinaryScanReads2089To2090.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2090<headSlot k) (high : headSlot k≤2091) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2091 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2091 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2091=6317 by decide +kernel] at lower
  rw [show firstHeadScore 2091=6317 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6317≤k := lower.trans starts
  have beforeEnd : k<6325 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2090 2091
    Rebate800OrdinaryScanReads2089To2090.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2090To2091

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2091To2092

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2092

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16575,.truncation 2⟩, ⟨17383,.fallback⟩, ⟨27617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11054,.truncation 3⟩, ⟨22096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15394,.truncation 2⟩, ⟨16575,.neighbor⟩, ⟨17375,.truncation 2⟩, ⟨17383,.fallback⟩, ⟨28417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21711,.truncation 1⟩, ⟨22096,.neighbor⟩, ⟨22896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21711,.truncation 1⟩, ⟨22896,.neighbor⟩, ⟨23696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16575,17383)]
  | 1, true => [(17375,17383)]
  | _, _ => []

end Stage2092

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2092.overrides,Stage2092.pieces⟩,Stage2092.quadraticRuns⟩,Stage2092.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2092 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6321 (ordinaryHeadBands% 6321,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2091 Rebate800OrdinaryScanReads2090To2091.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2091<headSlot k) (high : headSlot k≤2092) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2092 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2092 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2092=6321 by decide +kernel] at lower
  rw [show firstHeadScore 2092=6321 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6321≤k := lower.trans starts
  have beforeEnd : k<6329 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2091 2092
    Rebate800OrdinaryScanReads2090To2091.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2091To2092

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2092To2093

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2093

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16563,.truncation 2⟩, ⟨17371,.fallback⟩, ⟨27613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11038,.truncation 3⟩, ⟨22088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15382,.truncation 2⟩, ⟨16563,.neighbor⟩, ⟨17363,.truncation 2⟩, ⟨17371,.fallback⟩, ⟨28413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21703,.truncation 1⟩, ⟨22088,.neighbor⟩, ⟨22888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21703,.truncation 1⟩, ⟨22888,.neighbor⟩, ⟨23688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16563,17371)]
  | 1, true => [(17363,17371)]
  | _, _ => []

end Stage2093

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2093.overrides,Stage2093.pieces⟩,Stage2093.quadraticRuns⟩,Stage2093.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2093 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6325 (ordinaryHeadBands% 6325,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2092 Rebate800OrdinaryScanReads2091To2092.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2092<headSlot k) (high : headSlot k≤2093) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2093 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2093 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2093=6325 by decide +kernel] at lower
  rw [show firstHeadScore 2093=6325 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6325≤k := lower.trans starts
  have beforeEnd : k<6333 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2092 2093
    Rebate800OrdinaryScanReads2091To2092.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2092To2093

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2093To2094

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2094

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16551,.truncation 2⟩, ⟨17359,.fallback⟩, ⟨27609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11022,.truncation 3⟩, ⟨22080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15370,.truncation 2⟩, ⟨16551,.neighbor⟩, ⟨17351,.truncation 2⟩, ⟨17359,.fallback⟩, ⟨28409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21695,.truncation 1⟩, ⟨22080,.neighbor⟩, ⟨22880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21695,.truncation 1⟩, ⟨22880,.neighbor⟩, ⟨23680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16551,17359)]
  | 1, true => [(17351,17359)]
  | _, _ => []

end Stage2094

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2094.overrides,Stage2094.pieces⟩,Stage2094.quadraticRuns⟩,Stage2094.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2094 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6329 (ordinaryHeadBands% 6329,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2093 Rebate800OrdinaryScanReads2092To2093.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2093<headSlot k) (high : headSlot k≤2094) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2094 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2094 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2094=6329 by decide +kernel] at lower
  rw [show firstHeadScore 2094=6329 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6329≤k := lower.trans starts
  have beforeEnd : k<6337 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2093 2094
    Rebate800OrdinaryScanReads2092To2093.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2093To2094

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2094To2095

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2095

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16539,.truncation 2⟩, ⟨17347,.fallback⟩, ⟨27605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11006,.truncation 3⟩, ⟨22072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15358,.truncation 2⟩, ⟨16539,.neighbor⟩, ⟨17339,.truncation 2⟩, ⟨17347,.fallback⟩, ⟨28405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21687,.truncation 1⟩, ⟨22072,.neighbor⟩, ⟨22872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21687,.truncation 1⟩, ⟨22872,.neighbor⟩, ⟨23672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16539,17347)]
  | 1, true => [(17339,17347)]
  | _, _ => []

end Stage2095

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2095.overrides,Stage2095.pieces⟩,Stage2095.quadraticRuns⟩,Stage2095.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2095 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6333 (ordinaryHeadBands% 6333,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2094 Rebate800OrdinaryScanReads2093To2094.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2094<headSlot k) (high : headSlot k≤2095) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2095 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2095 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2095=6333 by decide +kernel] at lower
  rw [show firstHeadScore 2095=6333 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6333≤k := lower.trans starts
  have beforeEnd : k<6341 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2094 2095
    Rebate800OrdinaryScanReads2093To2094.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2094To2095

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2095To2096

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2096

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16527,.truncation 2⟩, ⟨17335,.fallback⟩, ⟨27601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10990,.truncation 3⟩, ⟨22064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15346,.truncation 2⟩, ⟨16527,.neighbor⟩, ⟨17327,.truncation 2⟩, ⟨17335,.fallback⟩, ⟨28401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21679,.truncation 1⟩, ⟨22064,.neighbor⟩, ⟨22864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21679,.truncation 1⟩, ⟨22864,.neighbor⟩, ⟨23664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16527,17335)]
  | 1, true => [(17327,17335)]
  | _, _ => []

end Stage2096

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2096.overrides,Stage2096.pieces⟩,Stage2096.quadraticRuns⟩,Stage2096.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2096 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6337 (ordinaryHeadBands% 6337,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2095 Rebate800OrdinaryScanReads2094To2095.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2095<headSlot k) (high : headSlot k≤2096) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2096 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2096 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2096=6337 by decide +kernel] at lower
  rw [show firstHeadScore 2096=6337 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6337≤k := lower.trans starts
  have beforeEnd : k<6345 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2095 2096
    Rebate800OrdinaryScanReads2094To2095.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2095To2096

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2096To2097

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2097

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16515,.truncation 2⟩, ⟨17323,.fallback⟩, ⟨27597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10974,.truncation 3⟩, ⟨22056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15334,.truncation 2⟩, ⟨16515,.neighbor⟩, ⟨17315,.truncation 2⟩, ⟨17323,.fallback⟩, ⟨28397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21671,.truncation 1⟩, ⟨22056,.neighbor⟩, ⟨22856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21671,.truncation 1⟩, ⟨22856,.neighbor⟩, ⟨23656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16515,17323)]
  | 1, true => [(17315,17323)]
  | _, _ => []

end Stage2097

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2097.overrides,Stage2097.pieces⟩,Stage2097.quadraticRuns⟩,Stage2097.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2097 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6341 (ordinaryHeadBands% 6341,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2096 Rebate800OrdinaryScanReads2095To2096.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2096<headSlot k) (high : headSlot k≤2097) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2097 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2097 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2097=6341 by decide +kernel] at lower
  rw [show firstHeadScore 2097=6341 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6341≤k := lower.trans starts
  have beforeEnd : k<6349 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2096 2097
    Rebate800OrdinaryScanReads2095To2096.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2096To2097

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2097To2098

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2098

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16503,.truncation 2⟩, ⟨17311,.fallback⟩, ⟨27593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10958,.truncation 3⟩, ⟨22048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15322,.truncation 2⟩, ⟨16503,.neighbor⟩, ⟨17303,.truncation 2⟩, ⟨17311,.fallback⟩, ⟨28393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21663,.truncation 1⟩, ⟨22048,.neighbor⟩, ⟨22848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21663,.truncation 1⟩, ⟨22848,.neighbor⟩, ⟨23648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16503,17311)]
  | 1, true => [(17303,17311)]
  | _, _ => []

end Stage2098

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2098.overrides,Stage2098.pieces⟩,Stage2098.quadraticRuns⟩,Stage2098.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2098 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6345 (ordinaryHeadBands% 6345,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2097 Rebate800OrdinaryScanReads2096To2097.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2097<headSlot k) (high : headSlot k≤2098) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2098 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2098 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2098=6345 by decide +kernel] at lower
  rw [show firstHeadScore 2098=6345 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6345≤k := lower.trans starts
  have beforeEnd : k<6353 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2097 2098
    Rebate800OrdinaryScanReads2096To2097.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2097To2098

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2098To2099

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2099

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16491,.truncation 2⟩, ⟨17299,.fallback⟩, ⟨27589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10942,.truncation 3⟩, ⟨22040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15310,.truncation 2⟩, ⟨16491,.neighbor⟩, ⟨17291,.truncation 2⟩, ⟨17299,.fallback⟩, ⟨28389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21655,.truncation 1⟩, ⟨22040,.neighbor⟩, ⟨22840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21655,.truncation 1⟩, ⟨22840,.neighbor⟩, ⟨23640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16491,17299)]
  | 1, true => [(17291,17299)]
  | _, _ => []

end Stage2099

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2099.overrides,Stage2099.pieces⟩,Stage2099.quadraticRuns⟩,Stage2099.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2099 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6349 (ordinaryHeadBands% 6349,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2098 Rebate800OrdinaryScanReads2097To2098.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2098<headSlot k) (high : headSlot k≤2099) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2099 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2099 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2099=6349 by decide +kernel] at lower
  rw [show firstHeadScore 2099=6349 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6349≤k := lower.trans starts
  have beforeEnd : k<6357 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2098 2099
    Rebate800OrdinaryScanReads2097To2098.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2098To2099

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2099To2100

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2100

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16479,.truncation 2⟩, ⟨17287,.fallback⟩, ⟨27585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10926,.truncation 3⟩, ⟨22032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15298,.truncation 2⟩, ⟨16479,.neighbor⟩, ⟨17279,.truncation 2⟩, ⟨17287,.fallback⟩, ⟨28385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21647,.truncation 1⟩, ⟨22032,.neighbor⟩, ⟨22832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21647,.truncation 1⟩, ⟨22832,.neighbor⟩, ⟨23632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16479,17287)]
  | 1, true => [(17279,17287)]
  | _, _ => []

end Stage2100

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2100.overrides,Stage2100.pieces⟩,Stage2100.quadraticRuns⟩,Stage2100.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2100 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6353 (ordinaryHeadBands% 6353,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2099 Rebate800OrdinaryScanReads2098To2099.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2099<headSlot k) (high : headSlot k≤2100) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2100 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2100 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2100=6353 by decide +kernel] at lower
  rw [show firstHeadScore 2100=6353 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6353≤k := lower.trans starts
  have beforeEnd : k<6361 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2099 2100
    Rebate800OrdinaryScanReads2098To2099.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2099To2100

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2100To2101

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2101

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16467,.truncation 2⟩, ⟨17275,.fallback⟩, ⟨27581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10910,.truncation 3⟩, ⟨22024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15286,.truncation 2⟩, ⟨16467,.neighbor⟩, ⟨17267,.truncation 2⟩, ⟨17275,.fallback⟩, ⟨28381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21639,.truncation 1⟩, ⟨22024,.neighbor⟩, ⟨22824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21639,.truncation 1⟩, ⟨22824,.neighbor⟩, ⟨23624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16467,17275)]
  | 1, true => [(17267,17275)]
  | _, _ => []

end Stage2101

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2101.overrides,Stage2101.pieces⟩,Stage2101.quadraticRuns⟩,Stage2101.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2101 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6357 (ordinaryHeadBands% 6357,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2100 Rebate800OrdinaryScanReads2099To2100.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2100<headSlot k) (high : headSlot k≤2101) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2101 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2101 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2101=6357 by decide +kernel] at lower
  rw [show firstHeadScore 2101=6357 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6357≤k := lower.trans starts
  have beforeEnd : k<6365 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2100 2101
    Rebate800OrdinaryScanReads2099To2100.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2100To2101

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2101To2102

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2102

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16455,.truncation 2⟩, ⟨17263,.fallback⟩, ⟨27577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10894,.truncation 3⟩, ⟨22016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15274,.truncation 2⟩, ⟨16455,.neighbor⟩, ⟨17255,.truncation 2⟩, ⟨17263,.fallback⟩, ⟨28377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21631,.truncation 1⟩, ⟨22016,.neighbor⟩, ⟨22816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21631,.truncation 1⟩, ⟨22816,.neighbor⟩, ⟨23616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16455,17263)]
  | 1, true => [(17255,17263)]
  | _, _ => []

end Stage2102

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2102.overrides,Stage2102.pieces⟩,Stage2102.quadraticRuns⟩,Stage2102.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2102 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6361 (ordinaryHeadBands% 6361,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2101 Rebate800OrdinaryScanReads2100To2101.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2101<headSlot k) (high : headSlot k≤2102) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2102 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2102 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2102=6361 by decide +kernel] at lower
  rw [show firstHeadScore 2102=6361 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6361≤k := lower.trans starts
  have beforeEnd : k<6369 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2101 2102
    Rebate800OrdinaryScanReads2100To2101.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2101To2102

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2102To2103

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2103

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16443,.truncation 2⟩, ⟨17251,.fallback⟩, ⟨27573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10878,.truncation 3⟩, ⟨22008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15262,.truncation 2⟩, ⟨16443,.neighbor⟩, ⟨17243,.truncation 2⟩, ⟨17251,.fallback⟩, ⟨28373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21623,.truncation 1⟩, ⟨22008,.neighbor⟩, ⟨22808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21623,.truncation 1⟩, ⟨22808,.neighbor⟩, ⟨23608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16443,17251)]
  | 1, true => [(17243,17251)]
  | _, _ => []

end Stage2103

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2103.overrides,Stage2103.pieces⟩,Stage2103.quadraticRuns⟩,Stage2103.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2103 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6365 (ordinaryHeadBands% 6365,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2102 Rebate800OrdinaryScanReads2101To2102.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2102<headSlot k) (high : headSlot k≤2103) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2103 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2103 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2103=6365 by decide +kernel] at lower
  rw [show firstHeadScore 2103=6365 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6365≤k := lower.trans starts
  have beforeEnd : k<6373 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2102 2103
    Rebate800OrdinaryScanReads2101To2102.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2102To2103

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2103To2104

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2104

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16431,.truncation 2⟩, ⟨17239,.fallback⟩, ⟨27569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10862,.truncation 3⟩, ⟨22000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15250,.truncation 2⟩, ⟨16431,.neighbor⟩, ⟨17231,.truncation 2⟩, ⟨17239,.fallback⟩, ⟨28369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21615,.truncation 1⟩, ⟨22000,.neighbor⟩, ⟨22800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21615,.truncation 1⟩, ⟨22800,.neighbor⟩, ⟨23600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16431,17239)]
  | 1, true => [(17231,17239)]
  | _, _ => []

end Stage2104

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2104.overrides,Stage2104.pieces⟩,Stage2104.quadraticRuns⟩,Stage2104.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2104 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6369 (ordinaryHeadBands% 6369,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2103 Rebate800OrdinaryScanReads2102To2103.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2103<headSlot k) (high : headSlot k≤2104) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2104 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2104 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2104=6369 by decide +kernel] at lower
  rw [show firstHeadScore 2104=6369 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6369≤k := lower.trans starts
  have beforeEnd : k<6377 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2103 2104
    Rebate800OrdinaryScanReads2102To2103.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2103To2104

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2104To2105

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2105

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16419,.truncation 2⟩, ⟨17227,.fallback⟩, ⟨27565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10846,.truncation 3⟩, ⟨21992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15238,.truncation 2⟩, ⟨16419,.neighbor⟩, ⟨17219,.truncation 2⟩, ⟨17227,.fallback⟩, ⟨28365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21607,.truncation 1⟩, ⟨21992,.neighbor⟩, ⟨22792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21607,.truncation 1⟩, ⟨22792,.neighbor⟩, ⟨23592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16419,17227)]
  | 1, true => [(17219,17227)]
  | _, _ => []

end Stage2105

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2105.overrides,Stage2105.pieces⟩,Stage2105.quadraticRuns⟩,Stage2105.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2105 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6373 (ordinaryHeadBands% 6373,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2104 Rebate800OrdinaryScanReads2103To2104.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2104<headSlot k) (high : headSlot k≤2105) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2105 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2105 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2105=6373 by decide +kernel] at lower
  rw [show firstHeadScore 2105=6373 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6373≤k := lower.trans starts
  have beforeEnd : k<6381 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2104 2105
    Rebate800OrdinaryScanReads2103To2104.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2104To2105

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2105To2106

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2106

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16407,.truncation 2⟩, ⟨17215,.fallback⟩, ⟨27561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10830,.truncation 3⟩, ⟨21984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15226,.truncation 2⟩, ⟨16407,.neighbor⟩, ⟨17207,.truncation 2⟩, ⟨17215,.fallback⟩, ⟨28361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21599,.truncation 1⟩, ⟨21984,.neighbor⟩, ⟨22784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21599,.truncation 1⟩, ⟨22784,.neighbor⟩, ⟨23584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16407,17215)]
  | 1, true => [(17207,17215)]
  | _, _ => []

end Stage2106

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2106.overrides,Stage2106.pieces⟩,Stage2106.quadraticRuns⟩,Stage2106.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2106 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6377 (ordinaryHeadBands% 6377,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2105 Rebate800OrdinaryScanReads2104To2105.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2105<headSlot k) (high : headSlot k≤2106) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2106 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2106 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2106=6377 by decide +kernel] at lower
  rw [show firstHeadScore 2106=6377 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6377≤k := lower.trans starts
  have beforeEnd : k<6385 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2105 2106
    Rebate800OrdinaryScanReads2104To2105.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2105To2106

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2106To2107

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2107

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16395,.truncation 2⟩, ⟨17203,.fallback⟩, ⟨27557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10814,.truncation 3⟩, ⟨21976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15214,.truncation 2⟩, ⟨16395,.neighbor⟩, ⟨17195,.truncation 2⟩, ⟨17203,.fallback⟩, ⟨28357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21591,.truncation 1⟩, ⟨21976,.neighbor⟩, ⟨22776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21591,.truncation 1⟩, ⟨22776,.neighbor⟩, ⟨23576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16395,17203)]
  | 1, true => [(17195,17203)]
  | _, _ => []

end Stage2107

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2107.overrides,Stage2107.pieces⟩,Stage2107.quadraticRuns⟩,Stage2107.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2107 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6381 (ordinaryHeadBands% 6381,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2106 Rebate800OrdinaryScanReads2105To2106.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2106<headSlot k) (high : headSlot k≤2107) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2107 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2107 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2107=6381 by decide +kernel] at lower
  rw [show firstHeadScore 2107=6381 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6381≤k := lower.trans starts
  have beforeEnd : k<6389 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2106 2107
    Rebate800OrdinaryScanReads2105To2106.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2106To2107

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2107To2108

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2108

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16383,.truncation 2⟩, ⟨17191,.fallback⟩, ⟨27553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10798,.truncation 3⟩, ⟨21968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15202,.truncation 2⟩, ⟨16383,.neighbor⟩, ⟨17183,.truncation 2⟩, ⟨17191,.fallback⟩, ⟨28353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21583,.truncation 1⟩, ⟨21968,.neighbor⟩, ⟨22768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21583,.truncation 1⟩, ⟨22768,.neighbor⟩, ⟨23568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16383,17191)]
  | 1, true => [(17183,17191)]
  | _, _ => []

end Stage2108

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2108.overrides,Stage2108.pieces⟩,Stage2108.quadraticRuns⟩,Stage2108.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2108 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6385 (ordinaryHeadBands% 6385,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2107 Rebate800OrdinaryScanReads2106To2107.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2107<headSlot k) (high : headSlot k≤2108) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2108 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2108 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2108=6385 by decide +kernel] at lower
  rw [show firstHeadScore 2108=6385 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6385≤k := lower.trans starts
  have beforeEnd : k<6393 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2107 2108
    Rebate800OrdinaryScanReads2106To2107.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2107To2108

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2108To2109

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2109

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16371,.truncation 2⟩, ⟨17179,.fallback⟩, ⟨27549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10782,.truncation 3⟩, ⟨21960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15190,.truncation 2⟩, ⟨16371,.neighbor⟩, ⟨17171,.truncation 2⟩, ⟨17179,.fallback⟩, ⟨28349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21575,.truncation 1⟩, ⟨21960,.neighbor⟩, ⟨22760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21575,.truncation 1⟩, ⟨22760,.neighbor⟩, ⟨23560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16371,17179)]
  | 1, true => [(17171,17179)]
  | _, _ => []

end Stage2109

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2109.overrides,Stage2109.pieces⟩,Stage2109.quadraticRuns⟩,Stage2109.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2109 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6389 (ordinaryHeadBands% 6389,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2108 Rebate800OrdinaryScanReads2107To2108.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2108<headSlot k) (high : headSlot k≤2109) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2109 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2109 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2109=6389 by decide +kernel] at lower
  rw [show firstHeadScore 2109=6389 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6389≤k := lower.trans starts
  have beforeEnd : k<6397 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2108 2109
    Rebate800OrdinaryScanReads2107To2108.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2108To2109

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2109To2110

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2110

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16359,.truncation 2⟩, ⟨17167,.fallback⟩, ⟨27545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10766,.truncation 3⟩, ⟨21952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15178,.truncation 2⟩, ⟨16359,.neighbor⟩, ⟨17159,.truncation 2⟩, ⟨17167,.fallback⟩, ⟨28345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21567,.truncation 1⟩, ⟨21952,.neighbor⟩, ⟨22752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21567,.truncation 1⟩, ⟨22752,.neighbor⟩, ⟨23552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16359,17167)]
  | 1, true => [(17159,17167)]
  | _, _ => []

end Stage2110

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2110.overrides,Stage2110.pieces⟩,Stage2110.quadraticRuns⟩,Stage2110.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2110 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6393 (ordinaryHeadBands% 6393,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2109 Rebate800OrdinaryScanReads2108To2109.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2109<headSlot k) (high : headSlot k≤2110) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2110 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2110 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2110=6393 by decide +kernel] at lower
  rw [show firstHeadScore 2110=6393 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6393≤k := lower.trans starts
  have beforeEnd : k<6401 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2109 2110
    Rebate800OrdinaryScanReads2108To2109.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2109To2110

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2110To2111

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2111

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16347,.truncation 2⟩, ⟨17155,.fallback⟩, ⟨27541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10750,.truncation 3⟩, ⟨21944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15166,.truncation 2⟩, ⟨16347,.neighbor⟩, ⟨17147,.truncation 2⟩, ⟨17155,.fallback⟩, ⟨28341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21559,.truncation 1⟩, ⟨21944,.neighbor⟩, ⟨22744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21559,.truncation 1⟩, ⟨22744,.neighbor⟩, ⟨23544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16347,17155)]
  | 1, true => [(17147,17155)]
  | _, _ => []

end Stage2111

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2111.overrides,Stage2111.pieces⟩,Stage2111.quadraticRuns⟩,Stage2111.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2111 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6397 (ordinaryHeadBands% 6397,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2110 Rebate800OrdinaryScanReads2109To2110.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2110<headSlot k) (high : headSlot k≤2111) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2111 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2111 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2111=6397 by decide +kernel] at lower
  rw [show firstHeadScore 2111=6397 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6397≤k := lower.trans starts
  have beforeEnd : k<6405 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2110 2111
    Rebate800OrdinaryScanReads2109To2110.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2110To2111

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2111To2112

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2112

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16335,.truncation 2⟩, ⟨17143,.fallback⟩, ⟨27537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10734,.truncation 3⟩, ⟨21936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15154,.truncation 2⟩, ⟨16335,.neighbor⟩, ⟨17135,.truncation 2⟩, ⟨17143,.fallback⟩, ⟨28337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21551,.truncation 1⟩, ⟨21936,.neighbor⟩, ⟨22736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21551,.truncation 1⟩, ⟨22736,.neighbor⟩, ⟨23536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16335,17143)]
  | 1, true => [(17135,17143)]
  | _, _ => []

end Stage2112

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2112.overrides,Stage2112.pieces⟩,Stage2112.quadraticRuns⟩,Stage2112.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2112 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6401 (ordinaryHeadBands% 6401,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2111 Rebate800OrdinaryScanReads2110To2111.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2111<headSlot k) (high : headSlot k≤2112) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2112 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2112 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2112=6401 by decide +kernel] at lower
  rw [show firstHeadScore 2112=6401 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6401≤k := lower.trans starts
  have beforeEnd : k<6409 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2111 2112
    Rebate800OrdinaryScanReads2110To2111.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2111To2112

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2112To2113

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2113

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16311,.truncation 2⟩, ⟨17127,.fallback⟩, ⟨27529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10702,.truncation 3⟩, ⟨21920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15134,.truncation 2⟩, ⟨16311,.neighbor⟩, ⟨17111,.truncation 2⟩, ⟨17127,.fallback⟩, ⟨28329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21535,.truncation 1⟩, ⟨21920,.neighbor⟩, ⟨22720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21535,.truncation 1⟩, ⟨22720,.neighbor⟩, ⟨23520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16311,17127)]
  | 1, true => [(17111,17127)]
  | _, _ => []

end Stage2113

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2113.overrides,Stage2113.pieces⟩,Stage2113.quadraticRuns⟩,Stage2113.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2113 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6409 (ordinaryHeadBands% 6409,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2112 Rebate800OrdinaryScanReads2111To2112.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2112<headSlot k) (high : headSlot k≤2113) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2113 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2113 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2113=6409 by decide +kernel] at lower
  rw [show firstHeadScore 2113=6409 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6409≤k := lower.trans starts
  have beforeEnd : k<6417 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2112 2113
    Rebate800OrdinaryScanReads2111To2112.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2112To2113

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2113To2114

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2114

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16287,.truncation 2⟩, ⟨17103,.fallback⟩, ⟨27521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10670,.truncation 3⟩, ⟨21904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15110,.truncation 2⟩, ⟨16287,.neighbor⟩, ⟨17087,.truncation 2⟩, ⟨17103,.fallback⟩, ⟨28321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21519,.truncation 1⟩, ⟨21904,.neighbor⟩, ⟨22704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21519,.truncation 1⟩, ⟨22704,.neighbor⟩, ⟨23504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16287,17103)]
  | 1, true => [(17087,17103)]
  | _, _ => []

end Stage2114

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2114.overrides,Stage2114.pieces⟩,Stage2114.quadraticRuns⟩,Stage2114.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2114 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6417 (ordinaryHeadBands% 6417,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2113 Rebate800OrdinaryScanReads2112To2113.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2113<headSlot k) (high : headSlot k≤2114) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2114 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2114 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2114=6417 by decide +kernel] at lower
  rw [show firstHeadScore 2114=6417 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6417≤k := lower.trans starts
  have beforeEnd : k<6425 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2113 2114
    Rebate800OrdinaryScanReads2112To2113.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2113To2114

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2114To2115

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2115

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16263,.truncation 2⟩, ⟨17079,.fallback⟩, ⟨27513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10638,.truncation 3⟩, ⟨21888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15086,.truncation 2⟩, ⟨16263,.neighbor⟩, ⟨17063,.truncation 2⟩, ⟨17079,.fallback⟩, ⟨28313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21503,.truncation 1⟩, ⟨21888,.neighbor⟩, ⟨22688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21503,.truncation 1⟩, ⟨22688,.neighbor⟩, ⟨23488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16263,17079)]
  | 1, true => [(17063,17079)]
  | _, _ => []

end Stage2115

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2115.overrides,Stage2115.pieces⟩,Stage2115.quadraticRuns⟩,Stage2115.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2115 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6425 (ordinaryHeadBands% 6425,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2114 Rebate800OrdinaryScanReads2113To2114.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2114<headSlot k) (high : headSlot k≤2115) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2115 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2115 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2115=6425 by decide +kernel] at lower
  rw [show firstHeadScore 2115=6425 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6425≤k := lower.trans starts
  have beforeEnd : k<6433 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2114 2115
    Rebate800OrdinaryScanReads2113To2114.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2114To2115

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2115To2116

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2116

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16239,.truncation 2⟩, ⟨17055,.fallback⟩, ⟨27505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10606,.truncation 3⟩, ⟨21872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15062,.truncation 2⟩, ⟨16239,.neighbor⟩, ⟨17039,.truncation 2⟩, ⟨17055,.fallback⟩, ⟨28305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21487,.truncation 1⟩, ⟨21872,.neighbor⟩, ⟨22672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21487,.truncation 1⟩, ⟨22672,.neighbor⟩, ⟨23472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16239,17055)]
  | 1, true => [(17039,17055)]
  | _, _ => []

end Stage2116

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2116.overrides,Stage2116.pieces⟩,Stage2116.quadraticRuns⟩,Stage2116.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2116 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6433 (ordinaryHeadBands% 6433,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2115 Rebate800OrdinaryScanReads2114To2115.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2115<headSlot k) (high : headSlot k≤2116) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2116 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2116 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2116=6433 by decide +kernel] at lower
  rw [show firstHeadScore 2116=6433 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6433≤k := lower.trans starts
  have beforeEnd : k<6441 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2115 2116
    Rebate800OrdinaryScanReads2114To2115.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2115To2116

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2116To2117

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2117

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16215,.truncation 2⟩, ⟨17031,.fallback⟩, ⟨27497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10574,.truncation 3⟩, ⟨21856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15038,.truncation 2⟩, ⟨16215,.neighbor⟩, ⟨17015,.truncation 2⟩, ⟨17031,.fallback⟩, ⟨28297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21471,.truncation 1⟩, ⟨21856,.neighbor⟩, ⟨22656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21471,.truncation 1⟩, ⟨22656,.neighbor⟩, ⟨23456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16215,17031)]
  | 1, true => [(17015,17031)]
  | _, _ => []

end Stage2117

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2117.overrides,Stage2117.pieces⟩,Stage2117.quadraticRuns⟩,Stage2117.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2117 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6441 (ordinaryHeadBands% 6441,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2116 Rebate800OrdinaryScanReads2115To2116.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2116<headSlot k) (high : headSlot k≤2117) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2117 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2117 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2117=6441 by decide +kernel] at lower
  rw [show firstHeadScore 2117=6441 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6441≤k := lower.trans starts
  have beforeEnd : k<6449 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2116 2117
    Rebate800OrdinaryScanReads2115To2116.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2116To2117

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2117To2118

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2118

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16191,.truncation 2⟩, ⟨17007,.fallback⟩, ⟨27489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10542,.truncation 3⟩, ⟨21840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15014,.truncation 2⟩, ⟨16191,.neighbor⟩, ⟨16991,.truncation 2⟩, ⟨17007,.fallback⟩, ⟨28289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21455,.truncation 1⟩, ⟨21840,.neighbor⟩, ⟨22640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21455,.truncation 1⟩, ⟨22640,.neighbor⟩, ⟨23440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16191,17007)]
  | 1, true => [(16991,17007)]
  | _, _ => []

end Stage2118

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2118.overrides,Stage2118.pieces⟩,Stage2118.quadraticRuns⟩,Stage2118.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2118 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6449 (ordinaryHeadBands% 6449,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2117 Rebate800OrdinaryScanReads2116To2117.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2117<headSlot k) (high : headSlot k≤2118) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2118 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2118 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2118=6449 by decide +kernel] at lower
  rw [show firstHeadScore 2118=6449 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6449≤k := lower.trans starts
  have beforeEnd : k<6457 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2117 2118
    Rebate800OrdinaryScanReads2116To2117.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2117To2118

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2118To2119

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2119

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16167,.truncation 2⟩, ⟨16983,.fallback⟩, ⟨27481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10510,.truncation 3⟩, ⟨21824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14990,.truncation 2⟩, ⟨16167,.neighbor⟩, ⟨16967,.truncation 2⟩, ⟨16983,.fallback⟩, ⟨28281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21439,.truncation 1⟩, ⟨21824,.neighbor⟩, ⟨22624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21439,.truncation 1⟩, ⟨22624,.neighbor⟩, ⟨23424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16167,16983)]
  | 1, true => [(16967,16983)]
  | _, _ => []

end Stage2119

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2119.overrides,Stage2119.pieces⟩,Stage2119.quadraticRuns⟩,Stage2119.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2119 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6457 (ordinaryHeadBands% 6457,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2118 Rebate800OrdinaryScanReads2117To2118.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2118<headSlot k) (high : headSlot k≤2119) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2119 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2119 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2119=6457 by decide +kernel] at lower
  rw [show firstHeadScore 2119=6457 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6457≤k := lower.trans starts
  have beforeEnd : k<6465 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2118 2119
    Rebate800OrdinaryScanReads2117To2118.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2118To2119

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2119To2120

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2120

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16143,.truncation 2⟩, ⟨16959,.fallback⟩, ⟨27473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10478,.truncation 3⟩, ⟨21808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14966,.truncation 2⟩, ⟨16143,.neighbor⟩, ⟨16943,.truncation 2⟩, ⟨16959,.fallback⟩, ⟨28273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21423,.truncation 1⟩, ⟨21808,.neighbor⟩, ⟨22608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21423,.truncation 1⟩, ⟨22608,.neighbor⟩, ⟨23408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16143,16959)]
  | 1, true => [(16943,16959)]
  | _, _ => []

end Stage2120

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2120.overrides,Stage2120.pieces⟩,Stage2120.quadraticRuns⟩,Stage2120.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2120.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6465 (ordinaryHeadBands% 6465,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2119 Rebate800OrdinaryScanReads2118To2119.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2119<headSlot k) (high : headSlot k≤2120) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2120 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2120 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2120=6465 by decide +kernel] at lower
  rw [show firstHeadScore 2120=6465 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6465≤k := lower.trans starts
  have beforeEnd : k<6473 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2119 2120
    Rebate800OrdinaryScanReads2118To2119.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2119To2120

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2088To2120

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2088 2120 Rebate800OrdinaryBoundary2088.packed Rebate800OrdinaryBoundary2120.packed :=
  (((((((((((((((((((((((((((((((Rebate800OrdinaryScanReads2088To2089.block).append Rebate800OrdinaryScanReads2089To2090.block).append Rebate800OrdinaryScanReads2090To2091.block).append Rebate800OrdinaryScanReads2091To2092.block).append Rebate800OrdinaryScanReads2092To2093.block).append Rebate800OrdinaryScanReads2093To2094.block).append Rebate800OrdinaryScanReads2094To2095.block).append Rebate800OrdinaryScanReads2095To2096.block).append Rebate800OrdinaryScanReads2096To2097.block).append Rebate800OrdinaryScanReads2097To2098.block).append Rebate800OrdinaryScanReads2098To2099.block).append Rebate800OrdinaryScanReads2099To2100.block).append Rebate800OrdinaryScanReads2100To2101.block).append Rebate800OrdinaryScanReads2101To2102.block).append Rebate800OrdinaryScanReads2102To2103.block).append Rebate800OrdinaryScanReads2103To2104.block).append Rebate800OrdinaryScanReads2104To2105.block).append Rebate800OrdinaryScanReads2105To2106.block).append Rebate800OrdinaryScanReads2106To2107.block).append Rebate800OrdinaryScanReads2107To2108.block).append Rebate800OrdinaryScanReads2108To2109.block).append Rebate800OrdinaryScanReads2109To2110.block).append Rebate800OrdinaryScanReads2110To2111.block).append Rebate800OrdinaryScanReads2111To2112.block).append Rebate800OrdinaryScanReads2112To2113.block).append Rebate800OrdinaryScanReads2113To2114.block).append Rebate800OrdinaryScanReads2114To2115.block).append Rebate800OrdinaryScanReads2115To2116.block).append Rebate800OrdinaryScanReads2116To2117.block).append Rebate800OrdinaryScanReads2117To2118.block).append Rebate800OrdinaryScanReads2118To2119.block).append Rebate800OrdinaryScanReads2119To2120.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2088To2120
