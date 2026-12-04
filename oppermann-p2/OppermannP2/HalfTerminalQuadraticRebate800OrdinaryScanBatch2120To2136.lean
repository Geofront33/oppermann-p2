import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2120
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2136

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2120To2121

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2121

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16119,.truncation 2⟩, ⟨16935,.fallback⟩, ⟨27465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10446,.truncation 3⟩, ⟨21792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14942,.truncation 2⟩, ⟨16119,.neighbor⟩, ⟨16919,.truncation 2⟩, ⟨16935,.fallback⟩, ⟨28265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21407,.truncation 1⟩, ⟨21792,.neighbor⟩, ⟨22592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21407,.truncation 1⟩, ⟨22592,.neighbor⟩, ⟨23392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16119,16935)]
  | 1, true => [(16919,16935)]
  | _, _ => []

end Stage2121

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2121.overrides,Stage2121.pieces⟩,Stage2121.quadraticRuns⟩,Stage2121.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2121 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6473 (ordinaryHeadBands% 6473,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2120 Rebate800OrdinaryBoundary2120.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2120<headSlot k) (high : headSlot k≤2121) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2121 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2121 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2121=6473 by decide +kernel] at lower
  rw [show firstHeadScore 2121=6473 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6473≤k := lower.trans starts
  have beforeEnd : k<6481 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2120 2121
    Rebate800OrdinaryBoundary2120.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2120To2121

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2121To2122

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2122

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16095,.truncation 2⟩, ⟨16911,.fallback⟩, ⟨27457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10414,.truncation 3⟩, ⟨21776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14918,.truncation 2⟩, ⟨16095,.neighbor⟩, ⟨16895,.truncation 2⟩, ⟨16911,.fallback⟩, ⟨28257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21391,.truncation 1⟩, ⟨21776,.neighbor⟩, ⟨22576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21391,.truncation 1⟩, ⟨22576,.neighbor⟩, ⟨23376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16095,16911)]
  | 1, true => [(16895,16911)]
  | _, _ => []

end Stage2122

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2122.overrides,Stage2122.pieces⟩,Stage2122.quadraticRuns⟩,Stage2122.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2122 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6481 (ordinaryHeadBands% 6481,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2121 Rebate800OrdinaryScanReads2120To2121.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2121<headSlot k) (high : headSlot k≤2122) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2122 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2122 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2122=6481 by decide +kernel] at lower
  rw [show firstHeadScore 2122=6481 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6481≤k := lower.trans starts
  have beforeEnd : k<6489 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2121 2122
    Rebate800OrdinaryScanReads2120To2121.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2121To2122

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2122To2123

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2123

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16071,.truncation 2⟩, ⟨16887,.fallback⟩, ⟨27449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10382,.truncation 3⟩, ⟨21760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14894,.truncation 2⟩, ⟨16071,.neighbor⟩, ⟨16871,.truncation 2⟩, ⟨16887,.fallback⟩, ⟨28249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21375,.truncation 1⟩, ⟨21760,.neighbor⟩, ⟨22560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21375,.truncation 1⟩, ⟨22560,.neighbor⟩, ⟨23360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16071,16887)]
  | 1, true => [(16871,16887)]
  | _, _ => []

end Stage2123

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2123.overrides,Stage2123.pieces⟩,Stage2123.quadraticRuns⟩,Stage2123.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2123 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6489 (ordinaryHeadBands% 6489,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2122 Rebate800OrdinaryScanReads2121To2122.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2122<headSlot k) (high : headSlot k≤2123) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2123 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2123 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2123=6489 by decide +kernel] at lower
  rw [show firstHeadScore 2123=6489 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6489≤k := lower.trans starts
  have beforeEnd : k<6497 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2122 2123
    Rebate800OrdinaryScanReads2121To2122.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2122To2123

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2123To2124

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2124

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16047,.truncation 2⟩, ⟨16863,.fallback⟩, ⟨27441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10350,.truncation 3⟩, ⟨21744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14870,.truncation 2⟩, ⟨16047,.neighbor⟩, ⟨16847,.truncation 2⟩, ⟨16863,.fallback⟩, ⟨28241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21359,.truncation 1⟩, ⟨21744,.neighbor⟩, ⟨22544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21359,.truncation 1⟩, ⟨22544,.neighbor⟩, ⟨23344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16047,16863)]
  | 1, true => [(16847,16863)]
  | _, _ => []

end Stage2124

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2124.overrides,Stage2124.pieces⟩,Stage2124.quadraticRuns⟩,Stage2124.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2124 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6497 (ordinaryHeadBands% 6497,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2123 Rebate800OrdinaryScanReads2122To2123.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2123<headSlot k) (high : headSlot k≤2124) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2124 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2124 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2124=6497 by decide +kernel] at lower
  rw [show firstHeadScore 2124=6497 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6497≤k := lower.trans starts
  have beforeEnd : k<6505 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2123 2124
    Rebate800OrdinaryScanReads2122To2123.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2123To2124

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2124To2125

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2125

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16023,.truncation 2⟩, ⟨16839,.fallback⟩, ⟨27433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10318,.truncation 3⟩, ⟨21728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14846,.truncation 2⟩, ⟨16023,.neighbor⟩, ⟨16823,.truncation 2⟩, ⟨16839,.fallback⟩, ⟨28233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21343,.truncation 1⟩, ⟨21728,.neighbor⟩, ⟨22528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21343,.truncation 1⟩, ⟨22528,.neighbor⟩, ⟨23328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16023,16839)]
  | 1, true => [(16823,16839)]
  | _, _ => []

end Stage2125

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2125.overrides,Stage2125.pieces⟩,Stage2125.quadraticRuns⟩,Stage2125.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2125 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6505 (ordinaryHeadBands% 6505,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2124 Rebate800OrdinaryScanReads2123To2124.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2124<headSlot k) (high : headSlot k≤2125) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2125 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2125 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2125=6505 by decide +kernel] at lower
  rw [show firstHeadScore 2125=6505 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6505≤k := lower.trans starts
  have beforeEnd : k<6513 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2124 2125
    Rebate800OrdinaryScanReads2123To2124.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2124To2125

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2125To2126

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2126

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15999,.truncation 2⟩, ⟨16815,.fallback⟩, ⟨27425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10286,.truncation 3⟩, ⟨21712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14822,.truncation 2⟩, ⟨15999,.neighbor⟩, ⟨16799,.truncation 2⟩, ⟨16815,.fallback⟩, ⟨28225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21327,.truncation 1⟩, ⟨21712,.neighbor⟩, ⟨22512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21327,.truncation 1⟩, ⟨22512,.neighbor⟩, ⟨23312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15999,16815)]
  | 1, true => [(16799,16815)]
  | _, _ => []

end Stage2126

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2126.overrides,Stage2126.pieces⟩,Stage2126.quadraticRuns⟩,Stage2126.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2126 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6513 (ordinaryHeadBands% 6513,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2125 Rebate800OrdinaryScanReads2124To2125.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2125<headSlot k) (high : headSlot k≤2126) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2126 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2126 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2126=6513 by decide +kernel] at lower
  rw [show firstHeadScore 2126=6513 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6513≤k := lower.trans starts
  have beforeEnd : k<6521 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2125 2126
    Rebate800OrdinaryScanReads2124To2125.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2125To2126

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2126To2127

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2127

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15975,.truncation 2⟩, ⟨16791,.fallback⟩, ⟨27417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10254,.truncation 3⟩, ⟨21696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14798,.truncation 2⟩, ⟨15975,.neighbor⟩, ⟨16775,.truncation 2⟩, ⟨16791,.fallback⟩, ⟨28217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21311,.truncation 1⟩, ⟨21696,.neighbor⟩, ⟨22496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21311,.truncation 1⟩, ⟨22496,.neighbor⟩, ⟨23296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15975,16791)]
  | 1, true => [(16775,16791)]
  | _, _ => []

end Stage2127

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2127.overrides,Stage2127.pieces⟩,Stage2127.quadraticRuns⟩,Stage2127.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2127 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6521 (ordinaryHeadBands% 6521,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2126 Rebate800OrdinaryScanReads2125To2126.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2126<headSlot k) (high : headSlot k≤2127) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2127 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2127 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2127=6521 by decide +kernel] at lower
  rw [show firstHeadScore 2127=6521 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6521≤k := lower.trans starts
  have beforeEnd : k<6529 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2126 2127
    Rebate800OrdinaryScanReads2125To2126.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2126To2127

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2127To2128

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2128

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15951,.truncation 2⟩, ⟨16767,.fallback⟩, ⟨27409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10222,.truncation 3⟩, ⟨21680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14774,.truncation 2⟩, ⟨15951,.neighbor⟩, ⟨16751,.truncation 2⟩, ⟨16767,.fallback⟩, ⟨28209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21295,.truncation 1⟩, ⟨21680,.neighbor⟩, ⟨22480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21295,.truncation 1⟩, ⟨22480,.neighbor⟩, ⟨23280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15951,16767)]
  | 1, true => [(16751,16767)]
  | _, _ => []

end Stage2128

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2128.overrides,Stage2128.pieces⟩,Stage2128.quadraticRuns⟩,Stage2128.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2128 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6529 (ordinaryHeadBands% 6529,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2127 Rebate800OrdinaryScanReads2126To2127.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2127<headSlot k) (high : headSlot k≤2128) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2128 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2128 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2128=6529 by decide +kernel] at lower
  rw [show firstHeadScore 2128=6529 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6529≤k := lower.trans starts
  have beforeEnd : k<6537 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2127 2128
    Rebate800OrdinaryScanReads2126To2127.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2127To2128

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2128To2129

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2129

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15927,.truncation 2⟩, ⟨16743,.fallback⟩, ⟨27401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10190,.truncation 3⟩, ⟨21664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14750,.truncation 2⟩, ⟨15927,.neighbor⟩, ⟨16727,.truncation 2⟩, ⟨16743,.fallback⟩, ⟨28201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21278,.truncation 1⟩, ⟨21664,.neighbor⟩, ⟨22464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21278,.truncation 1⟩, ⟨22464,.neighbor⟩, ⟨23264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15927,16743)]
  | 1, true => [(16727,16743)]
  | _, _ => []

end Stage2129

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2129.overrides,Stage2129.pieces⟩,Stage2129.quadraticRuns⟩,Stage2129.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2129 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6537 (ordinaryHeadBands% 6537,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2128 Rebate800OrdinaryScanReads2127To2128.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2128<headSlot k) (high : headSlot k≤2129) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2129 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2129 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2129=6537 by decide +kernel] at lower
  rw [show firstHeadScore 2129=6537 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6537≤k := lower.trans starts
  have beforeEnd : k<6545 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2128 2129
    Rebate800OrdinaryScanReads2127To2128.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2128To2129

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2129To2130

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2130

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15903,.truncation 2⟩, ⟨16719,.fallback⟩, ⟨27393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10158,.truncation 3⟩, ⟨21648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14726,.truncation 2⟩, ⟨15903,.neighbor⟩, ⟨16703,.truncation 2⟩, ⟨16719,.fallback⟩, ⟨28193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21262,.truncation 1⟩, ⟨21648,.neighbor⟩, ⟨22448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21262,.truncation 1⟩, ⟨22448,.neighbor⟩, ⟨23248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15903,16719)]
  | 1, true => [(16703,16719)]
  | _, _ => []

end Stage2130

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2130.overrides,Stage2130.pieces⟩,Stage2130.quadraticRuns⟩,Stage2130.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2130 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6545 (ordinaryHeadBands% 6545,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2129 Rebate800OrdinaryScanReads2128To2129.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2129<headSlot k) (high : headSlot k≤2130) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2130 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2130 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2130=6545 by decide +kernel] at lower
  rw [show firstHeadScore 2130=6545 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6545≤k := lower.trans starts
  have beforeEnd : k<6553 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2129 2130
    Rebate800OrdinaryScanReads2128To2129.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2129To2130

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2130To2131

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2131

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15879,.truncation 2⟩, ⟨16695,.fallback⟩, ⟨27385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10126,.truncation 3⟩, ⟨21632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14702,.truncation 2⟩, ⟨15879,.neighbor⟩, ⟨16679,.truncation 2⟩, ⟨16695,.fallback⟩, ⟨28185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21246,.truncation 1⟩, ⟨21632,.neighbor⟩, ⟨22432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21246,.truncation 1⟩, ⟨22432,.neighbor⟩, ⟨23232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15879,16695)]
  | 1, true => [(16679,16695)]
  | _, _ => []

end Stage2131

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2131.overrides,Stage2131.pieces⟩,Stage2131.quadraticRuns⟩,Stage2131.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2131 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6553 (ordinaryHeadBands% 6553,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2130 Rebate800OrdinaryScanReads2129To2130.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2130<headSlot k) (high : headSlot k≤2131) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2131 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2131 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2131=6553 by decide +kernel] at lower
  rw [show firstHeadScore 2131=6553 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6553≤k := lower.trans starts
  have beforeEnd : k<6561 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2130 2131
    Rebate800OrdinaryScanReads2129To2130.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2130To2131

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2131To2132

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2132

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15855,.truncation 2⟩, ⟨16671,.fallback⟩, ⟨27377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10094,.truncation 3⟩, ⟨21616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14678,.truncation 2⟩, ⟨15855,.neighbor⟩, ⟨16655,.truncation 2⟩, ⟨16671,.fallback⟩, ⟨28177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21230,.truncation 1⟩, ⟨21616,.neighbor⟩, ⟨22416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21230,.truncation 1⟩, ⟨22416,.neighbor⟩, ⟨23216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15855,16671)]
  | 1, true => [(16655,16671)]
  | _, _ => []

end Stage2132

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2132.overrides,Stage2132.pieces⟩,Stage2132.quadraticRuns⟩,Stage2132.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2132 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6561 (ordinaryHeadBands% 6561,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2131 Rebate800OrdinaryScanReads2130To2131.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2131<headSlot k) (high : headSlot k≤2132) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2132 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2132 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2132=6561 by decide +kernel] at lower
  rw [show firstHeadScore 2132=6561 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6561≤k := lower.trans starts
  have beforeEnd : k<6569 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2131 2132
    Rebate800OrdinaryScanReads2130To2131.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2131To2132

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2132To2133

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2133

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15831,.truncation 2⟩, ⟨16647,.fallback⟩, ⟨27369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10062,.truncation 3⟩, ⟨21600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14654,.truncation 2⟩, ⟨15831,.neighbor⟩, ⟨16631,.truncation 2⟩, ⟨16647,.fallback⟩, ⟨28169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21214,.truncation 1⟩, ⟨21600,.neighbor⟩, ⟨22400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21214,.truncation 1⟩, ⟨22400,.neighbor⟩, ⟨23200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15831,16647)]
  | 1, true => [(16631,16647)]
  | _, _ => []

end Stage2133

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2133.overrides,Stage2133.pieces⟩,Stage2133.quadraticRuns⟩,Stage2133.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2133 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6569 (ordinaryHeadBands% 6569,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2132 Rebate800OrdinaryScanReads2131To2132.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2132<headSlot k) (high : headSlot k≤2133) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2133 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2133 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2133=6569 by decide +kernel] at lower
  rw [show firstHeadScore 2133=6569 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6569≤k := lower.trans starts
  have beforeEnd : k<6577 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2132 2133
    Rebate800OrdinaryScanReads2131To2132.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2132To2133

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2133To2134

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2134

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15807,.truncation 2⟩, ⟨16623,.fallback⟩, ⟨27361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨10030,.truncation 3⟩, ⟨21584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14629,.truncation 2⟩, ⟨15807,.neighbor⟩, ⟨16607,.truncation 2⟩, ⟨16623,.fallback⟩, ⟨28161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21198,.truncation 1⟩, ⟨21584,.neighbor⟩, ⟨22384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21198,.truncation 1⟩, ⟨22384,.neighbor⟩, ⟨23184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15807,16623)]
  | 1, true => [(16607,16623)]
  | _, _ => []

end Stage2134

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2134.overrides,Stage2134.pieces⟩,Stage2134.quadraticRuns⟩,Stage2134.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2134 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6577 (ordinaryHeadBands% 6577,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2133 Rebate800OrdinaryScanReads2132To2133.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2133<headSlot k) (high : headSlot k≤2134) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2134 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2134 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2134=6577 by decide +kernel] at lower
  rw [show firstHeadScore 2134=6577 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6577≤k := lower.trans starts
  have beforeEnd : k<6585 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2133 2134
    Rebate800OrdinaryScanReads2132To2133.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2133To2134

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2134To2135

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2135

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15783,.truncation 2⟩, ⟨16599,.fallback⟩, ⟨27353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9998,.truncation 3⟩, ⟨21568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14605,.truncation 2⟩, ⟨15783,.neighbor⟩, ⟨16583,.truncation 2⟩, ⟨16599,.fallback⟩, ⟨28153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21182,.truncation 1⟩, ⟨21568,.neighbor⟩, ⟨22368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21182,.truncation 1⟩, ⟨22368,.neighbor⟩, ⟨23168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15783,16599)]
  | 1, true => [(16583,16599)]
  | _, _ => []

end Stage2135

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2135.overrides,Stage2135.pieces⟩,Stage2135.quadraticRuns⟩,Stage2135.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2135 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6585 (ordinaryHeadBands% 6585,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2134 Rebate800OrdinaryScanReads2133To2134.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2134<headSlot k) (high : headSlot k≤2135) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2135 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2135 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2135=6585 by decide +kernel] at lower
  rw [show firstHeadScore 2135=6585 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6585≤k := lower.trans starts
  have beforeEnd : k<6593 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2134 2135
    Rebate800OrdinaryScanReads2133To2134.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2134To2135

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2135To2136

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2136

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨15759,.truncation 2⟩, ⟨16575,.fallback⟩, ⟨27345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9966,.truncation 3⟩, ⟨21552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14581,.truncation 2⟩, ⟨15759,.neighbor⟩, ⟨16559,.truncation 2⟩, ⟨16575,.fallback⟩, ⟨28145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21166,.truncation 1⟩, ⟨21552,.neighbor⟩, ⟨22352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21166,.truncation 1⟩, ⟨22352,.neighbor⟩, ⟨23152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(15759,16575)]
  | 1, true => [(16559,16575)]
  | _, _ => []

end Stage2136

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2136.overrides,Stage2136.pieces⟩,Stage2136.quadraticRuns⟩,Stage2136.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2136.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6593 (ordinaryHeadBands% 6593,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2135 Rebate800OrdinaryScanReads2134To2135.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2135<headSlot k) (high : headSlot k≤2136) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2136 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2136 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2136=6593 by decide +kernel] at lower
  rw [show firstHeadScore 2136=6593 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6593≤k := lower.trans starts
  have beforeEnd : k<6601 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2135 2136
    Rebate800OrdinaryScanReads2134To2135.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2135To2136

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2120To2136

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2120 2136 Rebate800OrdinaryBoundary2120.packed Rebate800OrdinaryBoundary2136.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads2120To2121.block).append Rebate800OrdinaryScanReads2121To2122.block).append Rebate800OrdinaryScanReads2122To2123.block).append Rebate800OrdinaryScanReads2123To2124.block).append Rebate800OrdinaryScanReads2124To2125.block).append Rebate800OrdinaryScanReads2125To2126.block).append Rebate800OrdinaryScanReads2126To2127.block).append Rebate800OrdinaryScanReads2127To2128.block).append Rebate800OrdinaryScanReads2128To2129.block).append Rebate800OrdinaryScanReads2129To2130.block).append Rebate800OrdinaryScanReads2130To2131.block).append Rebate800OrdinaryScanReads2131To2132.block).append Rebate800OrdinaryScanReads2132To2133.block).append Rebate800OrdinaryScanReads2133To2134.block).append Rebate800OrdinaryScanReads2134To2135.block).append Rebate800OrdinaryScanReads2135To2136.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2120To2136
