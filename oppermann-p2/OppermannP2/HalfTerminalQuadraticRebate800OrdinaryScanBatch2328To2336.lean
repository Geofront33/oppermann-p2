import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2328
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2336

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2328To2330

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2329

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11127,.truncation 2⟩, ⟨11143,.fallback⟩, ⟨25801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18073,.truncation 1⟩, ⟨18464,.neighbor⟩, ⟨19264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11127,11143)]
  | _, _ => []

end Stage2329

namespace Stage2330

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11103,.truncation 2⟩, ⟨11119,.fallback⟩, ⟨25793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18057,.truncation 1⟩, ⟨18448,.neighbor⟩, ⟨19248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11103,11119)]
  | _, _ => []

end Stage2330

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2329.overrides,Stage2329.pieces⟩,Stage2329.quadraticRuns⟩,Stage2329.fullRuns⟩, ⟨⟨⟨Stage2330.overrides,Stage2330.pieces⟩,Stage2330.quadraticRuns⟩,Stage2330.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2330 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8137 (ordinaryHeadBands% 8137,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2328 Rebate800OrdinaryBoundary2328.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2328<headSlot k) (high : headSlot k≤2330) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2329 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2330 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2329=8137 by decide +kernel] at lower
  rw [show firstHeadScore 2330=8145 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8137≤k := lower.trans starts
  have beforeEnd : k<8153 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2328 2330
    Rebate800OrdinaryBoundary2328.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2328To2330

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2330To2332

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2331

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11079,.truncation 2⟩, ⟨11095,.fallback⟩, ⟨25785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18041,.truncation 1⟩, ⟨18432,.neighbor⟩, ⟨19232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11079,11095)]
  | _, _ => []

end Stage2331

namespace Stage2332

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11055,.truncation 2⟩, ⟨11071,.fallback⟩, ⟨25777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18025,.truncation 1⟩, ⟨18416,.neighbor⟩, ⟨19216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11055,11071)]
  | _, _ => []

end Stage2332

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2331.overrides,Stage2331.pieces⟩,Stage2331.quadraticRuns⟩,Stage2331.fullRuns⟩, ⟨⟨⟨Stage2332.overrides,Stage2332.pieces⟩,Stage2332.quadraticRuns⟩,Stage2332.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2332 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8153 (ordinaryHeadBands% 8153,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2330 Rebate800OrdinaryScanReads2328To2330.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2330<headSlot k) (high : headSlot k≤2332) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2331 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2332 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2331=8153 by decide +kernel] at lower
  rw [show firstHeadScore 2332=8161 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8153≤k := lower.trans starts
  have beforeEnd : k<8169 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2330 2332
    Rebate800OrdinaryScanReads2328To2330.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2330To2332

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2332To2334

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2333

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11031,.truncation 2⟩, ⟨11047,.fallback⟩, ⟨25769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18009,.truncation 1⟩, ⟨18400,.neighbor⟩, ⟨19200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11031,11047)]
  | _, _ => []

end Stage2333

namespace Stage2334

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11007,.truncation 2⟩, ⟨11023,.fallback⟩, ⟨25761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17993,.truncation 1⟩, ⟨18384,.neighbor⟩, ⟨19184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11007,11023)]
  | _, _ => []

end Stage2334

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2333.overrides,Stage2333.pieces⟩,Stage2333.quadraticRuns⟩,Stage2333.fullRuns⟩, ⟨⟨⟨Stage2334.overrides,Stage2334.pieces⟩,Stage2334.quadraticRuns⟩,Stage2334.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2334 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8169 (ordinaryHeadBands% 8169,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2332 Rebate800OrdinaryScanReads2330To2332.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2332<headSlot k) (high : headSlot k≤2334) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2333 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2334 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2333=8169 by decide +kernel] at lower
  rw [show firstHeadScore 2334=8177 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8169≤k := lower.trans starts
  have beforeEnd : k<8185 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2332 2334
    Rebate800OrdinaryScanReads2330To2332.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2332To2334

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2334To2336

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2335

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10983,.truncation 2⟩, ⟨10999,.fallback⟩, ⟨25753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17977,.truncation 1⟩, ⟨18368,.neighbor⟩, ⟨19168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(10983,10999)]
  | _, _ => []

end Stage2335

namespace Stage2336

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10959,.truncation 2⟩, ⟨10975,.fallback⟩, ⟨25745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17961,.truncation 1⟩, ⟨18352,.neighbor⟩, ⟨19152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(10959,10975)]
  | _, _ => []

end Stage2336

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2335.overrides,Stage2335.pieces⟩,Stage2335.quadraticRuns⟩,Stage2335.fullRuns⟩, ⟨⟨⟨Stage2336.overrides,Stage2336.pieces⟩,Stage2336.quadraticRuns⟩,Stage2336.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2336.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 8185 (ordinaryHeadBands% 8185,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2334 Rebate800OrdinaryScanReads2332To2334.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2334<headSlot k) (high : headSlot k≤2336) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2335 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2336 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2335=8185 by decide +kernel] at lower
  rw [show firstHeadScore 2336=8193 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 8185≤k := lower.trans starts
  have beforeEnd : k<8193 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2334 2336
    Rebate800OrdinaryScanReads2332To2334.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2334To2336

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2328To2336

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2328 2336 Rebate800OrdinaryBoundary2328.packed Rebate800OrdinaryBoundary2336.packed :=
  (((Rebate800OrdinaryScanReads2328To2330.block).append Rebate800OrdinaryScanReads2330To2332.block).append Rebate800OrdinaryScanReads2332To2334.block).append Rebate800OrdinaryScanReads2334To2336.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2328To2336
