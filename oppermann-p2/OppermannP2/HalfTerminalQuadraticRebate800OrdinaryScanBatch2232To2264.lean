import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2232
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2264

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2232To2234

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2233

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13431,.truncation 2⟩, ⟨13447,.fallback⟩, ⟨26569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19612,.truncation 1⟩, ⟨20000,.neighbor⟩, ⟨20800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13431,13447)]
  | _, _ => []

end Stage2233

namespace Stage2234

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13407,.truncation 2⟩, ⟨13423,.fallback⟩, ⟨26561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19596,.truncation 1⟩, ⟨19984,.neighbor⟩, ⟨20784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13407,13423)]
  | _, _ => []

end Stage2234

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2233.overrides,Stage2233.pieces⟩,Stage2233.quadraticRuns⟩,Stage2233.fullRuns⟩, ⟨⟨⟨Stage2234.overrides,Stage2234.pieces⟩,Stage2234.quadraticRuns⟩,Stage2234.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2234 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7369 (ordinaryHeadBands% 7369,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2232 Rebate800OrdinaryBoundary2232.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2232<headSlot k) (high : headSlot k≤2234) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2233 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2234 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2233=7369 by decide +kernel] at lower
  rw [show firstHeadScore 2234=7377 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7369≤k := lower.trans starts
  have beforeEnd : k<7385 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2232 2234
    Rebate800OrdinaryBoundary2232.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2232To2234

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2234To2236

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2235

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13383,.truncation 2⟩, ⟨13399,.fallback⟩, ⟨26553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19580,.truncation 1⟩, ⟨19968,.neighbor⟩, ⟨20768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13383,13399)]
  | _, _ => []

end Stage2235

namespace Stage2236

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13359,.truncation 2⟩, ⟨13375,.fallback⟩, ⟨26545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19564,.truncation 1⟩, ⟨19952,.neighbor⟩, ⟨20752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13359,13375)]
  | _, _ => []

end Stage2236

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2235.overrides,Stage2235.pieces⟩,Stage2235.quadraticRuns⟩,Stage2235.fullRuns⟩, ⟨⟨⟨Stage2236.overrides,Stage2236.pieces⟩,Stage2236.quadraticRuns⟩,Stage2236.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2236 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7385 (ordinaryHeadBands% 7385,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2234 Rebate800OrdinaryScanReads2232To2234.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2234<headSlot k) (high : headSlot k≤2236) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2235 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2236 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2235=7385 by decide +kernel] at lower
  rw [show firstHeadScore 2236=7393 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7385≤k := lower.trans starts
  have beforeEnd : k<7401 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2234 2236
    Rebate800OrdinaryScanReads2232To2234.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2234To2236

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2236To2238

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2237

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13335,.truncation 2⟩, ⟨13351,.fallback⟩, ⟨26537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19548,.truncation 1⟩, ⟨19936,.neighbor⟩, ⟨20736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13335,13351)]
  | _, _ => []

end Stage2237

namespace Stage2238

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13311,.truncation 2⟩, ⟨13327,.fallback⟩, ⟨26529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19532,.truncation 1⟩, ⟨19920,.neighbor⟩, ⟨20720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13311,13327)]
  | _, _ => []

end Stage2238

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2237.overrides,Stage2237.pieces⟩,Stage2237.quadraticRuns⟩,Stage2237.fullRuns⟩, ⟨⟨⟨Stage2238.overrides,Stage2238.pieces⟩,Stage2238.quadraticRuns⟩,Stage2238.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2238 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7401 (ordinaryHeadBands% 7401,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2236 Rebate800OrdinaryScanReads2234To2236.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2236<headSlot k) (high : headSlot k≤2238) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2237 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2238 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2237=7401 by decide +kernel] at lower
  rw [show firstHeadScore 2238=7409 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7401≤k := lower.trans starts
  have beforeEnd : k<7417 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2236 2238
    Rebate800OrdinaryScanReads2234To2236.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2236To2238

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2238To2240

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2239

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13287,.truncation 2⟩, ⟨13303,.fallback⟩, ⟨26521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19515,.truncation 1⟩, ⟨19904,.neighbor⟩, ⟨20704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13287,13303)]
  | _, _ => []

end Stage2239

namespace Stage2240

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13263,.truncation 2⟩, ⟨13279,.fallback⟩, ⟨26513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19499,.truncation 1⟩, ⟨19888,.neighbor⟩, ⟨20688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13263,13279)]
  | _, _ => []

end Stage2240

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2239.overrides,Stage2239.pieces⟩,Stage2239.quadraticRuns⟩,Stage2239.fullRuns⟩, ⟨⟨⟨Stage2240.overrides,Stage2240.pieces⟩,Stage2240.quadraticRuns⟩,Stage2240.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2240 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7417 (ordinaryHeadBands% 7417,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2238 Rebate800OrdinaryScanReads2236To2238.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2238<headSlot k) (high : headSlot k≤2240) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2239 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2240 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2239=7417 by decide +kernel] at lower
  rw [show firstHeadScore 2240=7425 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7417≤k := lower.trans starts
  have beforeEnd : k<7433 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2238 2240
    Rebate800OrdinaryScanReads2236To2238.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2238To2240

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2240To2242

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2241

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13239,.truncation 2⟩, ⟨13255,.fallback⟩, ⟨26505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19483,.truncation 1⟩, ⟨19872,.neighbor⟩, ⟨20672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13239,13255)]
  | _, _ => []

end Stage2241

namespace Stage2242

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13215,.truncation 2⟩, ⟨13231,.fallback⟩, ⟨26497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19467,.truncation 1⟩, ⟨19856,.neighbor⟩, ⟨20656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13215,13231)]
  | _, _ => []

end Stage2242

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2241.overrides,Stage2241.pieces⟩,Stage2241.quadraticRuns⟩,Stage2241.fullRuns⟩, ⟨⟨⟨Stage2242.overrides,Stage2242.pieces⟩,Stage2242.quadraticRuns⟩,Stage2242.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2242 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7433 (ordinaryHeadBands% 7433,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2240 Rebate800OrdinaryScanReads2238To2240.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2240<headSlot k) (high : headSlot k≤2242) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2241 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2242 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2241=7433 by decide +kernel] at lower
  rw [show firstHeadScore 2242=7441 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7433≤k := lower.trans starts
  have beforeEnd : k<7449 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2240 2242
    Rebate800OrdinaryScanReads2238To2240.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2240To2242

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2242To2244

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2243

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13191,.truncation 2⟩, ⟨13207,.fallback⟩, ⟨26489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19451,.truncation 1⟩, ⟨19840,.neighbor⟩, ⟨20640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13191,13207)]
  | _, _ => []

end Stage2243

namespace Stage2244

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13167,.truncation 2⟩, ⟨13183,.fallback⟩, ⟨26481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19435,.truncation 1⟩, ⟨19824,.neighbor⟩, ⟨20624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13167,13183)]
  | _, _ => []

end Stage2244

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2243.overrides,Stage2243.pieces⟩,Stage2243.quadraticRuns⟩,Stage2243.fullRuns⟩, ⟨⟨⟨Stage2244.overrides,Stage2244.pieces⟩,Stage2244.quadraticRuns⟩,Stage2244.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2244 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7449 (ordinaryHeadBands% 7449,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2242 Rebate800OrdinaryScanReads2240To2242.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2242<headSlot k) (high : headSlot k≤2244) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2243 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2244 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2243=7449 by decide +kernel] at lower
  rw [show firstHeadScore 2244=7457 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7449≤k := lower.trans starts
  have beforeEnd : k<7465 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2242 2244
    Rebate800OrdinaryScanReads2240To2242.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2242To2244

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2244To2246

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2245

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13143,.truncation 2⟩, ⟨13159,.fallback⟩, ⟨26473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19419,.truncation 1⟩, ⟨19808,.neighbor⟩, ⟨20608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13143,13159)]
  | _, _ => []

end Stage2245

namespace Stage2246

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13119,.truncation 2⟩, ⟨13135,.fallback⟩, ⟨26465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19403,.truncation 1⟩, ⟨19792,.neighbor⟩, ⟨20592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13119,13135)]
  | _, _ => []

end Stage2246

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2245.overrides,Stage2245.pieces⟩,Stage2245.quadraticRuns⟩,Stage2245.fullRuns⟩, ⟨⟨⟨Stage2246.overrides,Stage2246.pieces⟩,Stage2246.quadraticRuns⟩,Stage2246.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2246 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7465 (ordinaryHeadBands% 7465,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2244 Rebate800OrdinaryScanReads2242To2244.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2244<headSlot k) (high : headSlot k≤2246) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2245 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2246 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2245=7465 by decide +kernel] at lower
  rw [show firstHeadScore 2246=7473 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7465≤k := lower.trans starts
  have beforeEnd : k<7481 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2244 2246
    Rebate800OrdinaryScanReads2242To2244.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2244To2246

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2246To2248

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2247

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13095,.truncation 2⟩, ⟨13111,.fallback⟩, ⟨26457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19387,.truncation 1⟩, ⟨19776,.neighbor⟩, ⟨20576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13095,13111)]
  | _, _ => []

end Stage2247

namespace Stage2248

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13071,.truncation 2⟩, ⟨13087,.fallback⟩, ⟨26449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19371,.truncation 1⟩, ⟨19760,.neighbor⟩, ⟨20560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13071,13087)]
  | _, _ => []

end Stage2248

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2247.overrides,Stage2247.pieces⟩,Stage2247.quadraticRuns⟩,Stage2247.fullRuns⟩, ⟨⟨⟨Stage2248.overrides,Stage2248.pieces⟩,Stage2248.quadraticRuns⟩,Stage2248.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2248 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7481 (ordinaryHeadBands% 7481,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2246 Rebate800OrdinaryScanReads2244To2246.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2246<headSlot k) (high : headSlot k≤2248) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2247 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2248 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2247=7481 by decide +kernel] at lower
  rw [show firstHeadScore 2248=7489 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7481≤k := lower.trans starts
  have beforeEnd : k<7497 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2246 2248
    Rebate800OrdinaryScanReads2244To2246.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2246To2248

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2248To2250

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2249

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13047,.truncation 2⟩, ⟨13063,.fallback⟩, ⟨26441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19355,.truncation 1⟩, ⟨19744,.neighbor⟩, ⟨20544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13047,13063)]
  | _, _ => []

end Stage2249

namespace Stage2250

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13023,.truncation 2⟩, ⟨13039,.fallback⟩, ⟨26433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19339,.truncation 1⟩, ⟨19728,.neighbor⟩, ⟨20528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13023,13039)]
  | _, _ => []

end Stage2250

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2249.overrides,Stage2249.pieces⟩,Stage2249.quadraticRuns⟩,Stage2249.fullRuns⟩, ⟨⟨⟨Stage2250.overrides,Stage2250.pieces⟩,Stage2250.quadraticRuns⟩,Stage2250.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2250 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7497 (ordinaryHeadBands% 7497,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2248 Rebate800OrdinaryScanReads2246To2248.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2248<headSlot k) (high : headSlot k≤2250) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2249 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2250 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2249=7497 by decide +kernel] at lower
  rw [show firstHeadScore 2250=7505 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7497≤k := lower.trans starts
  have beforeEnd : k<7513 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2248 2250
    Rebate800OrdinaryScanReads2246To2248.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2248To2250

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2250To2252

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2251

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12999,.truncation 2⟩, ⟨13015,.fallback⟩, ⟨26425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19323,.truncation 1⟩, ⟨19712,.neighbor⟩, ⟨20512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12999,13015)]
  | _, _ => []

end Stage2251

namespace Stage2252

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12975,.truncation 2⟩, ⟨12991,.fallback⟩, ⟨26417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19307,.truncation 1⟩, ⟨19696,.neighbor⟩, ⟨20496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12975,12991)]
  | _, _ => []

end Stage2252

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2251.overrides,Stage2251.pieces⟩,Stage2251.quadraticRuns⟩,Stage2251.fullRuns⟩, ⟨⟨⟨Stage2252.overrides,Stage2252.pieces⟩,Stage2252.quadraticRuns⟩,Stage2252.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2252 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7513 (ordinaryHeadBands% 7513,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2250 Rebate800OrdinaryScanReads2248To2250.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2250<headSlot k) (high : headSlot k≤2252) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2251 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2252 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2251=7513 by decide +kernel] at lower
  rw [show firstHeadScore 2252=7521 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7513≤k := lower.trans starts
  have beforeEnd : k<7529 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2250 2252
    Rebate800OrdinaryScanReads2248To2250.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2250To2252

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2252To2254

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2253

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12951,.truncation 2⟩, ⟨12967,.fallback⟩, ⟨26409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19291,.truncation 1⟩, ⟨19680,.neighbor⟩, ⟨20480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12951,12967)]
  | _, _ => []

end Stage2253

namespace Stage2254

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12927,.truncation 2⟩, ⟨12943,.fallback⟩, ⟨26401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19275,.truncation 1⟩, ⟨19664,.neighbor⟩, ⟨20464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12927,12943)]
  | _, _ => []

end Stage2254

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2253.overrides,Stage2253.pieces⟩,Stage2253.quadraticRuns⟩,Stage2253.fullRuns⟩, ⟨⟨⟨Stage2254.overrides,Stage2254.pieces⟩,Stage2254.quadraticRuns⟩,Stage2254.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2254 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7529 (ordinaryHeadBands% 7529,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2252 Rebate800OrdinaryScanReads2250To2252.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2252<headSlot k) (high : headSlot k≤2254) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2253 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2254 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2253=7529 by decide +kernel] at lower
  rw [show firstHeadScore 2254=7537 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7529≤k := lower.trans starts
  have beforeEnd : k<7545 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2252 2254
    Rebate800OrdinaryScanReads2250To2252.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2252To2254

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2254To2256

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2255

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12903,.truncation 2⟩, ⟨12919,.fallback⟩, ⟨26393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19259,.truncation 1⟩, ⟨19648,.neighbor⟩, ⟨20448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12903,12919)]
  | _, _ => []

end Stage2255

namespace Stage2256

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12879,.truncation 2⟩, ⟨12895,.fallback⟩, ⟨26385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19243,.truncation 1⟩, ⟨19632,.neighbor⟩, ⟨20432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12879,12895)]
  | _, _ => []

end Stage2256

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2255.overrides,Stage2255.pieces⟩,Stage2255.quadraticRuns⟩,Stage2255.fullRuns⟩, ⟨⟨⟨Stage2256.overrides,Stage2256.pieces⟩,Stage2256.quadraticRuns⟩,Stage2256.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2256 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7545 (ordinaryHeadBands% 7545,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2254 Rebate800OrdinaryScanReads2252To2254.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2254<headSlot k) (high : headSlot k≤2256) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2255 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2256 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2255=7545 by decide +kernel] at lower
  rw [show firstHeadScore 2256=7553 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7545≤k := lower.trans starts
  have beforeEnd : k<7561 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2254 2256
    Rebate800OrdinaryScanReads2252To2254.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2254To2256

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2256To2258

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2257

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12855,.truncation 2⟩, ⟨12871,.fallback⟩, ⟨26377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19227,.truncation 1⟩, ⟨19616,.neighbor⟩, ⟨20416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12855,12871)]
  | _, _ => []

end Stage2257

namespace Stage2258

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12831,.truncation 2⟩, ⟨12847,.fallback⟩, ⟨26369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19211,.truncation 1⟩, ⟨19600,.neighbor⟩, ⟨20400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12831,12847)]
  | _, _ => []

end Stage2258

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2257.overrides,Stage2257.pieces⟩,Stage2257.quadraticRuns⟩,Stage2257.fullRuns⟩, ⟨⟨⟨Stage2258.overrides,Stage2258.pieces⟩,Stage2258.quadraticRuns⟩,Stage2258.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2258 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7561 (ordinaryHeadBands% 7561,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2256 Rebate800OrdinaryScanReads2254To2256.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2256<headSlot k) (high : headSlot k≤2258) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2257 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2258 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2257=7561 by decide +kernel] at lower
  rw [show firstHeadScore 2258=7569 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7561≤k := lower.trans starts
  have beforeEnd : k<7577 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2256 2258
    Rebate800OrdinaryScanReads2254To2256.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2256To2258

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2258To2260

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2259

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12807,.truncation 2⟩, ⟨12823,.fallback⟩, ⟨26361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19195,.truncation 1⟩, ⟨19584,.neighbor⟩, ⟨20384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12807,12823)]
  | _, _ => []

end Stage2259

namespace Stage2260

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12783,.truncation 2⟩, ⟨12799,.fallback⟩, ⟨26353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19179,.truncation 1⟩, ⟨19568,.neighbor⟩, ⟨20368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12783,12799)]
  | _, _ => []

end Stage2260

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2259.overrides,Stage2259.pieces⟩,Stage2259.quadraticRuns⟩,Stage2259.fullRuns⟩, ⟨⟨⟨Stage2260.overrides,Stage2260.pieces⟩,Stage2260.quadraticRuns⟩,Stage2260.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2260 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7577 (ordinaryHeadBands% 7577,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2258 Rebate800OrdinaryScanReads2256To2258.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2258<headSlot k) (high : headSlot k≤2260) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2259 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2260 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2259=7577 by decide +kernel] at lower
  rw [show firstHeadScore 2260=7585 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7577≤k := lower.trans starts
  have beforeEnd : k<7593 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2258 2260
    Rebate800OrdinaryScanReads2256To2258.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2258To2260

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2260To2262

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2261

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12759,.truncation 2⟩, ⟨12775,.fallback⟩, ⟨26345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19163,.truncation 1⟩, ⟨19552,.neighbor⟩, ⟨20352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12759,12775)]
  | _, _ => []

end Stage2261

namespace Stage2262

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12735,.truncation 2⟩, ⟨12751,.fallback⟩, ⟨26337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19147,.truncation 1⟩, ⟨19536,.neighbor⟩, ⟨20336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12735,12751)]
  | _, _ => []

end Stage2262

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2261.overrides,Stage2261.pieces⟩,Stage2261.quadraticRuns⟩,Stage2261.fullRuns⟩, ⟨⟨⟨Stage2262.overrides,Stage2262.pieces⟩,Stage2262.quadraticRuns⟩,Stage2262.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2262 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7593 (ordinaryHeadBands% 7593,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2260 Rebate800OrdinaryScanReads2258To2260.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2260<headSlot k) (high : headSlot k≤2262) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2261 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2262 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2261=7593 by decide +kernel] at lower
  rw [show firstHeadScore 2262=7601 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7593≤k := lower.trans starts
  have beforeEnd : k<7609 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2260 2262
    Rebate800OrdinaryScanReads2258To2260.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2260To2262

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2262To2264

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2263

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12711,.truncation 2⟩, ⟨12727,.fallback⟩, ⟨26329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19131,.truncation 1⟩, ⟨19520,.neighbor⟩, ⟨20320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12711,12727)]
  | _, _ => []

end Stage2263

namespace Stage2264

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12687,.truncation 2⟩, ⟨12703,.fallback⟩, ⟨26321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19115,.truncation 1⟩, ⟨19504,.neighbor⟩, ⟨20304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12687,12703)]
  | _, _ => []

end Stage2264

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2263.overrides,Stage2263.pieces⟩,Stage2263.quadraticRuns⟩,Stage2263.fullRuns⟩, ⟨⟨⟨Stage2264.overrides,Stage2264.pieces⟩,Stage2264.quadraticRuns⟩,Stage2264.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2264.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7609 (ordinaryHeadBands% 7609,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2262 Rebate800OrdinaryScanReads2260To2262.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2262<headSlot k) (high : headSlot k≤2264) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2263 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2264 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2263=7609 by decide +kernel] at lower
  rw [show firstHeadScore 2264=7617 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7609≤k := lower.trans starts
  have beforeEnd : k<7625 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2262 2264
    Rebate800OrdinaryScanReads2260To2262.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2262To2264

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2232To2264

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2232 2264 Rebate800OrdinaryBoundary2232.packed Rebate800OrdinaryBoundary2264.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads2232To2234.block).append Rebate800OrdinaryScanReads2234To2236.block).append Rebate800OrdinaryScanReads2236To2238.block).append Rebate800OrdinaryScanReads2238To2240.block).append Rebate800OrdinaryScanReads2240To2242.block).append Rebate800OrdinaryScanReads2242To2244.block).append Rebate800OrdinaryScanReads2244To2246.block).append Rebate800OrdinaryScanReads2246To2248.block).append Rebate800OrdinaryScanReads2248To2250.block).append Rebate800OrdinaryScanReads2250To2252.block).append Rebate800OrdinaryScanReads2252To2254.block).append Rebate800OrdinaryScanReads2254To2256.block).append Rebate800OrdinaryScanReads2256To2258.block).append Rebate800OrdinaryScanReads2258To2260.block).append Rebate800OrdinaryScanReads2260To2262.block).append Rebate800OrdinaryScanReads2262To2264.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2232To2264
