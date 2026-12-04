import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2264
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2296

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2264To2266

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2265

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12663,.truncation 2⟩, ⟨12679,.fallback⟩, ⟨26313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19099,.truncation 1⟩, ⟨19488,.neighbor⟩, ⟨20288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12663,12679)]
  | _, _ => []

end Stage2265

namespace Stage2266

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12639,.truncation 2⟩, ⟨12655,.fallback⟩, ⟨26305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19083,.truncation 1⟩, ⟨19472,.neighbor⟩, ⟨20272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12639,12655)]
  | _, _ => []

end Stage2266

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2265.overrides,Stage2265.pieces⟩,Stage2265.quadraticRuns⟩,Stage2265.fullRuns⟩, ⟨⟨⟨Stage2266.overrides,Stage2266.pieces⟩,Stage2266.quadraticRuns⟩,Stage2266.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2266 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7625 (ordinaryHeadBands% 7625,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2264 Rebate800OrdinaryBoundary2264.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2264<headSlot k) (high : headSlot k≤2266) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2265 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2266 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2265=7625 by decide +kernel] at lower
  rw [show firstHeadScore 2266=7633 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7625≤k := lower.trans starts
  have beforeEnd : k<7641 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2264 2266
    Rebate800OrdinaryBoundary2264.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2264To2266

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2266To2268

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2267

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12615,.truncation 2⟩, ⟨12631,.fallback⟩, ⟨26297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19067,.truncation 1⟩, ⟨19456,.neighbor⟩, ⟨20256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12615,12631)]
  | _, _ => []

end Stage2267

namespace Stage2268

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12591,.truncation 2⟩, ⟨12607,.fallback⟩, ⟨26289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19051,.truncation 1⟩, ⟨19440,.neighbor⟩, ⟨20240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12591,12607)]
  | _, _ => []

end Stage2268

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2267.overrides,Stage2267.pieces⟩,Stage2267.quadraticRuns⟩,Stage2267.fullRuns⟩, ⟨⟨⟨Stage2268.overrides,Stage2268.pieces⟩,Stage2268.quadraticRuns⟩,Stage2268.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2268 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7641 (ordinaryHeadBands% 7641,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2266 Rebate800OrdinaryScanReads2264To2266.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2266<headSlot k) (high : headSlot k≤2268) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2267 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2268 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2267=7641 by decide +kernel] at lower
  rw [show firstHeadScore 2268=7649 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7641≤k := lower.trans starts
  have beforeEnd : k<7657 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2266 2268
    Rebate800OrdinaryScanReads2264To2266.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2266To2268

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2268To2270

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2269

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12567,.truncation 2⟩, ⟨12583,.fallback⟩, ⟨26281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19035,.truncation 1⟩, ⟨19424,.neighbor⟩, ⟨20224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12567,12583)]
  | _, _ => []

end Stage2269

namespace Stage2270

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12543,.truncation 2⟩, ⟨12559,.fallback⟩, ⟨26273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19019,.truncation 1⟩, ⟨19408,.neighbor⟩, ⟨20208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12543,12559)]
  | _, _ => []

end Stage2270

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2269.overrides,Stage2269.pieces⟩,Stage2269.quadraticRuns⟩,Stage2269.fullRuns⟩, ⟨⟨⟨Stage2270.overrides,Stage2270.pieces⟩,Stage2270.quadraticRuns⟩,Stage2270.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2270 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7657 (ordinaryHeadBands% 7657,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2268 Rebate800OrdinaryScanReads2266To2268.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2268<headSlot k) (high : headSlot k≤2270) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2269 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2270 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2269=7657 by decide +kernel] at lower
  rw [show firstHeadScore 2270=7665 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7657≤k := lower.trans starts
  have beforeEnd : k<7673 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2268 2270
    Rebate800OrdinaryScanReads2266To2268.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2268To2270

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2270To2272

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2271

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12519,.truncation 2⟩, ⟨12535,.fallback⟩, ⟨26265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19003,.truncation 1⟩, ⟨19392,.neighbor⟩, ⟨20192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12519,12535)]
  | _, _ => []

end Stage2271

namespace Stage2272

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12495,.truncation 2⟩, ⟨12511,.fallback⟩, ⟨26257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18987,.truncation 1⟩, ⟨19376,.neighbor⟩, ⟨20176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12495,12511)]
  | _, _ => []

end Stage2272

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2271.overrides,Stage2271.pieces⟩,Stage2271.quadraticRuns⟩,Stage2271.fullRuns⟩, ⟨⟨⟨Stage2272.overrides,Stage2272.pieces⟩,Stage2272.quadraticRuns⟩,Stage2272.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2272 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7673 (ordinaryHeadBands% 7673,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2270 Rebate800OrdinaryScanReads2268To2270.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2270<headSlot k) (high : headSlot k≤2272) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2271 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2272 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2271=7673 by decide +kernel] at lower
  rw [show firstHeadScore 2272=7681 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7673≤k := lower.trans starts
  have beforeEnd : k<7689 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2270 2272
    Rebate800OrdinaryScanReads2268To2270.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2270To2272

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2272To2274

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2273

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12471,.truncation 2⟩, ⟨12487,.fallback⟩, ⟨26249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18971,.truncation 1⟩, ⟨19360,.neighbor⟩, ⟨20160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12471,12487)]
  | _, _ => []

end Stage2273

namespace Stage2274

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12447,.truncation 2⟩, ⟨12463,.fallback⟩, ⟨26241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18955,.truncation 1⟩, ⟨19344,.neighbor⟩, ⟨20144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12447,12463)]
  | _, _ => []

end Stage2274

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2273.overrides,Stage2273.pieces⟩,Stage2273.quadraticRuns⟩,Stage2273.fullRuns⟩, ⟨⟨⟨Stage2274.overrides,Stage2274.pieces⟩,Stage2274.quadraticRuns⟩,Stage2274.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2274 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7689 (ordinaryHeadBands% 7689,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2272 Rebate800OrdinaryScanReads2270To2272.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2272<headSlot k) (high : headSlot k≤2274) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2273 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2274 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2273=7689 by decide +kernel] at lower
  rw [show firstHeadScore 2274=7697 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7689≤k := lower.trans starts
  have beforeEnd : k<7705 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2272 2274
    Rebate800OrdinaryScanReads2270To2272.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2272To2274

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2274To2276

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2275

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12423,.truncation 2⟩, ⟨12439,.fallback⟩, ⟨26233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18939,.truncation 1⟩, ⟨19328,.neighbor⟩, ⟨20128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12423,12439)]
  | _, _ => []

end Stage2275

namespace Stage2276

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12399,.truncation 2⟩, ⟨12415,.fallback⟩, ⟨26225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18923,.truncation 1⟩, ⟨19312,.neighbor⟩, ⟨20112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12399,12415)]
  | _, _ => []

end Stage2276

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2275.overrides,Stage2275.pieces⟩,Stage2275.quadraticRuns⟩,Stage2275.fullRuns⟩, ⟨⟨⟨Stage2276.overrides,Stage2276.pieces⟩,Stage2276.quadraticRuns⟩,Stage2276.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2276 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7705 (ordinaryHeadBands% 7705,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2274 Rebate800OrdinaryScanReads2272To2274.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2274<headSlot k) (high : headSlot k≤2276) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2275 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2276 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2275=7705 by decide +kernel] at lower
  rw [show firstHeadScore 2276=7713 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7705≤k := lower.trans starts
  have beforeEnd : k<7721 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2274 2276
    Rebate800OrdinaryScanReads2272To2274.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2274To2276

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2276To2278

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2277

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12375,.truncation 2⟩, ⟨12391,.fallback⟩, ⟨26217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18907,.truncation 1⟩, ⟨19296,.neighbor⟩, ⟨20096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12375,12391)]
  | _, _ => []

end Stage2277

namespace Stage2278

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12351,.truncation 2⟩, ⟨12367,.fallback⟩, ⟨26209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18891,.truncation 1⟩, ⟨19280,.neighbor⟩, ⟨20080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12351,12367)]
  | _, _ => []

end Stage2278

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2277.overrides,Stage2277.pieces⟩,Stage2277.quadraticRuns⟩,Stage2277.fullRuns⟩, ⟨⟨⟨Stage2278.overrides,Stage2278.pieces⟩,Stage2278.quadraticRuns⟩,Stage2278.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2278 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7721 (ordinaryHeadBands% 7721,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2276 Rebate800OrdinaryScanReads2274To2276.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2276<headSlot k) (high : headSlot k≤2278) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2277 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2278 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2277=7721 by decide +kernel] at lower
  rw [show firstHeadScore 2278=7729 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7721≤k := lower.trans starts
  have beforeEnd : k<7737 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2276 2278
    Rebate800OrdinaryScanReads2274To2276.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2276To2278

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2278To2280

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2279

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12327,.truncation 2⟩, ⟨12343,.fallback⟩, ⟨26201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18875,.truncation 1⟩, ⟨19264,.neighbor⟩, ⟨20064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12327,12343)]
  | _, _ => []

end Stage2279

namespace Stage2280

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12303,.truncation 2⟩, ⟨12319,.fallback⟩, ⟨26193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18859,.truncation 1⟩, ⟨19248,.neighbor⟩, ⟨20048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12303,12319)]
  | _, _ => []

end Stage2280

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2279.overrides,Stage2279.pieces⟩,Stage2279.quadraticRuns⟩,Stage2279.fullRuns⟩, ⟨⟨⟨Stage2280.overrides,Stage2280.pieces⟩,Stage2280.quadraticRuns⟩,Stage2280.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2280 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7737 (ordinaryHeadBands% 7737,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2278 Rebate800OrdinaryScanReads2276To2278.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2278<headSlot k) (high : headSlot k≤2280) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2279 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2280 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2279=7737 by decide +kernel] at lower
  rw [show firstHeadScore 2280=7745 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7737≤k := lower.trans starts
  have beforeEnd : k<7753 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2278 2280
    Rebate800OrdinaryScanReads2276To2278.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2278To2280

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2280To2282

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2281

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12279,.truncation 2⟩, ⟨12295,.fallback⟩, ⟨26185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18842,.truncation 1⟩, ⟨19232,.neighbor⟩, ⟨20032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12279,12295)]
  | _, _ => []

end Stage2281

namespace Stage2282

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12255,.truncation 2⟩, ⟨12271,.fallback⟩, ⟨26177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18826,.truncation 1⟩, ⟨19216,.neighbor⟩, ⟨20016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12255,12271)]
  | _, _ => []

end Stage2282

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2281.overrides,Stage2281.pieces⟩,Stage2281.quadraticRuns⟩,Stage2281.fullRuns⟩, ⟨⟨⟨Stage2282.overrides,Stage2282.pieces⟩,Stage2282.quadraticRuns⟩,Stage2282.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2282 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7753 (ordinaryHeadBands% 7753,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2280 Rebate800OrdinaryScanReads2278To2280.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2280<headSlot k) (high : headSlot k≤2282) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2281 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2282 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2281=7753 by decide +kernel] at lower
  rw [show firstHeadScore 2282=7761 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7753≤k := lower.trans starts
  have beforeEnd : k<7769 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2280 2282
    Rebate800OrdinaryScanReads2278To2280.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2280To2282

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2282To2284

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2283

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12231,.truncation 2⟩, ⟨12247,.fallback⟩, ⟨26169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18810,.truncation 1⟩, ⟨19200,.neighbor⟩, ⟨20000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12231,12247)]
  | _, _ => []

end Stage2283

namespace Stage2284

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12207,.truncation 2⟩, ⟨12223,.fallback⟩, ⟨26161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18794,.truncation 1⟩, ⟨19184,.neighbor⟩, ⟨19984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12207,12223)]
  | _, _ => []

end Stage2284

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2283.overrides,Stage2283.pieces⟩,Stage2283.quadraticRuns⟩,Stage2283.fullRuns⟩, ⟨⟨⟨Stage2284.overrides,Stage2284.pieces⟩,Stage2284.quadraticRuns⟩,Stage2284.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2284 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7769 (ordinaryHeadBands% 7769,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2282 Rebate800OrdinaryScanReads2280To2282.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2282<headSlot k) (high : headSlot k≤2284) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2283 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2284 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2283=7769 by decide +kernel] at lower
  rw [show firstHeadScore 2284=7777 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7769≤k := lower.trans starts
  have beforeEnd : k<7785 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2282 2284
    Rebate800OrdinaryScanReads2280To2282.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2282To2284

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2284To2286

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2285

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12183,.truncation 2⟩, ⟨12199,.fallback⟩, ⟨26153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18778,.truncation 1⟩, ⟨19168,.neighbor⟩, ⟨19968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12183,12199)]
  | _, _ => []

end Stage2285

namespace Stage2286

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12159,.truncation 2⟩, ⟨12175,.fallback⟩, ⟨26145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18762,.truncation 1⟩, ⟨19152,.neighbor⟩, ⟨19952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12159,12175)]
  | _, _ => []

end Stage2286

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2285.overrides,Stage2285.pieces⟩,Stage2285.quadraticRuns⟩,Stage2285.fullRuns⟩, ⟨⟨⟨Stage2286.overrides,Stage2286.pieces⟩,Stage2286.quadraticRuns⟩,Stage2286.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2286 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7785 (ordinaryHeadBands% 7785,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2284 Rebate800OrdinaryScanReads2282To2284.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2284<headSlot k) (high : headSlot k≤2286) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2285 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2286 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2285=7785 by decide +kernel] at lower
  rw [show firstHeadScore 2286=7793 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7785≤k := lower.trans starts
  have beforeEnd : k<7801 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2284 2286
    Rebate800OrdinaryScanReads2282To2284.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2284To2286

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2286To2288

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2287

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12135,.truncation 2⟩, ⟨12151,.fallback⟩, ⟨26137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18746,.truncation 1⟩, ⟨19136,.neighbor⟩, ⟨19936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12135,12151)]
  | _, _ => []

end Stage2287

namespace Stage2288

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12111,.truncation 2⟩, ⟨12127,.fallback⟩, ⟨26129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18730,.truncation 1⟩, ⟨19120,.neighbor⟩, ⟨19920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12111,12127)]
  | _, _ => []

end Stage2288

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2287.overrides,Stage2287.pieces⟩,Stage2287.quadraticRuns⟩,Stage2287.fullRuns⟩, ⟨⟨⟨Stage2288.overrides,Stage2288.pieces⟩,Stage2288.quadraticRuns⟩,Stage2288.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2288 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7801 (ordinaryHeadBands% 7801,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2286 Rebate800OrdinaryScanReads2284To2286.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2286<headSlot k) (high : headSlot k≤2288) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2287 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2288 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2287=7801 by decide +kernel] at lower
  rw [show firstHeadScore 2288=7809 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7801≤k := lower.trans starts
  have beforeEnd : k<7817 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2286 2288
    Rebate800OrdinaryScanReads2284To2286.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2286To2288

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2288To2290

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2289

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12087,.truncation 2⟩, ⟨12103,.fallback⟩, ⟨26121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18714,.truncation 1⟩, ⟨19104,.neighbor⟩, ⟨19904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12087,12103)]
  | _, _ => []

end Stage2289

namespace Stage2290

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12063,.truncation 2⟩, ⟨12079,.fallback⟩, ⟨26113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18698,.truncation 1⟩, ⟨19088,.neighbor⟩, ⟨19888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12063,12079)]
  | _, _ => []

end Stage2290

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2289.overrides,Stage2289.pieces⟩,Stage2289.quadraticRuns⟩,Stage2289.fullRuns⟩, ⟨⟨⟨Stage2290.overrides,Stage2290.pieces⟩,Stage2290.quadraticRuns⟩,Stage2290.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2290 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7817 (ordinaryHeadBands% 7817,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2288 Rebate800OrdinaryScanReads2286To2288.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2288<headSlot k) (high : headSlot k≤2290) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2289 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2290 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2289=7817 by decide +kernel] at lower
  rw [show firstHeadScore 2290=7825 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7817≤k := lower.trans starts
  have beforeEnd : k<7833 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2288 2290
    Rebate800OrdinaryScanReads2286To2288.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2288To2290

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2290To2292

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2291

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12039,.truncation 2⟩, ⟨12055,.fallback⟩, ⟨26105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18682,.truncation 1⟩, ⟨19072,.neighbor⟩, ⟨19872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12039,12055)]
  | _, _ => []

end Stage2291

namespace Stage2292

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12015,.truncation 2⟩, ⟨12031,.fallback⟩, ⟨26097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18666,.truncation 1⟩, ⟨19056,.neighbor⟩, ⟨19856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(12015,12031)]
  | _, _ => []

end Stage2292

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2291.overrides,Stage2291.pieces⟩,Stage2291.quadraticRuns⟩,Stage2291.fullRuns⟩, ⟨⟨⟨Stage2292.overrides,Stage2292.pieces⟩,Stage2292.quadraticRuns⟩,Stage2292.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2292 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7833 (ordinaryHeadBands% 7833,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2290 Rebate800OrdinaryScanReads2288To2290.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2290<headSlot k) (high : headSlot k≤2292) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2291 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2292 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2291=7833 by decide +kernel] at lower
  rw [show firstHeadScore 2292=7841 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7833≤k := lower.trans starts
  have beforeEnd : k<7849 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2290 2292
    Rebate800OrdinaryScanReads2288To2290.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2290To2292

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2292To2294

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2293

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11991,.truncation 2⟩, ⟨12007,.fallback⟩, ⟨26089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18650,.truncation 1⟩, ⟨19040,.neighbor⟩, ⟨19840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11991,12007)]
  | _, _ => []

end Stage2293

namespace Stage2294

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11967,.truncation 2⟩, ⟨11983,.fallback⟩, ⟨26081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18634,.truncation 1⟩, ⟨19024,.neighbor⟩, ⟨19824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11967,11983)]
  | _, _ => []

end Stage2294

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2293.overrides,Stage2293.pieces⟩,Stage2293.quadraticRuns⟩,Stage2293.fullRuns⟩, ⟨⟨⟨Stage2294.overrides,Stage2294.pieces⟩,Stage2294.quadraticRuns⟩,Stage2294.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2294 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7849 (ordinaryHeadBands% 7849,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2292 Rebate800OrdinaryScanReads2290To2292.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2292<headSlot k) (high : headSlot k≤2294) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2293 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2294 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2293=7849 by decide +kernel] at lower
  rw [show firstHeadScore 2294=7857 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7849≤k := lower.trans starts
  have beforeEnd : k<7865 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2292 2294
    Rebate800OrdinaryScanReads2290To2292.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2292To2294

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2294To2296

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2295

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11943,.truncation 2⟩, ⟨11959,.fallback⟩, ⟨26073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨19008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18618,.truncation 1⟩, ⟨19008,.neighbor⟩, ⟨19808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11943,11959)]
  | _, _ => []

end Stage2295

namespace Stage2296

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11919,.truncation 2⟩, ⟨11935,.fallback⟩, ⟨26065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18602,.truncation 1⟩, ⟨18992,.neighbor⟩, ⟨19792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(11919,11935)]
  | _, _ => []

end Stage2296

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2295.overrides,Stage2295.pieces⟩,Stage2295.quadraticRuns⟩,Stage2295.fullRuns⟩, ⟨⟨⟨Stage2296.overrides,Stage2296.pieces⟩,Stage2296.quadraticRuns⟩,Stage2296.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2296.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7865 (ordinaryHeadBands% 7865,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2294 Rebate800OrdinaryScanReads2292To2294.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2294<headSlot k) (high : headSlot k≤2296) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2295 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2296 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2295=7865 by decide +kernel] at lower
  rw [show firstHeadScore 2296=7873 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7865≤k := lower.trans starts
  have beforeEnd : k<7881 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2294 2296
    Rebate800OrdinaryScanReads2292To2294.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2294To2296

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2264To2296

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2264 2296 Rebate800OrdinaryBoundary2264.packed Rebate800OrdinaryBoundary2296.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads2264To2266.block).append Rebate800OrdinaryScanReads2266To2268.block).append Rebate800OrdinaryScanReads2268To2270.block).append Rebate800OrdinaryScanReads2270To2272.block).append Rebate800OrdinaryScanReads2272To2274.block).append Rebate800OrdinaryScanReads2274To2276.block).append Rebate800OrdinaryScanReads2276To2278.block).append Rebate800OrdinaryScanReads2278To2280.block).append Rebate800OrdinaryScanReads2280To2282.block).append Rebate800OrdinaryScanReads2282To2284.block).append Rebate800OrdinaryScanReads2284To2286.block).append Rebate800OrdinaryScanReads2286To2288.block).append Rebate800OrdinaryScanReads2288To2290.block).append Rebate800OrdinaryScanReads2290To2292.block).append Rebate800OrdinaryScanReads2292To2294.block).append Rebate800OrdinaryScanReads2294To2296.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2264To2296
