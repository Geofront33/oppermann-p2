import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2200
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2232

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2200To2202

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2201

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14199,.truncation 2⟩, ⟨15015,.fallback⟩, ⟨26825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7886,.truncation 3⟩, ⟨20512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14999,.truncation 2⟩, ⟨15015,.fallback⟩, ⟨27625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20124,.truncation 1⟩, ⟨20512,.neighbor⟩, ⟨21312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14199,15015)]
  | 1, true => [(14999,15015)]
  | _, _ => []

end Stage2201

namespace Stage2202

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14175,.truncation 2⟩, ⟨14191,.fallback⟩, ⟨14218,.truncation 0⟩, ⟨14991,.fallback⟩, ⟨26817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7854,.truncation 3⟩, ⟨20496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14975,.truncation 2⟩, ⟨14991,.fallback⟩, ⟨27617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20108,.truncation 1⟩, ⟨20496,.neighbor⟩, ⟨21296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14175,14191), (14218,14991)]
  | 1, true => [(14975,14991)]
  | _, _ => []

end Stage2202

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2201.overrides,Stage2201.pieces⟩,Stage2201.quadraticRuns⟩,Stage2201.fullRuns⟩, ⟨⟨⟨Stage2202.overrides,Stage2202.pieces⟩,Stage2202.quadraticRuns⟩,Stage2202.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2202 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7113 (ordinaryHeadBands% 7113,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2200 Rebate800OrdinaryBoundary2200.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2200<headSlot k) (high : headSlot k≤2202) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2201 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2202 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2201=7113 by decide +kernel] at lower
  rw [show firstHeadScore 2202=7121 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7113≤k := lower.trans starts
  have beforeEnd : k<7129 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2200 2202
    Rebate800OrdinaryBoundary2200.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2200To2202

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2202To2204

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2203

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14151,.truncation 2⟩, ⟨14167,.fallback⟩, ⟨14234,.truncation 0⟩, ⟨14967,.fallback⟩, ⟨26809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7822,.truncation 3⟩, ⟨20480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14951,.truncation 2⟩, ⟨14967,.fallback⟩, ⟨27609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20092,.truncation 1⟩, ⟨20480,.neighbor⟩, ⟨21280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14151,14167), (14234,14967)]
  | 1, true => [(14951,14967)]
  | _, _ => []

end Stage2203

namespace Stage2204

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14127,.truncation 2⟩, ⟨14143,.fallback⟩, ⟨14250,.truncation 0⟩, ⟨14943,.fallback⟩, ⟨26801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7790,.truncation 3⟩, ⟨20464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14927,.truncation 2⟩, ⟨14943,.fallback⟩, ⟨27601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20076,.truncation 1⟩, ⟨20464,.neighbor⟩, ⟨21264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14127,14143), (14250,14943)]
  | 1, true => [(14927,14943)]
  | _, _ => []

end Stage2204

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2203.overrides,Stage2203.pieces⟩,Stage2203.quadraticRuns⟩,Stage2203.fullRuns⟩, ⟨⟨⟨Stage2204.overrides,Stage2204.pieces⟩,Stage2204.quadraticRuns⟩,Stage2204.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2204 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7129 (ordinaryHeadBands% 7129,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2202 Rebate800OrdinaryScanReads2200To2202.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2202<headSlot k) (high : headSlot k≤2204) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2203 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2204 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2203=7129 by decide +kernel] at lower
  rw [show firstHeadScore 2204=7137 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7129≤k := lower.trans starts
  have beforeEnd : k<7145 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2202 2204
    Rebate800OrdinaryScanReads2200To2202.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2202To2204

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2204To2206

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2205

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14103,.truncation 2⟩, ⟨14119,.fallback⟩, ⟨14266,.truncation 0⟩, ⟨14919,.fallback⟩, ⟨26793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7758,.truncation 3⟩, ⟨20448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14903,.truncation 2⟩, ⟨14919,.fallback⟩, ⟨27593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20060,.truncation 1⟩, ⟨20448,.neighbor⟩, ⟨21248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14103,14119), (14266,14919)]
  | 1, true => [(14903,14919)]
  | _, _ => []

end Stage2205

namespace Stage2206

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14079,.truncation 2⟩, ⟨14095,.fallback⟩, ⟨14282,.truncation 0⟩, ⟨14895,.fallback⟩, ⟨26785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7726,.truncation 3⟩, ⟨20432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14879,.truncation 2⟩, ⟨14895,.fallback⟩, ⟨27585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20044,.truncation 1⟩, ⟨20432,.neighbor⟩, ⟨21232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14079,14095), (14282,14895)]
  | 1, true => [(14879,14895)]
  | _, _ => []

end Stage2206

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2205.overrides,Stage2205.pieces⟩,Stage2205.quadraticRuns⟩,Stage2205.fullRuns⟩, ⟨⟨⟨Stage2206.overrides,Stage2206.pieces⟩,Stage2206.quadraticRuns⟩,Stage2206.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2206 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7145 (ordinaryHeadBands% 7145,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2204 Rebate800OrdinaryScanReads2202To2204.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2204<headSlot k) (high : headSlot k≤2206) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2205 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2206 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2205=7145 by decide +kernel] at lower
  rw [show firstHeadScore 2206=7153 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7145≤k := lower.trans starts
  have beforeEnd : k<7161 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2204 2206
    Rebate800OrdinaryScanReads2202To2204.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2204To2206

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2206To2208

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2207

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14055,.truncation 2⟩, ⟨14071,.fallback⟩, ⟨14298,.truncation 0⟩, ⟨14871,.fallback⟩, ⟨26777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7694,.truncation 3⟩, ⟨20416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14855,.truncation 2⟩, ⟨14871,.fallback⟩, ⟨27577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20028,.truncation 1⟩, ⟨20416,.neighbor⟩, ⟨21216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14055,14071), (14298,14871)]
  | 1, true => [(14855,14871)]
  | _, _ => []

end Stage2207

namespace Stage2208

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14031,.truncation 2⟩, ⟨14047,.fallback⟩, ⟨14314,.truncation 0⟩, ⟨14847,.fallback⟩, ⟨26769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7662,.truncation 3⟩, ⟨20400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14831,.truncation 2⟩, ⟨14847,.fallback⟩, ⟨27569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20012,.truncation 1⟩, ⟨20400,.neighbor⟩, ⟨21200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14031,14047), (14314,14847)]
  | 1, true => [(14831,14847)]
  | _, _ => []

end Stage2208

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2207.overrides,Stage2207.pieces⟩,Stage2207.quadraticRuns⟩,Stage2207.fullRuns⟩, ⟨⟨⟨Stage2208.overrides,Stage2208.pieces⟩,Stage2208.quadraticRuns⟩,Stage2208.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2208 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7161 (ordinaryHeadBands% 7161,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2206 Rebate800OrdinaryScanReads2204To2206.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2206<headSlot k) (high : headSlot k≤2208) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2207 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2208 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2207=7161 by decide +kernel] at lower
  rw [show firstHeadScore 2208=7169 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7161≤k := lower.trans starts
  have beforeEnd : k<7177 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2206 2208
    Rebate800OrdinaryScanReads2204To2206.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2206To2208

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2208To2210

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2209

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨14007,.truncation 2⟩, ⟨14023,.fallback⟩, ⟨14330,.truncation 0⟩, ⟨14823,.fallback⟩, ⟨26761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7630,.truncation 3⟩, ⟨20384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14807,.truncation 2⟩, ⟨14823,.fallback⟩, ⟨27561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19996,.truncation 1⟩, ⟨20384,.neighbor⟩, ⟨21184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(14007,14023), (14330,14823)]
  | 1, true => [(14807,14823)]
  | _, _ => []

end Stage2209

namespace Stage2210

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13983,.truncation 2⟩, ⟨13999,.fallback⟩, ⟨14346,.truncation 0⟩, ⟨14799,.fallback⟩, ⟨26753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7598,.truncation 3⟩, ⟨20368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14783,.truncation 2⟩, ⟨14799,.fallback⟩, ⟨27553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19980,.truncation 1⟩, ⟨20368,.neighbor⟩, ⟨21168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13983,13999), (14346,14799)]
  | 1, true => [(14783,14799)]
  | _, _ => []

end Stage2210

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2209.overrides,Stage2209.pieces⟩,Stage2209.quadraticRuns⟩,Stage2209.fullRuns⟩, ⟨⟨⟨Stage2210.overrides,Stage2210.pieces⟩,Stage2210.quadraticRuns⟩,Stage2210.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2210 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7177 (ordinaryHeadBands% 7177,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2208 Rebate800OrdinaryScanReads2206To2208.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2208<headSlot k) (high : headSlot k≤2210) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2209 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2210 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2209=7177 by decide +kernel] at lower
  rw [show firstHeadScore 2210=7185 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7177≤k := lower.trans starts
  have beforeEnd : k<7193 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2208 2210
    Rebate800OrdinaryScanReads2206To2208.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2208To2210

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2210To2212

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2211

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13959,.truncation 2⟩, ⟨13975,.fallback⟩, ⟨14362,.truncation 0⟩, ⟨14775,.fallback⟩, ⟨26745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7566,.truncation 3⟩, ⟨20352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14759,.truncation 2⟩, ⟨14775,.fallback⟩, ⟨27545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19964,.truncation 1⟩, ⟨20352,.neighbor⟩, ⟨21152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13959,13975), (14362,14775)]
  | 1, true => [(14759,14775)]
  | _, _ => []

end Stage2211

namespace Stage2212

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13935,.truncation 2⟩, ⟨13951,.fallback⟩, ⟨14378,.truncation 0⟩, ⟨14751,.fallback⟩, ⟨26737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7534,.truncation 3⟩, ⟨20336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14735,.truncation 2⟩, ⟨14751,.fallback⟩, ⟨27537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19948,.truncation 1⟩, ⟨20336,.neighbor⟩, ⟨21136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13935,13951), (14378,14751)]
  | 1, true => [(14735,14751)]
  | _, _ => []

end Stage2212

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2211.overrides,Stage2211.pieces⟩,Stage2211.quadraticRuns⟩,Stage2211.fullRuns⟩, ⟨⟨⟨Stage2212.overrides,Stage2212.pieces⟩,Stage2212.quadraticRuns⟩,Stage2212.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2212 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7193 (ordinaryHeadBands% 7193,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2210 Rebate800OrdinaryScanReads2208To2210.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2210<headSlot k) (high : headSlot k≤2212) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2211 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2212 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2211=7193 by decide +kernel] at lower
  rw [show firstHeadScore 2212=7201 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7193≤k := lower.trans starts
  have beforeEnd : k<7209 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2210 2212
    Rebate800OrdinaryScanReads2208To2210.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2210To2212

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2212To2214

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2213

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13911,.truncation 2⟩, ⟨13927,.fallback⟩, ⟨14394,.truncation 0⟩, ⟨14727,.fallback⟩, ⟨26729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7502,.truncation 3⟩, ⟨20320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14711,.truncation 2⟩, ⟨14727,.fallback⟩, ⟨27529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19932,.truncation 1⟩, ⟨20320,.neighbor⟩, ⟨21120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13911,13927), (14394,14727)]
  | 1, true => [(14711,14727)]
  | _, _ => []

end Stage2213

namespace Stage2214

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13887,.truncation 2⟩, ⟨13903,.fallback⟩, ⟨14410,.truncation 0⟩, ⟨14703,.fallback⟩, ⟨26721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7470,.truncation 3⟩, ⟨20304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14687,.truncation 2⟩, ⟨14703,.fallback⟩, ⟨27521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19916,.truncation 1⟩, ⟨20304,.neighbor⟩, ⟨21104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13887,13903), (14410,14703)]
  | 1, true => [(14687,14703)]
  | _, _ => []

end Stage2214

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2213.overrides,Stage2213.pieces⟩,Stage2213.quadraticRuns⟩,Stage2213.fullRuns⟩, ⟨⟨⟨Stage2214.overrides,Stage2214.pieces⟩,Stage2214.quadraticRuns⟩,Stage2214.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2214 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7209 (ordinaryHeadBands% 7209,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2212 Rebate800OrdinaryScanReads2210To2212.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2212<headSlot k) (high : headSlot k≤2214) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2213 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2214 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2213=7209 by decide +kernel] at lower
  rw [show firstHeadScore 2214=7217 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7209≤k := lower.trans starts
  have beforeEnd : k<7225 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2212 2214
    Rebate800OrdinaryScanReads2210To2212.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2212To2214

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2214To2216

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2215

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13863,.truncation 2⟩, ⟨13879,.fallback⟩, ⟨14426,.truncation 0⟩, ⟨14679,.fallback⟩, ⟨26713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7438,.truncation 3⟩, ⟨20288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14663,.truncation 2⟩, ⟨14679,.fallback⟩, ⟨27513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19900,.truncation 1⟩, ⟨20288,.neighbor⟩, ⟨21088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13863,13879), (14426,14679)]
  | 1, true => [(14663,14679)]
  | _, _ => []

end Stage2215

namespace Stage2216

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13839,.truncation 2⟩, ⟨13855,.fallback⟩, ⟨14442,.truncation 0⟩, ⟨14655,.fallback⟩, ⟨26705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7406,.truncation 3⟩, ⟨20272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14639,.truncation 2⟩, ⟨14655,.fallback⟩, ⟨27505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19884,.truncation 1⟩, ⟨20272,.neighbor⟩, ⟨21072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13839,13855), (14442,14655)]
  | 1, true => [(14639,14655)]
  | _, _ => []

end Stage2216

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2215.overrides,Stage2215.pieces⟩,Stage2215.quadraticRuns⟩,Stage2215.fullRuns⟩, ⟨⟨⟨Stage2216.overrides,Stage2216.pieces⟩,Stage2216.quadraticRuns⟩,Stage2216.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2216 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7225 (ordinaryHeadBands% 7225,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2214 Rebate800OrdinaryScanReads2212To2214.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2214<headSlot k) (high : headSlot k≤2216) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2215 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2216 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2215=7225 by decide +kernel] at lower
  rw [show firstHeadScore 2216=7233 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7225≤k := lower.trans starts
  have beforeEnd : k<7241 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2214 2216
    Rebate800OrdinaryScanReads2212To2214.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2214To2216

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2216To2218

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2217

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13815,.truncation 2⟩, ⟨13831,.fallback⟩, ⟨14458,.truncation 0⟩, ⟨14631,.fallback⟩, ⟨26697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7374,.truncation 3⟩, ⟨20256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14615,.truncation 2⟩, ⟨14631,.fallback⟩, ⟨27497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19868,.truncation 1⟩, ⟨20256,.neighbor⟩, ⟨21056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13815,13831), (14458,14631)]
  | 1, true => [(14615,14631)]
  | _, _ => []

end Stage2217

namespace Stage2218

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13791,.truncation 2⟩, ⟨13807,.fallback⟩, ⟨14474,.truncation 0⟩, ⟨14607,.fallback⟩, ⟨26689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7342,.truncation 3⟩, ⟨20240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14591,.truncation 2⟩, ⟨14607,.fallback⟩, ⟨27489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19852,.truncation 1⟩, ⟨20240,.neighbor⟩, ⟨21040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13791,13807), (14474,14607)]
  | 1, true => [(14591,14607)]
  | _, _ => []

end Stage2218

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2217.overrides,Stage2217.pieces⟩,Stage2217.quadraticRuns⟩,Stage2217.fullRuns⟩, ⟨⟨⟨Stage2218.overrides,Stage2218.pieces⟩,Stage2218.quadraticRuns⟩,Stage2218.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2218 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7241 (ordinaryHeadBands% 7241,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2216 Rebate800OrdinaryScanReads2214To2216.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2216<headSlot k) (high : headSlot k≤2218) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2217 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2218 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2217=7241 by decide +kernel] at lower
  rw [show firstHeadScore 2218=7249 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7241≤k := lower.trans starts
  have beforeEnd : k<7257 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2216 2218
    Rebate800OrdinaryScanReads2214To2216.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2216To2218

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2218To2220

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2219

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13767,.truncation 2⟩, ⟨13783,.fallback⟩, ⟨14490,.truncation 0⟩, ⟨14583,.fallback⟩, ⟨26681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7310,.truncation 3⟩, ⟨20224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14567,.truncation 2⟩, ⟨14583,.fallback⟩, ⟨27481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19836,.truncation 1⟩, ⟨20224,.neighbor⟩, ⟨21024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13767,13783), (14490,14583)]
  | 1, true => [(14567,14583)]
  | _, _ => []

end Stage2219

namespace Stage2220

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13743,.truncation 2⟩, ⟨13759,.fallback⟩, ⟨14506,.truncation 0⟩, ⟨14559,.fallback⟩, ⟨26673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨7278,.truncation 3⟩, ⟨20208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨14543,.truncation 2⟩, ⟨14559,.fallback⟩, ⟨27473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19820,.truncation 1⟩, ⟨20208,.neighbor⟩, ⟨21008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13743,13759), (14506,14559)]
  | 1, true => [(14543,14559)]
  | _, _ => []

end Stage2220

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2219.overrides,Stage2219.pieces⟩,Stage2219.quadraticRuns⟩,Stage2219.fullRuns⟩, ⟨⟨⟨Stage2220.overrides,Stage2220.pieces⟩,Stage2220.quadraticRuns⟩,Stage2220.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2220 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7257 (ordinaryHeadBands% 7257,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2218 Rebate800OrdinaryScanReads2216To2218.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2218<headSlot k) (high : headSlot k≤2220) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2219 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2220 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2219=7257 by decide +kernel] at lower
  rw [show firstHeadScore 2220=7265 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7257≤k := lower.trans starts
  have beforeEnd : k<7273 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2218 2220
    Rebate800OrdinaryScanReads2216To2218.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2218To2220

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2220To2222

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2221

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13719,.truncation 2⟩, ⟨13735,.fallback⟩, ⟨14522,.truncation 0⟩, ⟨14535,.fallback⟩, ⟨26665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19804,.truncation 1⟩, ⟨20192,.neighbor⟩, ⟨20992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13719,13735), (14522,14535)]
  | _, _ => []

end Stage2221

namespace Stage2222

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13695,.truncation 2⟩, ⟨13711,.fallback⟩, ⟨26657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19788,.truncation 1⟩, ⟨20176,.neighbor⟩, ⟨20976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13695,13711)]
  | _, _ => []

end Stage2222

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2221.overrides,Stage2221.pieces⟩,Stage2221.quadraticRuns⟩,Stage2221.fullRuns⟩, ⟨⟨⟨Stage2222.overrides,Stage2222.pieces⟩,Stage2222.quadraticRuns⟩,Stage2222.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2222 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7273 (ordinaryHeadBands% 7273,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2220 Rebate800OrdinaryScanReads2218To2220.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2220<headSlot k) (high : headSlot k≤2222) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2221 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2222 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2221=7273 by decide +kernel] at lower
  rw [show firstHeadScore 2222=7281 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7273≤k := lower.trans starts
  have beforeEnd : k<7289 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2220 2222
    Rebate800OrdinaryScanReads2218To2220.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2220To2222

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2222To2224

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2223

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13671,.truncation 2⟩, ⟨13687,.fallback⟩, ⟨26649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19772,.truncation 1⟩, ⟨20160,.neighbor⟩, ⟨20960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13671,13687)]
  | _, _ => []

end Stage2223

namespace Stage2224

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13647,.truncation 2⟩, ⟨13663,.fallback⟩, ⟨26641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19756,.truncation 1⟩, ⟨20144,.neighbor⟩, ⟨20944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13647,13663)]
  | _, _ => []

end Stage2224

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2223.overrides,Stage2223.pieces⟩,Stage2223.quadraticRuns⟩,Stage2223.fullRuns⟩, ⟨⟨⟨Stage2224.overrides,Stage2224.pieces⟩,Stage2224.quadraticRuns⟩,Stage2224.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2224 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7289 (ordinaryHeadBands% 7289,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2222 Rebate800OrdinaryScanReads2220To2222.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2222<headSlot k) (high : headSlot k≤2224) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2223 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2224 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2223=7289 by decide +kernel] at lower
  rw [show firstHeadScore 2224=7297 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7289≤k := lower.trans starts
  have beforeEnd : k<7305 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2222 2224
    Rebate800OrdinaryScanReads2220To2222.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2222To2224

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2224To2226

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2225

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13623,.truncation 2⟩, ⟨13639,.fallback⟩, ⟨26633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19740,.truncation 1⟩, ⟨20128,.neighbor⟩, ⟨20928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13623,13639)]
  | _, _ => []

end Stage2225

namespace Stage2226

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13599,.truncation 2⟩, ⟨13615,.fallback⟩, ⟨26625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19724,.truncation 1⟩, ⟨20112,.neighbor⟩, ⟨20912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13599,13615)]
  | _, _ => []

end Stage2226

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2225.overrides,Stage2225.pieces⟩,Stage2225.quadraticRuns⟩,Stage2225.fullRuns⟩, ⟨⟨⟨Stage2226.overrides,Stage2226.pieces⟩,Stage2226.quadraticRuns⟩,Stage2226.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2226 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7305 (ordinaryHeadBands% 7305,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2224 Rebate800OrdinaryScanReads2222To2224.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2224<headSlot k) (high : headSlot k≤2226) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2225 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2226 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2225=7305 by decide +kernel] at lower
  rw [show firstHeadScore 2226=7313 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7305≤k := lower.trans starts
  have beforeEnd : k<7321 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2224 2226
    Rebate800OrdinaryScanReads2222To2224.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2224To2226

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2226To2228

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2227

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13575,.truncation 2⟩, ⟨13591,.fallback⟩, ⟨26617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19708,.truncation 1⟩, ⟨20096,.neighbor⟩, ⟨20896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13575,13591)]
  | _, _ => []

end Stage2227

namespace Stage2228

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13551,.truncation 2⟩, ⟨13567,.fallback⟩, ⟨26609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19692,.truncation 1⟩, ⟨20080,.neighbor⟩, ⟨20880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13551,13567)]
  | _, _ => []

end Stage2228

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2227.overrides,Stage2227.pieces⟩,Stage2227.quadraticRuns⟩,Stage2227.fullRuns⟩, ⟨⟨⟨Stage2228.overrides,Stage2228.pieces⟩,Stage2228.quadraticRuns⟩,Stage2228.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2228 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7321 (ordinaryHeadBands% 7321,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2226 Rebate800OrdinaryScanReads2224To2226.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2226<headSlot k) (high : headSlot k≤2228) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2227 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2228 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2227=7321 by decide +kernel] at lower
  rw [show firstHeadScore 2228=7329 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7321≤k := lower.trans starts
  have beforeEnd : k<7337 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2226 2228
    Rebate800OrdinaryScanReads2224To2226.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2226To2228

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2228To2230

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2229

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13527,.truncation 2⟩, ⟨13543,.fallback⟩, ⟨26601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19676,.truncation 1⟩, ⟨20064,.neighbor⟩, ⟨20864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13527,13543)]
  | _, _ => []

end Stage2229

namespace Stage2230

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13503,.truncation 2⟩, ⟨13519,.fallback⟩, ⟨26593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19660,.truncation 1⟩, ⟨20048,.neighbor⟩, ⟨20848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13503,13519)]
  | _, _ => []

end Stage2230

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2229.overrides,Stage2229.pieces⟩,Stage2229.quadraticRuns⟩,Stage2229.fullRuns⟩, ⟨⟨⟨Stage2230.overrides,Stage2230.pieces⟩,Stage2230.quadraticRuns⟩,Stage2230.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2230 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7337 (ordinaryHeadBands% 7337,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2228 Rebate800OrdinaryScanReads2226To2228.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2228<headSlot k) (high : headSlot k≤2230) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2229 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2230 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2229=7337 by decide +kernel] at lower
  rw [show firstHeadScore 2230=7345 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7337≤k := lower.trans starts
  have beforeEnd : k<7353 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2228 2230
    Rebate800OrdinaryScanReads2226To2228.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2228To2230

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2230To2232

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2231

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13479,.truncation 2⟩, ⟨13495,.fallback⟩, ⟨26585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19644,.truncation 1⟩, ⟨20032,.neighbor⟩, ⟨20832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13479,13495)]
  | _, _ => []

end Stage2231

namespace Stage2232

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13455,.truncation 2⟩, ⟨13471,.fallback⟩, ⟨26577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨20016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨27377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨19628,.truncation 1⟩, ⟨20016,.neighbor⟩, ⟨20816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨34048,.fallback⟩]
  | 3, true => [⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(13455,13471)]
  | _, _ => []

end Stage2232

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2231.overrides,Stage2231.pieces⟩,Stage2231.quadraticRuns⟩,Stage2231.fullRuns⟩, ⟨⟨⟨Stage2232.overrides,Stage2232.pieces⟩,Stage2232.quadraticRuns⟩,Stage2232.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2232.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 7353 (ordinaryHeadBands% 7353,16)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2230 Rebate800OrdinaryScanReads2228To2230.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2230<headSlot k) (high : headSlot k≤2232) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2231 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2232 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2231=7353 by decide +kernel] at lower
  rw [show firstHeadScore 2232=7361 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 7353≤k := lower.trans starts
  have beforeEnd : k<7369 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2230 2232
    Rebate800OrdinaryScanReads2228To2230.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2230To2232

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2200To2232

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2200 2232 Rebate800OrdinaryBoundary2200.packed Rebate800OrdinaryBoundary2232.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads2200To2202.block).append Rebate800OrdinaryScanReads2202To2204.block).append Rebate800OrdinaryScanReads2204To2206.block).append Rebate800OrdinaryScanReads2206To2208.block).append Rebate800OrdinaryScanReads2208To2210.block).append Rebate800OrdinaryScanReads2210To2212.block).append Rebate800OrdinaryScanReads2212To2214.block).append Rebate800OrdinaryScanReads2214To2216.block).append Rebate800OrdinaryScanReads2216To2218.block).append Rebate800OrdinaryScanReads2218To2220.block).append Rebate800OrdinaryScanReads2220To2222.block).append Rebate800OrdinaryScanReads2222To2224.block).append Rebate800OrdinaryScanReads2224To2226.block).append Rebate800OrdinaryScanReads2226To2228.block).append Rebate800OrdinaryScanReads2228To2230.block).append Rebate800OrdinaryScanReads2230To2232.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2200To2232
