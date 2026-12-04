import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2024
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2056

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2024To2025

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2025

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30289,31085)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6873,.truncation 4⟩, ⟨17379,.truncation 2⟩, ⟨18987,.fallback⟩, ⟨27885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12126,.truncation 3⟩, ⟨22632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16199,.truncation 2⟩, ⟨17379,.neighbor⟩, ⟨18179,.truncation 2⟩, ⟨18987,.fallback⟩, ⟨28685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12926,.truncation 3⟩, ⟨22248,.truncation 1⟩, ⟨22632,.neighbor⟩, ⟨23432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18179,.neighbor⟩, ⟨18979,.truncation 2⟩, ⟨18987,.fallback⟩, ⟨29485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22248,.truncation 1⟩, ⟨23432,.neighbor⟩, ⟨24232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24232,.neighbor⟩, ⟨25032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17379,18987)]
  | 1, true => [(18179,18987)]
  | 2, true => [(18979,18987)]
  | _, _ => []

end Stage2025

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2025.overrides,Stage2025.pieces⟩,Stage2025.quadraticRuns⟩,Stage2025.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2025 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6053 (ordinaryHeadBands% 6053,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2024 Rebate800OrdinaryBoundary2024.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2024<headSlot k) (high : headSlot k≤2025) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2025 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2025 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2025=6053 by decide +kernel] at lower
  rw [show firstHeadScore 2025=6053 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6053≤k := lower.trans starts
  have beforeEnd : k<6061 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2024 2025
    Rebate800OrdinaryBoundary2024.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2024To2025

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2025To2026

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2026

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30285,31081)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6853,.truncation 4⟩, ⟨17367,.truncation 2⟩, ⟨18975,.fallback⟩, ⟨27881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12110,.truncation 3⟩, ⟨22624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16187,.truncation 2⟩, ⟨17367,.neighbor⟩, ⟨18167,.truncation 2⟩, ⟨18975,.fallback⟩, ⟨28681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12910,.truncation 3⟩, ⟨22240,.truncation 1⟩, ⟨22624,.neighbor⟩, ⟨23424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18967,.truncation 2⟩, ⟨18975,.fallback⟩, ⟨29481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22240,.truncation 1⟩, ⟨23424,.neighbor⟩, ⟨24224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17367,18975)]
  | 1, true => [(18167,18975)]
  | 2, true => [(18967,18975)]
  | _, _ => []

end Stage2026

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2026.overrides,Stage2026.pieces⟩,Stage2026.quadraticRuns⟩,Stage2026.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2026 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6057 (ordinaryHeadBands% 6057,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2025 Rebate800OrdinaryScanReads2024To2025.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2025<headSlot k) (high : headSlot k≤2026) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2026 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2026 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2026=6057 by decide +kernel] at lower
  rw [show firstHeadScore 2026=6057 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6057≤k := lower.trans starts
  have beforeEnd : k<6065 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2025 2026
    Rebate800OrdinaryScanReads2024To2025.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2025To2026

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2026To2027

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2027

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30305,31077)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6833,.truncation 4⟩, ⟨17355,.truncation 2⟩, ⟨18163,.fallback⟩, ⟨18167,.truncation 0⟩, ⟨18963,.fallback⟩, ⟨27877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12094,.truncation 3⟩, ⟨22616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16175,.truncation 2⟩, ⟨17355,.neighbor⟩, ⟨18155,.truncation 2⟩, ⟨18163,.fallback⟩, ⟨18167,.truncation 0⟩, ⟨18963,.fallback⟩, ⟨28677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12894,.truncation 3⟩, ⟨22232,.truncation 1⟩, ⟨22616,.neighbor⟩, ⟨23416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18955,.truncation 2⟩, ⟨18963,.fallback⟩, ⟨29477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22232,.truncation 1⟩, ⟨23416,.neighbor⟩, ⟨24216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17355,18163), (18167,18963)]
  | 1, true => [(18155,18163), (18167,18963)]
  | 2, true => [(18955,18963)]
  | _, _ => []

end Stage2027

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2027.overrides,Stage2027.pieces⟩,Stage2027.quadraticRuns⟩,Stage2027.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2027 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6061 (ordinaryHeadBands% 6061,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2026 Rebate800OrdinaryScanReads2025To2026.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2026<headSlot k) (high : headSlot k≤2027) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2027 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2027 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2027=6061 by decide +kernel] at lower
  rw [show firstHeadScore 2027=6061 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6061≤k := lower.trans starts
  have beforeEnd : k<6069 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2026 2027
    Rebate800OrdinaryScanReads2025To2026.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2026To2027

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2027To2028

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2028

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30325,31073)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6813,.truncation 4⟩, ⟨17343,.truncation 2⟩, ⟨18151,.fallback⟩, ⟨18179,.truncation 0⟩, ⟨18951,.fallback⟩, ⟨27873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12078,.truncation 3⟩, ⟨22608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16163,.truncation 2⟩, ⟨17343,.neighbor⟩, ⟨18143,.truncation 2⟩, ⟨18151,.fallback⟩, ⟨18179,.truncation 0⟩, ⟨18951,.fallback⟩, ⟨28673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12878,.truncation 3⟩, ⟨22224,.truncation 1⟩, ⟨22608,.neighbor⟩, ⟨23408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18943,.truncation 2⟩, ⟨18951,.fallback⟩, ⟨29473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22224,.truncation 1⟩, ⟨23408,.neighbor⟩, ⟨24208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17343,18151), (18179,18951)]
  | 1, true => [(18143,18151), (18179,18951)]
  | 2, true => [(18943,18951)]
  | _, _ => []

end Stage2028

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2028.overrides,Stage2028.pieces⟩,Stage2028.quadraticRuns⟩,Stage2028.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2028 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6065 (ordinaryHeadBands% 6065,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2027 Rebate800OrdinaryScanReads2026To2027.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2027<headSlot k) (high : headSlot k≤2028) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2028 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2028 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2028=6065 by decide +kernel] at lower
  rw [show firstHeadScore 2028=6065 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6065≤k := lower.trans starts
  have beforeEnd : k<6073 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2027 2028
    Rebate800OrdinaryScanReads2026To2027.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2027To2028

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2028To2029

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2029

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30345,31069)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6793,.truncation 4⟩, ⟨17331,.truncation 2⟩, ⟨18139,.fallback⟩, ⟨18191,.truncation 0⟩, ⟨18939,.fallback⟩, ⟨27869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12062,.truncation 3⟩, ⟨22600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16151,.truncation 2⟩, ⟨17331,.neighbor⟩, ⟨18131,.truncation 2⟩, ⟨18139,.fallback⟩, ⟨18191,.truncation 0⟩, ⟨18939,.fallback⟩, ⟨28669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12862,.truncation 3⟩, ⟨22216,.truncation 1⟩, ⟨22600,.neighbor⟩, ⟨23400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18931,.truncation 2⟩, ⟨18939,.fallback⟩, ⟨29469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22216,.truncation 1⟩, ⟨23400,.neighbor⟩, ⟨24200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17331,18139), (18191,18939)]
  | 1, true => [(18131,18139), (18191,18939)]
  | 2, true => [(18931,18939)]
  | _, _ => []

end Stage2029

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2029.overrides,Stage2029.pieces⟩,Stage2029.quadraticRuns⟩,Stage2029.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2029 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6069 (ordinaryHeadBands% 6069,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2028 Rebate800OrdinaryScanReads2027To2028.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2028<headSlot k) (high : headSlot k≤2029) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2029 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2029 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2029=6069 by decide +kernel] at lower
  rw [show firstHeadScore 2029=6069 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6069≤k := lower.trans starts
  have beforeEnd : k<6077 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2028 2029
    Rebate800OrdinaryScanReads2027To2028.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2028To2029

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2029To2030

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2030

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30365,31065)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6773,.truncation 4⟩, ⟨17319,.truncation 2⟩, ⟨18127,.fallback⟩, ⟨18203,.truncation 0⟩, ⟨18927,.fallback⟩, ⟨27865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12046,.truncation 3⟩, ⟨22592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16139,.truncation 2⟩, ⟨17319,.neighbor⟩, ⟨18119,.truncation 2⟩, ⟨18127,.fallback⟩, ⟨18203,.truncation 0⟩, ⟨18927,.fallback⟩, ⟨28665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12846,.truncation 3⟩, ⟨22208,.truncation 1⟩, ⟨22592,.neighbor⟩, ⟨23392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18919,.truncation 2⟩, ⟨18927,.fallback⟩, ⟨29465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22208,.truncation 1⟩, ⟨23392,.neighbor⟩, ⟨24192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17319,18127), (18203,18927)]
  | 1, true => [(18119,18127), (18203,18927)]
  | 2, true => [(18919,18927)]
  | _, _ => []

end Stage2030

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2030.overrides,Stage2030.pieces⟩,Stage2030.quadraticRuns⟩,Stage2030.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2030 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6073 (ordinaryHeadBands% 6073,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2029 Rebate800OrdinaryScanReads2028To2029.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2029<headSlot k) (high : headSlot k≤2030) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2030 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2030 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2030=6073 by decide +kernel] at lower
  rw [show firstHeadScore 2030=6073 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6073≤k := lower.trans starts
  have beforeEnd : k<6081 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2029 2030
    Rebate800OrdinaryScanReads2028To2029.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2029To2030

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2030To2031

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2031

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30385,31061)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6753,.truncation 4⟩, ⟨17307,.truncation 2⟩, ⟨18115,.fallback⟩, ⟨18215,.truncation 0⟩, ⟨18915,.fallback⟩, ⟨27861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12030,.truncation 3⟩, ⟨22584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16127,.truncation 2⟩, ⟨17307,.neighbor⟩, ⟨18107,.truncation 2⟩, ⟨18115,.fallback⟩, ⟨18215,.truncation 0⟩, ⟨18915,.fallback⟩, ⟨28661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12830,.truncation 3⟩, ⟨22200,.truncation 1⟩, ⟨22584,.neighbor⟩, ⟨23384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18907,.truncation 2⟩, ⟨18915,.fallback⟩, ⟨29461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22200,.truncation 1⟩, ⟨23384,.neighbor⟩, ⟨24184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17307,18115), (18215,18915)]
  | 1, true => [(18107,18115), (18215,18915)]
  | 2, true => [(18907,18915)]
  | _, _ => []

end Stage2031

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2031.overrides,Stage2031.pieces⟩,Stage2031.quadraticRuns⟩,Stage2031.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2031 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6077 (ordinaryHeadBands% 6077,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2030 Rebate800OrdinaryScanReads2029To2030.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2030<headSlot k) (high : headSlot k≤2031) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2031 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2031 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2031=6077 by decide +kernel] at lower
  rw [show firstHeadScore 2031=6077 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6077≤k := lower.trans starts
  have beforeEnd : k<6085 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2030 2031
    Rebate800OrdinaryScanReads2029To2030.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2030To2031

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2031To2032

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2032

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30405,31057)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6733,.truncation 4⟩, ⟨17295,.truncation 2⟩, ⟨18103,.fallback⟩, ⟨18227,.truncation 0⟩, ⟨18903,.fallback⟩, ⟨27857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨12014,.truncation 3⟩, ⟨22576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16115,.truncation 2⟩, ⟨17295,.neighbor⟩, ⟨18095,.truncation 2⟩, ⟨18103,.fallback⟩, ⟨18227,.truncation 0⟩, ⟨18903,.fallback⟩, ⟨28657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12814,.truncation 3⟩, ⟨22192,.truncation 1⟩, ⟨22576,.neighbor⟩, ⟨23376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18895,.truncation 2⟩, ⟨18903,.fallback⟩, ⟨29457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22192,.truncation 1⟩, ⟨23376,.neighbor⟩, ⟨24176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17295,18103), (18227,18903)]
  | 1, true => [(18095,18103), (18227,18903)]
  | 2, true => [(18895,18903)]
  | _, _ => []

end Stage2032

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2032.overrides,Stage2032.pieces⟩,Stage2032.quadraticRuns⟩,Stage2032.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2032 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6081 (ordinaryHeadBands% 6081,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2031 Rebate800OrdinaryScanReads2030To2031.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2031<headSlot k) (high : headSlot k≤2032) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2032 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2032 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2032=6081 by decide +kernel] at lower
  rw [show firstHeadScore 2032=6081 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6081≤k := lower.trans starts
  have beforeEnd : k<6089 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2031 2032
    Rebate800OrdinaryScanReads2030To2031.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2031To2032

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2032To2033

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2033

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30425,31053)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6713,.truncation 4⟩, ⟨17283,.truncation 2⟩, ⟨18091,.fallback⟩, ⟨18239,.truncation 0⟩, ⟨18891,.fallback⟩, ⟨27853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11998,.truncation 3⟩, ⟨22568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16103,.truncation 2⟩, ⟨17283,.neighbor⟩, ⟨18083,.truncation 2⟩, ⟨18091,.fallback⟩, ⟨18239,.truncation 0⟩, ⟨18891,.fallback⟩, ⟨28653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12798,.truncation 3⟩, ⟨22184,.truncation 1⟩, ⟨22568,.neighbor⟩, ⟨23368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18883,.truncation 2⟩, ⟨18891,.fallback⟩, ⟨29453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22184,.truncation 1⟩, ⟨23368,.neighbor⟩, ⟨24168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17283,18091), (18239,18891)]
  | 1, true => [(18083,18091), (18239,18891)]
  | 2, true => [(18883,18891)]
  | _, _ => []

end Stage2033

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2033.overrides,Stage2033.pieces⟩,Stage2033.quadraticRuns⟩,Stage2033.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2033 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6085 (ordinaryHeadBands% 6085,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2032 Rebate800OrdinaryScanReads2031To2032.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2032<headSlot k) (high : headSlot k≤2033) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2033 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2033 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2033=6085 by decide +kernel] at lower
  rw [show firstHeadScore 2033=6085 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6085≤k := lower.trans starts
  have beforeEnd : k<6093 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2032 2033
    Rebate800OrdinaryScanReads2031To2032.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2032To2033

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2033To2034

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2034

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30445,31049)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6693,.truncation 4⟩, ⟨17271,.truncation 2⟩, ⟨18079,.fallback⟩, ⟨18251,.truncation 0⟩, ⟨18879,.fallback⟩, ⟨27849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11982,.truncation 3⟩, ⟨22560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16091,.truncation 2⟩, ⟨17271,.neighbor⟩, ⟨18071,.truncation 2⟩, ⟨18079,.fallback⟩, ⟨18251,.truncation 0⟩, ⟨18879,.fallback⟩, ⟨28649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12782,.truncation 3⟩, ⟨22176,.truncation 1⟩, ⟨22560,.neighbor⟩, ⟨23360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18871,.truncation 2⟩, ⟨18879,.fallback⟩, ⟨29449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22176,.truncation 1⟩, ⟨23360,.neighbor⟩, ⟨24160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17271,18079), (18251,18879)]
  | 1, true => [(18071,18079), (18251,18879)]
  | 2, true => [(18871,18879)]
  | _, _ => []

end Stage2034

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2034.overrides,Stage2034.pieces⟩,Stage2034.quadraticRuns⟩,Stage2034.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2034 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6089 (ordinaryHeadBands% 6089,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2033 Rebate800OrdinaryScanReads2032To2033.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2033<headSlot k) (high : headSlot k≤2034) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2034 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2034 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2034=6089 by decide +kernel] at lower
  rw [show firstHeadScore 2034=6089 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6089≤k := lower.trans starts
  have beforeEnd : k<6097 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2033 2034
    Rebate800OrdinaryScanReads2032To2033.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2033To2034

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2034To2035

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2035

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30465,31045)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6673,.truncation 4⟩, ⟨17259,.truncation 2⟩, ⟨18067,.fallback⟩, ⟨18263,.truncation 0⟩, ⟨18867,.fallback⟩, ⟨27845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11966,.truncation 3⟩, ⟨22552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16079,.truncation 2⟩, ⟨17259,.neighbor⟩, ⟨18059,.truncation 2⟩, ⟨18067,.fallback⟩, ⟨18263,.truncation 0⟩, ⟨18867,.fallback⟩, ⟨28645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12766,.truncation 3⟩, ⟨22168,.truncation 1⟩, ⟨22552,.neighbor⟩, ⟨23352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18859,.truncation 2⟩, ⟨18867,.fallback⟩, ⟨29445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22168,.truncation 1⟩, ⟨23352,.neighbor⟩, ⟨24152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17259,18067), (18263,18867)]
  | 1, true => [(18059,18067), (18263,18867)]
  | 2, true => [(18859,18867)]
  | _, _ => []

end Stage2035

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2035.overrides,Stage2035.pieces⟩,Stage2035.quadraticRuns⟩,Stage2035.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2035 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6093 (ordinaryHeadBands% 6093,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2034 Rebate800OrdinaryScanReads2033To2034.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2034<headSlot k) (high : headSlot k≤2035) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2035 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2035 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2035=6093 by decide +kernel] at lower
  rw [show firstHeadScore 2035=6093 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6093≤k := lower.trans starts
  have beforeEnd : k<6101 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2034 2035
    Rebate800OrdinaryScanReads2033To2034.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2034To2035

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2035To2036

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2036

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30485,31041)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6653,.truncation 4⟩, ⟨17247,.truncation 2⟩, ⟨18055,.fallback⟩, ⟨18275,.truncation 0⟩, ⟨18855,.fallback⟩, ⟨27841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11950,.truncation 3⟩, ⟨22544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16067,.truncation 2⟩, ⟨17247,.neighbor⟩, ⟨18047,.truncation 2⟩, ⟨18055,.fallback⟩, ⟨18275,.truncation 0⟩, ⟨18855,.fallback⟩, ⟨28641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12750,.truncation 3⟩, ⟨22160,.truncation 1⟩, ⟨22544,.neighbor⟩, ⟨23344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18847,.truncation 2⟩, ⟨18855,.fallback⟩, ⟨29441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22160,.truncation 1⟩, ⟨23344,.neighbor⟩, ⟨24144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17247,18055), (18275,18855)]
  | 1, true => [(18047,18055), (18275,18855)]
  | 2, true => [(18847,18855)]
  | _, _ => []

end Stage2036

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2036.overrides,Stage2036.pieces⟩,Stage2036.quadraticRuns⟩,Stage2036.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2036 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6097 (ordinaryHeadBands% 6097,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2035 Rebate800OrdinaryScanReads2034To2035.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2035<headSlot k) (high : headSlot k≤2036) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2036 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2036 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2036=6097 by decide +kernel] at lower
  rw [show firstHeadScore 2036=6097 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6097≤k := lower.trans starts
  have beforeEnd : k<6105 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2035 2036
    Rebate800OrdinaryScanReads2034To2035.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2035To2036

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2036To2037

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2037

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30505,31037)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6633,.truncation 4⟩, ⟨17235,.truncation 2⟩, ⟨18043,.fallback⟩, ⟨18287,.truncation 0⟩, ⟨18843,.fallback⟩, ⟨27837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11934,.truncation 3⟩, ⟨22536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16055,.truncation 2⟩, ⟨17235,.neighbor⟩, ⟨18035,.truncation 2⟩, ⟨18043,.fallback⟩, ⟨18287,.truncation 0⟩, ⟨18843,.fallback⟩, ⟨28637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12734,.truncation 3⟩, ⟨22152,.truncation 1⟩, ⟨22536,.neighbor⟩, ⟨23336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18835,.truncation 2⟩, ⟨18843,.fallback⟩, ⟨29437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22152,.truncation 1⟩, ⟨23336,.neighbor⟩, ⟨24136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17235,18043), (18287,18843)]
  | 1, true => [(18035,18043), (18287,18843)]
  | 2, true => [(18835,18843)]
  | _, _ => []

end Stage2037

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2037.overrides,Stage2037.pieces⟩,Stage2037.quadraticRuns⟩,Stage2037.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2037 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6101 (ordinaryHeadBands% 6101,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2036 Rebate800OrdinaryScanReads2035To2036.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2036<headSlot k) (high : headSlot k≤2037) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2037 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2037 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2037=6101 by decide +kernel] at lower
  rw [show firstHeadScore 2037=6101 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6101≤k := lower.trans starts
  have beforeEnd : k<6109 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2036 2037
    Rebate800OrdinaryScanReads2035To2036.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2036To2037

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2037To2038

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2038

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30525,31033)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6613,.truncation 4⟩, ⟨17223,.truncation 2⟩, ⟨18031,.fallback⟩, ⟨18299,.truncation 0⟩, ⟨18831,.fallback⟩, ⟨27833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11918,.truncation 3⟩, ⟨22528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16043,.truncation 2⟩, ⟨17223,.neighbor⟩, ⟨18023,.truncation 2⟩, ⟨18031,.fallback⟩, ⟨18299,.truncation 0⟩, ⟨18831,.fallback⟩, ⟨28633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12718,.truncation 3⟩, ⟨22144,.truncation 1⟩, ⟨22528,.neighbor⟩, ⟨23328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18823,.truncation 2⟩, ⟨18831,.fallback⟩, ⟨29433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22144,.truncation 1⟩, ⟨23328,.neighbor⟩, ⟨24128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17223,18031), (18299,18831)]
  | 1, true => [(18023,18031), (18299,18831)]
  | 2, true => [(18823,18831)]
  | _, _ => []

end Stage2038

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2038.overrides,Stage2038.pieces⟩,Stage2038.quadraticRuns⟩,Stage2038.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2038 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6105 (ordinaryHeadBands% 6105,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2037 Rebate800OrdinaryScanReads2036To2037.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2037<headSlot k) (high : headSlot k≤2038) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2038 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2038 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2038=6105 by decide +kernel] at lower
  rw [show firstHeadScore 2038=6105 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6105≤k := lower.trans starts
  have beforeEnd : k<6113 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2037 2038
    Rebate800OrdinaryScanReads2036To2037.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2037To2038

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2038To2039

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2039

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30545,31029)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6593,.truncation 4⟩, ⟨17211,.truncation 2⟩, ⟨18019,.fallback⟩, ⟨18311,.truncation 0⟩, ⟨18819,.fallback⟩, ⟨27829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11902,.truncation 3⟩, ⟨22520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16031,.truncation 2⟩, ⟨17211,.neighbor⟩, ⟨18011,.truncation 2⟩, ⟨18019,.fallback⟩, ⟨18311,.truncation 0⟩, ⟨18819,.fallback⟩, ⟨28629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12702,.truncation 3⟩, ⟨22136,.truncation 1⟩, ⟨22520,.neighbor⟩, ⟨23320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18811,.truncation 2⟩, ⟨18819,.fallback⟩, ⟨29429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22136,.truncation 1⟩, ⟨23320,.neighbor⟩, ⟨24120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17211,18019), (18311,18819)]
  | 1, true => [(18011,18019), (18311,18819)]
  | 2, true => [(18811,18819)]
  | _, _ => []

end Stage2039

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2039.overrides,Stage2039.pieces⟩,Stage2039.quadraticRuns⟩,Stage2039.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2039 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6109 (ordinaryHeadBands% 6109,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2038 Rebate800OrdinaryScanReads2037To2038.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2038<headSlot k) (high : headSlot k≤2039) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2039 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2039 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2039=6109 by decide +kernel] at lower
  rw [show firstHeadScore 2039=6109 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6109≤k := lower.trans starts
  have beforeEnd : k<6117 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2038 2039
    Rebate800OrdinaryScanReads2037To2038.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2038To2039

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2039To2040

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2040

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30565,31025)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6573,.truncation 4⟩, ⟨17199,.truncation 2⟩, ⟨18007,.fallback⟩, ⟨18323,.truncation 0⟩, ⟨18807,.fallback⟩, ⟨27825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11886,.truncation 3⟩, ⟨22512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16019,.truncation 2⟩, ⟨17199,.neighbor⟩, ⟨17999,.truncation 2⟩, ⟨18007,.fallback⟩, ⟨18323,.truncation 0⟩, ⟨18807,.fallback⟩, ⟨28625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12686,.truncation 3⟩, ⟨22128,.truncation 1⟩, ⟨22512,.neighbor⟩, ⟨23312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18799,.truncation 2⟩, ⟨18807,.fallback⟩, ⟨29425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22128,.truncation 1⟩, ⟨23312,.neighbor⟩, ⟨24112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17199,18007), (18323,18807)]
  | 1, true => [(17999,18007), (18323,18807)]
  | 2, true => [(18799,18807)]
  | _, _ => []

end Stage2040

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2040.overrides,Stage2040.pieces⟩,Stage2040.quadraticRuns⟩,Stage2040.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2040 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6113 (ordinaryHeadBands% 6113,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2039 Rebate800OrdinaryScanReads2038To2039.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2039<headSlot k) (high : headSlot k≤2040) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2040 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2040 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2040=6113 by decide +kernel] at lower
  rw [show firstHeadScore 2040=6113 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6113≤k := lower.trans starts
  have beforeEnd : k<6121 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2039 2040
    Rebate800OrdinaryScanReads2038To2039.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2039To2040

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2040To2041

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2041

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30585,31021)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6553,.truncation 4⟩, ⟨17187,.truncation 2⟩, ⟨17995,.fallback⟩, ⟨18335,.truncation 0⟩, ⟨18795,.fallback⟩, ⟨27821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11870,.truncation 3⟩, ⟨22504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16007,.truncation 2⟩, ⟨17187,.neighbor⟩, ⟨17987,.truncation 2⟩, ⟨17995,.fallback⟩, ⟨18335,.truncation 0⟩, ⟨18795,.fallback⟩, ⟨28621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12670,.truncation 3⟩, ⟨22120,.truncation 1⟩, ⟨22504,.neighbor⟩, ⟨23304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18787,.truncation 2⟩, ⟨18795,.fallback⟩, ⟨29421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22120,.truncation 1⟩, ⟨23304,.neighbor⟩, ⟨24104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17187,17995), (18335,18795)]
  | 1, true => [(17987,17995), (18335,18795)]
  | 2, true => [(18787,18795)]
  | _, _ => []

end Stage2041

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2041.overrides,Stage2041.pieces⟩,Stage2041.quadraticRuns⟩,Stage2041.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2041 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6117 (ordinaryHeadBands% 6117,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2040 Rebate800OrdinaryScanReads2039To2040.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2040<headSlot k) (high : headSlot k≤2041) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2041 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2041 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2041=6117 by decide +kernel] at lower
  rw [show firstHeadScore 2041=6117 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6117≤k := lower.trans starts
  have beforeEnd : k<6125 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2040 2041
    Rebate800OrdinaryScanReads2039To2040.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2040To2041

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2041To2042

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2042

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30605,31017)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6533,.truncation 4⟩, ⟨17175,.truncation 2⟩, ⟨17983,.fallback⟩, ⟨18347,.truncation 0⟩, ⟨18783,.fallback⟩, ⟨27817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11854,.truncation 3⟩, ⟨22496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15995,.truncation 2⟩, ⟨17175,.neighbor⟩, ⟨17975,.truncation 2⟩, ⟨17983,.fallback⟩, ⟨18347,.truncation 0⟩, ⟨18783,.fallback⟩, ⟨28617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12654,.truncation 3⟩, ⟨22112,.truncation 1⟩, ⟨22496,.neighbor⟩, ⟨23296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18775,.truncation 2⟩, ⟨18783,.fallback⟩, ⟨29417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22112,.truncation 1⟩, ⟨23296,.neighbor⟩, ⟨24096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17175,17983), (18347,18783)]
  | 1, true => [(17975,17983), (18347,18783)]
  | 2, true => [(18775,18783)]
  | _, _ => []

end Stage2042

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2042.overrides,Stage2042.pieces⟩,Stage2042.quadraticRuns⟩,Stage2042.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2042 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6121 (ordinaryHeadBands% 6121,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2041 Rebate800OrdinaryScanReads2040To2041.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2041<headSlot k) (high : headSlot k≤2042) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2042 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2042 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2042=6121 by decide +kernel] at lower
  rw [show firstHeadScore 2042=6121 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6121≤k := lower.trans starts
  have beforeEnd : k<6129 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2041 2042
    Rebate800OrdinaryScanReads2040To2041.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2041To2042

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2042To2043

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2043

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30625,31013)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6513,.truncation 4⟩, ⟨17163,.truncation 2⟩, ⟨17971,.fallback⟩, ⟨18359,.truncation 0⟩, ⟨18771,.fallback⟩, ⟨27813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11838,.truncation 3⟩, ⟨22488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15983,.truncation 2⟩, ⟨17163,.neighbor⟩, ⟨17963,.truncation 2⟩, ⟨17971,.fallback⟩, ⟨18359,.truncation 0⟩, ⟨18771,.fallback⟩, ⟨28613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12638,.truncation 3⟩, ⟨22104,.truncation 1⟩, ⟨22488,.neighbor⟩, ⟨23288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18763,.truncation 2⟩, ⟨18771,.fallback⟩, ⟨29413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22104,.truncation 1⟩, ⟨23288,.neighbor⟩, ⟨24088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17163,17971), (18359,18771)]
  | 1, true => [(17963,17971), (18359,18771)]
  | 2, true => [(18763,18771)]
  | _, _ => []

end Stage2043

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2043.overrides,Stage2043.pieces⟩,Stage2043.quadraticRuns⟩,Stage2043.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2043 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6125 (ordinaryHeadBands% 6125,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2042 Rebate800OrdinaryScanReads2041To2042.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2042<headSlot k) (high : headSlot k≤2043) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2043 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2043 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2043=6125 by decide +kernel] at lower
  rw [show firstHeadScore 2043=6125 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6125≤k := lower.trans starts
  have beforeEnd : k<6133 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2042 2043
    Rebate800OrdinaryScanReads2041To2042.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2042To2043

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2043To2044

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2044

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30645,31009)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6493,.truncation 4⟩, ⟨17151,.truncation 2⟩, ⟨17959,.fallback⟩, ⟨18371,.truncation 0⟩, ⟨18759,.fallback⟩, ⟨27809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11822,.truncation 3⟩, ⟨22480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15971,.truncation 2⟩, ⟨17151,.neighbor⟩, ⟨17951,.truncation 2⟩, ⟨17959,.fallback⟩, ⟨18371,.truncation 0⟩, ⟨18759,.fallback⟩, ⟨28609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12622,.truncation 3⟩, ⟨22096,.truncation 1⟩, ⟨22480,.neighbor⟩, ⟨23280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18751,.truncation 2⟩, ⟨18759,.fallback⟩, ⟨29409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22096,.truncation 1⟩, ⟨23280,.neighbor⟩, ⟨24080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17151,17959), (18371,18759)]
  | 1, true => [(17951,17959), (18371,18759)]
  | 2, true => [(18751,18759)]
  | _, _ => []

end Stage2044

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2044.overrides,Stage2044.pieces⟩,Stage2044.quadraticRuns⟩,Stage2044.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2044 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6129 (ordinaryHeadBands% 6129,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2043 Rebate800OrdinaryScanReads2042To2043.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2043<headSlot k) (high : headSlot k≤2044) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2044 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2044 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2044=6129 by decide +kernel] at lower
  rw [show firstHeadScore 2044=6129 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6129≤k := lower.trans starts
  have beforeEnd : k<6137 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2043 2044
    Rebate800OrdinaryScanReads2042To2043.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2043To2044

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2044To2045

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2045

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30665,31005)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6473,.truncation 4⟩, ⟨17139,.truncation 2⟩, ⟨17947,.fallback⟩, ⟨18383,.truncation 0⟩, ⟨18747,.fallback⟩, ⟨27805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11806,.truncation 3⟩, ⟨22472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15959,.truncation 2⟩, ⟨17139,.neighbor⟩, ⟨17939,.truncation 2⟩, ⟨17947,.fallback⟩, ⟨18383,.truncation 0⟩, ⟨18747,.fallback⟩, ⟨28605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12606,.truncation 3⟩, ⟨22088,.truncation 1⟩, ⟨22472,.neighbor⟩, ⟨23272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18739,.truncation 2⟩, ⟨18747,.fallback⟩, ⟨29405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22088,.truncation 1⟩, ⟨23272,.neighbor⟩, ⟨24072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17139,17947), (18383,18747)]
  | 1, true => [(17939,17947), (18383,18747)]
  | 2, true => [(18739,18747)]
  | _, _ => []

end Stage2045

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2045.overrides,Stage2045.pieces⟩,Stage2045.quadraticRuns⟩,Stage2045.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2045 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6133 (ordinaryHeadBands% 6133,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2044 Rebate800OrdinaryScanReads2043To2044.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2044<headSlot k) (high : headSlot k≤2045) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2045 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2045 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2045=6133 by decide +kernel] at lower
  rw [show firstHeadScore 2045=6133 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6133≤k := lower.trans starts
  have beforeEnd : k<6141 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2044 2045
    Rebate800OrdinaryScanReads2043To2044.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2044To2045

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2045To2046

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2046

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30685,31001)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6453,.truncation 4⟩, ⟨17127,.truncation 2⟩, ⟨17935,.fallback⟩, ⟨18395,.truncation 0⟩, ⟨18735,.fallback⟩, ⟨27801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11790,.truncation 3⟩, ⟨22464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15947,.truncation 2⟩, ⟨17127,.neighbor⟩, ⟨17927,.truncation 2⟩, ⟨17935,.fallback⟩, ⟨18395,.truncation 0⟩, ⟨18735,.fallback⟩, ⟨28601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12590,.truncation 3⟩, ⟨22080,.truncation 1⟩, ⟨22464,.neighbor⟩, ⟨23264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18727,.truncation 2⟩, ⟨18735,.fallback⟩, ⟨29401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22080,.truncation 1⟩, ⟨23264,.neighbor⟩, ⟨24064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17127,17935), (18395,18735)]
  | 1, true => [(17927,17935), (18395,18735)]
  | 2, true => [(18727,18735)]
  | _, _ => []

end Stage2046

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2046.overrides,Stage2046.pieces⟩,Stage2046.quadraticRuns⟩,Stage2046.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2046 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6137 (ordinaryHeadBands% 6137,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2045 Rebate800OrdinaryScanReads2044To2045.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2045<headSlot k) (high : headSlot k≤2046) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2046 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2046 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2046=6137 by decide +kernel] at lower
  rw [show firstHeadScore 2046=6137 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6137≤k := lower.trans starts
  have beforeEnd : k<6145 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2045 2046
    Rebate800OrdinaryScanReads2044To2045.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2045To2046

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2046To2047

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2047

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30705,30997)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6433,.truncation 4⟩, ⟨17115,.truncation 2⟩, ⟨17923,.fallback⟩, ⟨18407,.truncation 0⟩, ⟨18723,.fallback⟩, ⟨27797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11774,.truncation 3⟩, ⟨22456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15935,.truncation 2⟩, ⟨17115,.neighbor⟩, ⟨17915,.truncation 2⟩, ⟨17923,.fallback⟩, ⟨18407,.truncation 0⟩, ⟨18723,.fallback⟩, ⟨28597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12574,.truncation 3⟩, ⟨22072,.truncation 1⟩, ⟨22456,.neighbor⟩, ⟨23256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18715,.truncation 2⟩, ⟨18723,.fallback⟩, ⟨29397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22072,.truncation 1⟩, ⟨23256,.neighbor⟩, ⟨24056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17115,17923), (18407,18723)]
  | 1, true => [(17915,17923), (18407,18723)]
  | 2, true => [(18715,18723)]
  | _, _ => []

end Stage2047

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2047.overrides,Stage2047.pieces⟩,Stage2047.quadraticRuns⟩,Stage2047.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2047 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6141 (ordinaryHeadBands% 6141,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2046 Rebate800OrdinaryScanReads2045To2046.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2046<headSlot k) (high : headSlot k≤2047) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2047 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2047 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2047=6141 by decide +kernel] at lower
  rw [show firstHeadScore 2047=6141 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6141≤k := lower.trans starts
  have beforeEnd : k<6149 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2046 2047
    Rebate800OrdinaryScanReads2045To2046.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2046To2047

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2047To2048

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2048

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30725,30993)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6413,.truncation 4⟩, ⟨17103,.truncation 2⟩, ⟨17911,.fallback⟩, ⟨18419,.truncation 0⟩, ⟨18711,.fallback⟩, ⟨27793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11758,.truncation 3⟩, ⟨22448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15923,.truncation 2⟩, ⟨17103,.neighbor⟩, ⟨17903,.truncation 2⟩, ⟨17911,.fallback⟩, ⟨18419,.truncation 0⟩, ⟨18711,.fallback⟩, ⟨28593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12558,.truncation 3⟩, ⟨22064,.truncation 1⟩, ⟨22448,.neighbor⟩, ⟨23248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18703,.truncation 2⟩, ⟨18711,.fallback⟩, ⟨29393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22064,.truncation 1⟩, ⟨23248,.neighbor⟩, ⟨24048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17103,17911), (18419,18711)]
  | 1, true => [(17903,17911), (18419,18711)]
  | 2, true => [(18703,18711)]
  | _, _ => []

end Stage2048

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2048.overrides,Stage2048.pieces⟩,Stage2048.quadraticRuns⟩,Stage2048.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2048 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6145 (ordinaryHeadBands% 6145,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2047 Rebate800OrdinaryScanReads2046To2047.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2047<headSlot k) (high : headSlot k≤2048) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2048 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2048 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2048=6145 by decide +kernel] at lower
  rw [show firstHeadScore 2048=6145 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6145≤k := lower.trans starts
  have beforeEnd : k<6153 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2047 2048
    Rebate800OrdinaryScanReads2046To2047.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2047To2048

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2048To2049

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2049

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30745,30989)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6393,.truncation 4⟩, ⟨17091,.truncation 2⟩, ⟨17899,.fallback⟩, ⟨18431,.truncation 0⟩, ⟨18699,.fallback⟩, ⟨27789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11742,.truncation 3⟩, ⟨22440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15911,.truncation 2⟩, ⟨17091,.neighbor⟩, ⟨17891,.truncation 2⟩, ⟨17899,.fallback⟩, ⟨18431,.truncation 0⟩, ⟨18699,.fallback⟩, ⟨28589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12542,.truncation 3⟩, ⟨22056,.truncation 1⟩, ⟨22440,.neighbor⟩, ⟨23240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18691,.truncation 2⟩, ⟨18699,.fallback⟩, ⟨29389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22056,.truncation 1⟩, ⟨23240,.neighbor⟩, ⟨24040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17091,17899), (18431,18699)]
  | 1, true => [(17891,17899), (18431,18699)]
  | 2, true => [(18691,18699)]
  | _, _ => []

end Stage2049

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2049.overrides,Stage2049.pieces⟩,Stage2049.quadraticRuns⟩,Stage2049.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2049 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6149 (ordinaryHeadBands% 6149,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2048 Rebate800OrdinaryScanReads2047To2048.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2048<headSlot k) (high : headSlot k≤2049) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2049 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2049 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2049=6149 by decide +kernel] at lower
  rw [show firstHeadScore 2049=6149 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6149≤k := lower.trans starts
  have beforeEnd : k<6157 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2048 2049
    Rebate800OrdinaryScanReads2047To2048.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2048To2049

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2049To2050

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2050

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30765,30985)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6373,.truncation 4⟩, ⟨17079,.truncation 2⟩, ⟨17887,.fallback⟩, ⟨18443,.truncation 0⟩, ⟨18687,.fallback⟩, ⟨27785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11726,.truncation 3⟩, ⟨22432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15899,.truncation 2⟩, ⟨17079,.neighbor⟩, ⟨17879,.truncation 2⟩, ⟨17887,.fallback⟩, ⟨18443,.truncation 0⟩, ⟨18687,.fallback⟩, ⟨28585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12526,.truncation 3⟩, ⟨22048,.truncation 1⟩, ⟨22432,.neighbor⟩, ⟨23232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18679,.truncation 2⟩, ⟨18687,.fallback⟩, ⟨29385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22048,.truncation 1⟩, ⟨23232,.neighbor⟩, ⟨24032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17079,17887), (18443,18687)]
  | 1, true => [(17879,17887), (18443,18687)]
  | 2, true => [(18679,18687)]
  | _, _ => []

end Stage2050

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2050.overrides,Stage2050.pieces⟩,Stage2050.quadraticRuns⟩,Stage2050.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2050 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6153 (ordinaryHeadBands% 6153,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2049 Rebate800OrdinaryScanReads2048To2049.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2049<headSlot k) (high : headSlot k≤2050) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2050 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2050 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2050=6153 by decide +kernel] at lower
  rw [show firstHeadScore 2050=6153 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6153≤k := lower.trans starts
  have beforeEnd : k<6161 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2049 2050
    Rebate800OrdinaryScanReads2048To2049.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2049To2050

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2050To2051

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2051

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30785,30981)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6353,.truncation 4⟩, ⟨17067,.truncation 2⟩, ⟨17875,.fallback⟩, ⟨18455,.truncation 0⟩, ⟨18675,.fallback⟩, ⟨27781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11710,.truncation 3⟩, ⟨22424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15887,.truncation 2⟩, ⟨17067,.neighbor⟩, ⟨17867,.truncation 2⟩, ⟨17875,.fallback⟩, ⟨18455,.truncation 0⟩, ⟨18675,.fallback⟩, ⟨28581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12510,.truncation 3⟩, ⟨22040,.truncation 1⟩, ⟨22424,.neighbor⟩, ⟨23224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18667,.truncation 2⟩, ⟨18675,.fallback⟩, ⟨29381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22040,.truncation 1⟩, ⟨23224,.neighbor⟩, ⟨24024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17067,17875), (18455,18675)]
  | 1, true => [(17867,17875), (18455,18675)]
  | 2, true => [(18667,18675)]
  | _, _ => []

end Stage2051

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2051.overrides,Stage2051.pieces⟩,Stage2051.quadraticRuns⟩,Stage2051.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2051 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6157 (ordinaryHeadBands% 6157,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2050 Rebate800OrdinaryScanReads2049To2050.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2050<headSlot k) (high : headSlot k≤2051) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2051 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2051 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2051=6157 by decide +kernel] at lower
  rw [show firstHeadScore 2051=6157 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6157≤k := lower.trans starts
  have beforeEnd : k<6165 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2050 2051
    Rebate800OrdinaryScanReads2049To2050.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2050To2051

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2051To2052

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2052

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30805,30977)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6333,.truncation 4⟩, ⟨17055,.truncation 2⟩, ⟨17863,.fallback⟩, ⟨18467,.truncation 0⟩, ⟨18663,.fallback⟩, ⟨27777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11694,.truncation 3⟩, ⟨22416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15875,.truncation 2⟩, ⟨17055,.neighbor⟩, ⟨17855,.truncation 2⟩, ⟨17863,.fallback⟩, ⟨18467,.truncation 0⟩, ⟨18663,.fallback⟩, ⟨28577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12494,.truncation 3⟩, ⟨22032,.truncation 1⟩, ⟨22416,.neighbor⟩, ⟨23216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18655,.truncation 2⟩, ⟨18663,.fallback⟩, ⟨29377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22032,.truncation 1⟩, ⟨23216,.neighbor⟩, ⟨24016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17055,17863), (18467,18663)]
  | 1, true => [(17855,17863), (18467,18663)]
  | 2, true => [(18655,18663)]
  | _, _ => []

end Stage2052

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2052.overrides,Stage2052.pieces⟩,Stage2052.quadraticRuns⟩,Stage2052.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2052 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6161 (ordinaryHeadBands% 6161,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2051 Rebate800OrdinaryScanReads2050To2051.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2051<headSlot k) (high : headSlot k≤2052) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2052 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2052 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2052=6161 by decide +kernel] at lower
  rw [show firstHeadScore 2052=6161 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6161≤k := lower.trans starts
  have beforeEnd : k<6169 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2051 2052
    Rebate800OrdinaryScanReads2050To2051.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2051To2052

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2052To2053

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2053

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30825,30973)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6313,.truncation 4⟩, ⟨17043,.truncation 2⟩, ⟨17851,.fallback⟩, ⟨18479,.truncation 0⟩, ⟨18651,.fallback⟩, ⟨27773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11678,.truncation 3⟩, ⟨22408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15863,.truncation 2⟩, ⟨17043,.neighbor⟩, ⟨17843,.truncation 2⟩, ⟨17851,.fallback⟩, ⟨18479,.truncation 0⟩, ⟨18651,.fallback⟩, ⟨28573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12478,.truncation 3⟩, ⟨22024,.truncation 1⟩, ⟨22408,.neighbor⟩, ⟨23208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18643,.truncation 2⟩, ⟨18651,.fallback⟩, ⟨29373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22024,.truncation 1⟩, ⟨23208,.neighbor⟩, ⟨24008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17043,17851), (18479,18651)]
  | 1, true => [(17843,17851), (18479,18651)]
  | 2, true => [(18643,18651)]
  | _, _ => []

end Stage2053

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2053.overrides,Stage2053.pieces⟩,Stage2053.quadraticRuns⟩,Stage2053.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2053 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6165 (ordinaryHeadBands% 6165,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2052 Rebate800OrdinaryScanReads2051To2052.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2052<headSlot k) (high : headSlot k≤2053) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2053 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2053 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2053=6165 by decide +kernel] at lower
  rw [show firstHeadScore 2053=6165 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6165≤k := lower.trans starts
  have beforeEnd : k<6173 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2052 2053
    Rebate800OrdinaryScanReads2051To2052.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2052To2053

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2053To2054

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2054

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30845,30969)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6293,.truncation 4⟩, ⟨17031,.truncation 2⟩, ⟨17839,.fallback⟩, ⟨18491,.truncation 0⟩, ⟨18639,.fallback⟩, ⟨27769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11662,.truncation 3⟩, ⟨22400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15851,.truncation 2⟩, ⟨17031,.neighbor⟩, ⟨17831,.truncation 2⟩, ⟨17839,.fallback⟩, ⟨18491,.truncation 0⟩, ⟨18639,.fallback⟩, ⟨28569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12462,.truncation 3⟩, ⟨22016,.truncation 1⟩, ⟨22400,.neighbor⟩, ⟨23200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18631,.truncation 2⟩, ⟨18639,.fallback⟩, ⟨29369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22016,.truncation 1⟩, ⟨23200,.neighbor⟩, ⟨24000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17031,17839), (18491,18639)]
  | 1, true => [(17831,17839), (18491,18639)]
  | 2, true => [(18631,18639)]
  | _, _ => []

end Stage2054

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2054.overrides,Stage2054.pieces⟩,Stage2054.quadraticRuns⟩,Stage2054.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2054 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6169 (ordinaryHeadBands% 6169,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2053 Rebate800OrdinaryScanReads2052To2053.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2053<headSlot k) (high : headSlot k≤2054) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2054 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2054 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2054=6169 by decide +kernel] at lower
  rw [show firstHeadScore 2054=6169 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6169≤k := lower.trans starts
  have beforeEnd : k<6177 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2053 2054
    Rebate800OrdinaryScanReads2052To2053.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2053To2054

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2054To2055

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2055

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30865,30965)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6273,.truncation 4⟩, ⟨17019,.truncation 2⟩, ⟨17827,.fallback⟩, ⟨18503,.truncation 0⟩, ⟨18627,.fallback⟩, ⟨27765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11646,.truncation 3⟩, ⟨22392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15839,.truncation 2⟩, ⟨17019,.neighbor⟩, ⟨17819,.truncation 2⟩, ⟨17827,.fallback⟩, ⟨18503,.truncation 0⟩, ⟨18627,.fallback⟩, ⟨28565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12446,.truncation 3⟩, ⟨22008,.truncation 1⟩, ⟨22392,.neighbor⟩, ⟨23192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18619,.truncation 2⟩, ⟨18627,.fallback⟩, ⟨29365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22008,.truncation 1⟩, ⟨23192,.neighbor⟩, ⟨23992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17019,17827), (18503,18627)]
  | 1, true => [(17819,17827), (18503,18627)]
  | 2, true => [(18619,18627)]
  | _, _ => []

end Stage2055

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2055.overrides,Stage2055.pieces⟩,Stage2055.quadraticRuns⟩,Stage2055.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2055 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6173 (ordinaryHeadBands% 6173,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2054 Rebate800OrdinaryScanReads2053To2054.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2054<headSlot k) (high : headSlot k≤2055) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2055 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2055 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2055=6173 by decide +kernel] at lower
  rw [show firstHeadScore 2055=6173 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6173≤k := lower.trans starts
  have beforeEnd : k<6181 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2054 2055
    Rebate800OrdinaryScanReads2053To2054.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2054To2055

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2055To2056

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2056

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30885,30961)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6253,.truncation 4⟩, ⟨17007,.truncation 2⟩, ⟨17815,.fallback⟩, ⟨18515,.truncation 0⟩, ⟨18615,.fallback⟩, ⟨27761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11630,.truncation 3⟩, ⟨22384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15827,.truncation 2⟩, ⟨17007,.neighbor⟩, ⟨17807,.truncation 2⟩, ⟨17815,.fallback⟩, ⟨18515,.truncation 0⟩, ⟨18615,.fallback⟩, ⟨28561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12430,.truncation 3⟩, ⟨22000,.truncation 1⟩, ⟨22384,.neighbor⟩, ⟨23184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18607,.truncation 2⟩, ⟨18615,.fallback⟩, ⟨29361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22000,.truncation 1⟩, ⟨23184,.neighbor⟩, ⟨23984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(17007,17815), (18515,18615)]
  | 1, true => [(17807,17815), (18515,18615)]
  | 2, true => [(18607,18615)]
  | _, _ => []

end Stage2056

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2056.overrides,Stage2056.pieces⟩,Stage2056.quadraticRuns⟩,Stage2056.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2056.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6177 (ordinaryHeadBands% 6177,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2055 Rebate800OrdinaryScanReads2054To2055.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2055<headSlot k) (high : headSlot k≤2056) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2056 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2056 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2056=6177 by decide +kernel] at lower
  rw [show firstHeadScore 2056=6177 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6177≤k := lower.trans starts
  have beforeEnd : k<6185 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2055 2056
    Rebate800OrdinaryScanReads2054To2055.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2055To2056

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2024To2056

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2024 2056 Rebate800OrdinaryBoundary2024.packed Rebate800OrdinaryBoundary2056.packed :=
  (((((((((((((((((((((((((((((((Rebate800OrdinaryScanReads2024To2025.block).append Rebate800OrdinaryScanReads2025To2026.block).append Rebate800OrdinaryScanReads2026To2027.block).append Rebate800OrdinaryScanReads2027To2028.block).append Rebate800OrdinaryScanReads2028To2029.block).append Rebate800OrdinaryScanReads2029To2030.block).append Rebate800OrdinaryScanReads2030To2031.block).append Rebate800OrdinaryScanReads2031To2032.block).append Rebate800OrdinaryScanReads2032To2033.block).append Rebate800OrdinaryScanReads2033To2034.block).append Rebate800OrdinaryScanReads2034To2035.block).append Rebate800OrdinaryScanReads2035To2036.block).append Rebate800OrdinaryScanReads2036To2037.block).append Rebate800OrdinaryScanReads2037To2038.block).append Rebate800OrdinaryScanReads2038To2039.block).append Rebate800OrdinaryScanReads2039To2040.block).append Rebate800OrdinaryScanReads2040To2041.block).append Rebate800OrdinaryScanReads2041To2042.block).append Rebate800OrdinaryScanReads2042To2043.block).append Rebate800OrdinaryScanReads2043To2044.block).append Rebate800OrdinaryScanReads2044To2045.block).append Rebate800OrdinaryScanReads2045To2046.block).append Rebate800OrdinaryScanReads2046To2047.block).append Rebate800OrdinaryScanReads2047To2048.block).append Rebate800OrdinaryScanReads2048To2049.block).append Rebate800OrdinaryScanReads2049To2050.block).append Rebate800OrdinaryScanReads2050To2051.block).append Rebate800OrdinaryScanReads2051To2052.block).append Rebate800OrdinaryScanReads2052To2053.block).append Rebate800OrdinaryScanReads2053To2054.block).append Rebate800OrdinaryScanReads2054To2055.block).append Rebate800OrdinaryScanReads2055To2056.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2024To2056
