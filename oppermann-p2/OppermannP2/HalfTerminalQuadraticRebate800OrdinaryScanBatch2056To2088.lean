import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2056
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary2088

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2056To2057

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2057

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30905,30957)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6233,.truncation 4⟩, ⟨16995,.truncation 2⟩, ⟨17803,.fallback⟩, ⟨18527,.truncation 0⟩, ⟨18603,.fallback⟩, ⟨27757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11614,.truncation 3⟩, ⟨22376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15815,.truncation 2⟩, ⟨16995,.neighbor⟩, ⟨17795,.truncation 2⟩, ⟨17803,.fallback⟩, ⟨18527,.truncation 0⟩, ⟨18603,.fallback⟩, ⟨28557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12414,.truncation 3⟩, ⟨21992,.truncation 1⟩, ⟨22376,.neighbor⟩, ⟨23176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18595,.truncation 2⟩, ⟨18603,.fallback⟩, ⟨29357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21992,.truncation 1⟩, ⟨23176,.neighbor⟩, ⟨23976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16995,17803), (18527,18603)]
  | 1, true => [(17795,17803), (18527,18603)]
  | 2, true => [(18595,18603)]
  | _, _ => []

end Stage2057

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2057.overrides,Stage2057.pieces⟩,Stage2057.quadraticRuns⟩,Stage2057.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2057 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6181 (ordinaryHeadBands% 6181,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2056 Rebate800OrdinaryBoundary2056.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2056<headSlot k) (high : headSlot k≤2057) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2057 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2057 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2057=6181 by decide +kernel] at lower
  rw [show firstHeadScore 2057=6181 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6181≤k := lower.trans starts
  have beforeEnd : k<6189 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2056 2057
    Rebate800OrdinaryBoundary2056.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2056To2057

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2057To2058

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2058

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30925,30953)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6213,.truncation 4⟩, ⟨16983,.truncation 2⟩, ⟨17791,.fallback⟩, ⟨18539,.truncation 0⟩, ⟨18591,.fallback⟩, ⟨27753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11598,.truncation 3⟩, ⟨22368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15803,.truncation 2⟩, ⟨16983,.neighbor⟩, ⟨17783,.truncation 2⟩, ⟨17791,.fallback⟩, ⟨18539,.truncation 0⟩, ⟨18591,.fallback⟩, ⟨28553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12398,.truncation 3⟩, ⟨21984,.truncation 1⟩, ⟨22368,.neighbor⟩, ⟨23168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18583,.truncation 2⟩, ⟨18591,.fallback⟩, ⟨29353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21984,.truncation 1⟩, ⟨23168,.neighbor⟩, ⟨23968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16983,17791), (18539,18591)]
  | 1, true => [(17783,17791), (18539,18591)]
  | 2, true => [(18583,18591)]
  | _, _ => []

end Stage2058

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2058.overrides,Stage2058.pieces⟩,Stage2058.quadraticRuns⟩,Stage2058.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2058 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6185 (ordinaryHeadBands% 6185,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2057 Rebate800OrdinaryScanReads2056To2057.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2057<headSlot k) (high : headSlot k≤2058) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2058 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2058 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2058=6185 by decide +kernel] at lower
  rw [show firstHeadScore 2058=6185 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6185≤k := lower.trans starts
  have beforeEnd : k<6193 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2057 2058
    Rebate800OrdinaryScanReads2056To2057.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2057To2058

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2058To2059

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2059

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30945,30949)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨6193,.truncation 4⟩, ⟨16971,.truncation 2⟩, ⟨17779,.fallback⟩, ⟨18551,.truncation 0⟩, ⟨18579,.fallback⟩, ⟨27749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11582,.truncation 3⟩, ⟨22360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15791,.truncation 2⟩, ⟨16971,.neighbor⟩, ⟨17771,.truncation 2⟩, ⟨17779,.fallback⟩, ⟨18551,.truncation 0⟩, ⟨18579,.fallback⟩, ⟨28549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨12382,.truncation 3⟩, ⟨21976,.truncation 1⟩, ⟨22360,.neighbor⟩, ⟨23160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18571,.truncation 2⟩, ⟨18579,.fallback⟩, ⟨29349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21976,.truncation 1⟩, ⟨23160,.neighbor⟩, ⟨23960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16971,17779), (18551,18579)]
  | 1, true => [(17771,17779), (18551,18579)]
  | 2, true => [(18571,18579)]
  | _, _ => []

end Stage2059

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2059.overrides,Stage2059.pieces⟩,Stage2059.quadraticRuns⟩,Stage2059.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2059 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6189 (ordinaryHeadBands% 6189,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2058 Rebate800OrdinaryScanReads2057To2058.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2058<headSlot k) (high : headSlot k≤2059) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2059 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2059 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2059=6189 by decide +kernel] at lower
  rw [show firstHeadScore 2059=6189 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6189≤k := lower.trans starts
  have beforeEnd : k<6197 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2058 2059
    Rebate800OrdinaryScanReads2057To2058.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2058To2059

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2059To2060

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2060

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16959,.truncation 2⟩, ⟨17767,.fallback⟩, ⟨18563,.truncation 0⟩, ⟨18567,.fallback⟩, ⟨27745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11566,.truncation 3⟩, ⟨22352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15779,.truncation 2⟩, ⟨16959,.neighbor⟩, ⟨17759,.truncation 2⟩, ⟨17767,.fallback⟩, ⟨18563,.truncation 0⟩, ⟨18567,.fallback⟩, ⟨28545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21968,.truncation 1⟩, ⟨22352,.neighbor⟩, ⟨23152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21968,.truncation 1⟩, ⟨23152,.neighbor⟩, ⟨23952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16959,17767), (18563,18567)]
  | 1, true => [(17759,17767), (18563,18567)]
  | _, _ => []

end Stage2060

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2060.overrides,Stage2060.pieces⟩,Stage2060.quadraticRuns⟩,Stage2060.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2060 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6193 (ordinaryHeadBands% 6193,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2059 Rebate800OrdinaryScanReads2058To2059.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2059<headSlot k) (high : headSlot k≤2060) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2060 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2060 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2060=6193 by decide +kernel] at lower
  rw [show firstHeadScore 2060=6193 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6193≤k := lower.trans starts
  have beforeEnd : k<6201 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2059 2060
    Rebate800OrdinaryScanReads2058To2059.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2059To2060

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2060To2061

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2061

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16947,.truncation 2⟩, ⟨17755,.fallback⟩, ⟨27741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11550,.truncation 3⟩, ⟨22344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15767,.truncation 2⟩, ⟨16947,.neighbor⟩, ⟨17747,.truncation 2⟩, ⟨17755,.fallback⟩, ⟨28541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21960,.truncation 1⟩, ⟨22344,.neighbor⟩, ⟨23144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21960,.truncation 1⟩, ⟨23144,.neighbor⟩, ⟨23944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16947,17755)]
  | 1, true => [(17747,17755)]
  | _, _ => []

end Stage2061

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2061.overrides,Stage2061.pieces⟩,Stage2061.quadraticRuns⟩,Stage2061.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2061 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6197 (ordinaryHeadBands% 6197,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2060 Rebate800OrdinaryScanReads2059To2060.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2060<headSlot k) (high : headSlot k≤2061) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2061 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2061 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2061=6197 by decide +kernel] at lower
  rw [show firstHeadScore 2061=6197 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6197≤k := lower.trans starts
  have beforeEnd : k<6205 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2060 2061
    Rebate800OrdinaryScanReads2059To2060.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2060To2061

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2061To2062

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2062

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16935,.truncation 2⟩, ⟨17743,.fallback⟩, ⟨27737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11534,.truncation 3⟩, ⟨22336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15755,.truncation 2⟩, ⟨16935,.neighbor⟩, ⟨17735,.truncation 2⟩, ⟨17743,.fallback⟩, ⟨28537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21952,.truncation 1⟩, ⟨22336,.neighbor⟩, ⟨23136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21952,.truncation 1⟩, ⟨23136,.neighbor⟩, ⟨23936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16935,17743)]
  | 1, true => [(17735,17743)]
  | _, _ => []

end Stage2062

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2062.overrides,Stage2062.pieces⟩,Stage2062.quadraticRuns⟩,Stage2062.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2062 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6201 (ordinaryHeadBands% 6201,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2061 Rebate800OrdinaryScanReads2060To2061.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2061<headSlot k) (high : headSlot k≤2062) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2062 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2062 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2062=6201 by decide +kernel] at lower
  rw [show firstHeadScore 2062=6201 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6201≤k := lower.trans starts
  have beforeEnd : k<6209 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2061 2062
    Rebate800OrdinaryScanReads2060To2061.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2061To2062

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2062To2063

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2063

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16923,.truncation 2⟩, ⟨17731,.fallback⟩, ⟨27733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11518,.truncation 3⟩, ⟨22328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15743,.truncation 2⟩, ⟨16923,.neighbor⟩, ⟨17723,.truncation 2⟩, ⟨17731,.fallback⟩, ⟨28533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21944,.truncation 1⟩, ⟨22328,.neighbor⟩, ⟨23128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21944,.truncation 1⟩, ⟨23128,.neighbor⟩, ⟨23928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16923,17731)]
  | 1, true => [(17723,17731)]
  | _, _ => []

end Stage2063

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2063.overrides,Stage2063.pieces⟩,Stage2063.quadraticRuns⟩,Stage2063.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2063 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6205 (ordinaryHeadBands% 6205,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2062 Rebate800OrdinaryScanReads2061To2062.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2062<headSlot k) (high : headSlot k≤2063) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2063 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2063 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2063=6205 by decide +kernel] at lower
  rw [show firstHeadScore 2063=6205 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6205≤k := lower.trans starts
  have beforeEnd : k<6213 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2062 2063
    Rebate800OrdinaryScanReads2061To2062.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2062To2063

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2063To2064

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2064

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16911,.truncation 2⟩, ⟨17719,.fallback⟩, ⟨27729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11502,.truncation 3⟩, ⟨22320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15731,.truncation 2⟩, ⟨16911,.neighbor⟩, ⟨17711,.truncation 2⟩, ⟨17719,.fallback⟩, ⟨28529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21936,.truncation 1⟩, ⟨22320,.neighbor⟩, ⟨23120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21936,.truncation 1⟩, ⟨23120,.neighbor⟩, ⟨23920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16911,17719)]
  | 1, true => [(17711,17719)]
  | _, _ => []

end Stage2064

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2064.overrides,Stage2064.pieces⟩,Stage2064.quadraticRuns⟩,Stage2064.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2064 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6209 (ordinaryHeadBands% 6209,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2063 Rebate800OrdinaryScanReads2062To2063.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2063<headSlot k) (high : headSlot k≤2064) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2064 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2064 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2064=6209 by decide +kernel] at lower
  rw [show firstHeadScore 2064=6209 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6209≤k := lower.trans starts
  have beforeEnd : k<6217 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2063 2064
    Rebate800OrdinaryScanReads2062To2063.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2063To2064

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2064To2065

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2065

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16899,.truncation 2⟩, ⟨17707,.fallback⟩, ⟨27725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11486,.truncation 3⟩, ⟨22312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15719,.truncation 2⟩, ⟨16899,.neighbor⟩, ⟨17699,.truncation 2⟩, ⟨17707,.fallback⟩, ⟨28525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21928,.truncation 1⟩, ⟨22312,.neighbor⟩, ⟨23112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21928,.truncation 1⟩, ⟨23112,.neighbor⟩, ⟨23912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16899,17707)]
  | 1, true => [(17699,17707)]
  | _, _ => []

end Stage2065

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2065.overrides,Stage2065.pieces⟩,Stage2065.quadraticRuns⟩,Stage2065.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2065 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6213 (ordinaryHeadBands% 6213,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2064 Rebate800OrdinaryScanReads2063To2064.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2064<headSlot k) (high : headSlot k≤2065) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2065 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2065 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2065=6213 by decide +kernel] at lower
  rw [show firstHeadScore 2065=6213 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6213≤k := lower.trans starts
  have beforeEnd : k<6221 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2064 2065
    Rebate800OrdinaryScanReads2063To2064.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2064To2065

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2065To2066

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2066

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16887,.truncation 2⟩, ⟨17695,.fallback⟩, ⟨27721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11470,.truncation 3⟩, ⟨22304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15707,.truncation 2⟩, ⟨16887,.neighbor⟩, ⟨17687,.truncation 2⟩, ⟨17695,.fallback⟩, ⟨28521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21919,.truncation 1⟩, ⟨22304,.neighbor⟩, ⟨23104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21919,.truncation 1⟩, ⟨23104,.neighbor⟩, ⟨23904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16887,17695)]
  | 1, true => [(17687,17695)]
  | _, _ => []

end Stage2066

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2066.overrides,Stage2066.pieces⟩,Stage2066.quadraticRuns⟩,Stage2066.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2066 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6217 (ordinaryHeadBands% 6217,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2065 Rebate800OrdinaryScanReads2064To2065.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2065<headSlot k) (high : headSlot k≤2066) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2066 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2066 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2066=6217 by decide +kernel] at lower
  rw [show firstHeadScore 2066=6217 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6217≤k := lower.trans starts
  have beforeEnd : k<6225 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2065 2066
    Rebate800OrdinaryScanReads2064To2065.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2065To2066

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2066To2067

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2067

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16875,.truncation 2⟩, ⟨17683,.fallback⟩, ⟨27717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11454,.truncation 3⟩, ⟨22296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15695,.truncation 2⟩, ⟨16875,.neighbor⟩, ⟨17675,.truncation 2⟩, ⟨17683,.fallback⟩, ⟨28517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21911,.truncation 1⟩, ⟨22296,.neighbor⟩, ⟨23096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21911,.truncation 1⟩, ⟨23096,.neighbor⟩, ⟨23896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16875,17683)]
  | 1, true => [(17675,17683)]
  | _, _ => []

end Stage2067

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2067.overrides,Stage2067.pieces⟩,Stage2067.quadraticRuns⟩,Stage2067.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2067 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6221 (ordinaryHeadBands% 6221,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2066 Rebate800OrdinaryScanReads2065To2066.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2066<headSlot k) (high : headSlot k≤2067) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2067 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2067 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2067=6221 by decide +kernel] at lower
  rw [show firstHeadScore 2067=6221 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6221≤k := lower.trans starts
  have beforeEnd : k<6229 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2066 2067
    Rebate800OrdinaryScanReads2065To2066.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2066To2067

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2067To2068

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2068

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16863,.truncation 2⟩, ⟨17671,.fallback⟩, ⟨27713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11438,.truncation 3⟩, ⟨22288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15683,.truncation 2⟩, ⟨16863,.neighbor⟩, ⟨17663,.truncation 2⟩, ⟨17671,.fallback⟩, ⟨28513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21903,.truncation 1⟩, ⟨22288,.neighbor⟩, ⟨23088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21903,.truncation 1⟩, ⟨23088,.neighbor⟩, ⟨23888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16863,17671)]
  | 1, true => [(17663,17671)]
  | _, _ => []

end Stage2068

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2068.overrides,Stage2068.pieces⟩,Stage2068.quadraticRuns⟩,Stage2068.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2068 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6225 (ordinaryHeadBands% 6225,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2067 Rebate800OrdinaryScanReads2066To2067.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2067<headSlot k) (high : headSlot k≤2068) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2068 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2068 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2068=6225 by decide +kernel] at lower
  rw [show firstHeadScore 2068=6225 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6225≤k := lower.trans starts
  have beforeEnd : k<6233 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2067 2068
    Rebate800OrdinaryScanReads2066To2067.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2067To2068

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2068To2069

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2069

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16851,.truncation 2⟩, ⟨17659,.fallback⟩, ⟨27709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11422,.truncation 3⟩, ⟨22280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15671,.truncation 2⟩, ⟨16851,.neighbor⟩, ⟨17651,.truncation 2⟩, ⟨17659,.fallback⟩, ⟨28509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21895,.truncation 1⟩, ⟨22280,.neighbor⟩, ⟨23080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21895,.truncation 1⟩, ⟨23080,.neighbor⟩, ⟨23880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16851,17659)]
  | 1, true => [(17651,17659)]
  | _, _ => []

end Stage2069

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2069.overrides,Stage2069.pieces⟩,Stage2069.quadraticRuns⟩,Stage2069.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2069 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6229 (ordinaryHeadBands% 6229,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2068 Rebate800OrdinaryScanReads2067To2068.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2068<headSlot k) (high : headSlot k≤2069) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2069 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2069 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2069=6229 by decide +kernel] at lower
  rw [show firstHeadScore 2069=6229 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6229≤k := lower.trans starts
  have beforeEnd : k<6237 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2068 2069
    Rebate800OrdinaryScanReads2067To2068.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2068To2069

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2069To2070

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2070

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16839,.truncation 2⟩, ⟨17647,.fallback⟩, ⟨27705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11406,.truncation 3⟩, ⟨22272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15659,.truncation 2⟩, ⟨16839,.neighbor⟩, ⟨17639,.truncation 2⟩, ⟨17647,.fallback⟩, ⟨28505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21887,.truncation 1⟩, ⟨22272,.neighbor⟩, ⟨23072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21887,.truncation 1⟩, ⟨23072,.neighbor⟩, ⟨23872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16839,17647)]
  | 1, true => [(17639,17647)]
  | _, _ => []

end Stage2070

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2070.overrides,Stage2070.pieces⟩,Stage2070.quadraticRuns⟩,Stage2070.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2070 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6233 (ordinaryHeadBands% 6233,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2069 Rebate800OrdinaryScanReads2068To2069.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2069<headSlot k) (high : headSlot k≤2070) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2070 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2070 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2070=6233 by decide +kernel] at lower
  rw [show firstHeadScore 2070=6233 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6233≤k := lower.trans starts
  have beforeEnd : k<6241 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2069 2070
    Rebate800OrdinaryScanReads2068To2069.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2069To2070

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2070To2071

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2071

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16827,.truncation 2⟩, ⟨17635,.fallback⟩, ⟨27701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11390,.truncation 3⟩, ⟨22264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15647,.truncation 2⟩, ⟨16827,.neighbor⟩, ⟨17627,.truncation 2⟩, ⟨17635,.fallback⟩, ⟨28501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21879,.truncation 1⟩, ⟨22264,.neighbor⟩, ⟨23064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21879,.truncation 1⟩, ⟨23064,.neighbor⟩, ⟨23864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16827,17635)]
  | 1, true => [(17627,17635)]
  | _, _ => []

end Stage2071

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2071.overrides,Stage2071.pieces⟩,Stage2071.quadraticRuns⟩,Stage2071.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2071 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6237 (ordinaryHeadBands% 6237,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2070 Rebate800OrdinaryScanReads2069To2070.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2070<headSlot k) (high : headSlot k≤2071) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2071 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2071 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2071=6237 by decide +kernel] at lower
  rw [show firstHeadScore 2071=6237 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6237≤k := lower.trans starts
  have beforeEnd : k<6245 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2070 2071
    Rebate800OrdinaryScanReads2069To2070.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2070To2071

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2071To2072

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2072

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16815,.truncation 2⟩, ⟨17623,.fallback⟩, ⟨27697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11374,.truncation 3⟩, ⟨22256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15635,.truncation 2⟩, ⟨16815,.neighbor⟩, ⟨17615,.truncation 2⟩, ⟨17623,.fallback⟩, ⟨28497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21871,.truncation 1⟩, ⟨22256,.neighbor⟩, ⟨23056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21871,.truncation 1⟩, ⟨23056,.neighbor⟩, ⟨23856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16815,17623)]
  | 1, true => [(17615,17623)]
  | _, _ => []

end Stage2072

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2072.overrides,Stage2072.pieces⟩,Stage2072.quadraticRuns⟩,Stage2072.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2072 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6241 (ordinaryHeadBands% 6241,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2071 Rebate800OrdinaryScanReads2070To2071.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2071<headSlot k) (high : headSlot k≤2072) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2072 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2072 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2072=6241 by decide +kernel] at lower
  rw [show firstHeadScore 2072=6241 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6241≤k := lower.trans starts
  have beforeEnd : k<6249 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2071 2072
    Rebate800OrdinaryScanReads2070To2071.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2071To2072

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2072To2073

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2073

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16803,.truncation 2⟩, ⟨17611,.fallback⟩, ⟨27693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11358,.truncation 3⟩, ⟨22248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15623,.truncation 2⟩, ⟨16803,.neighbor⟩, ⟨17603,.truncation 2⟩, ⟨17611,.fallback⟩, ⟨28493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21863,.truncation 1⟩, ⟨22248,.neighbor⟩, ⟨23048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21863,.truncation 1⟩, ⟨23048,.neighbor⟩, ⟨23848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16803,17611)]
  | 1, true => [(17603,17611)]
  | _, _ => []

end Stage2073

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2073.overrides,Stage2073.pieces⟩,Stage2073.quadraticRuns⟩,Stage2073.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2073 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6245 (ordinaryHeadBands% 6245,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2072 Rebate800OrdinaryScanReads2071To2072.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2072<headSlot k) (high : headSlot k≤2073) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2073 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2073 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2073=6245 by decide +kernel] at lower
  rw [show firstHeadScore 2073=6245 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6245≤k := lower.trans starts
  have beforeEnd : k<6253 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2072 2073
    Rebate800OrdinaryScanReads2071To2072.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2072To2073

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2073To2074

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2074

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16791,.truncation 2⟩, ⟨17599,.fallback⟩, ⟨27689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11342,.truncation 3⟩, ⟨22240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15611,.truncation 2⟩, ⟨16791,.neighbor⟩, ⟨17591,.truncation 2⟩, ⟨17599,.fallback⟩, ⟨28489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21855,.truncation 1⟩, ⟨22240,.neighbor⟩, ⟨23040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21855,.truncation 1⟩, ⟨23040,.neighbor⟩, ⟨23840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16791,17599)]
  | 1, true => [(17591,17599)]
  | _, _ => []

end Stage2074

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2074.overrides,Stage2074.pieces⟩,Stage2074.quadraticRuns⟩,Stage2074.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2074 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6249 (ordinaryHeadBands% 6249,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2073 Rebate800OrdinaryScanReads2072To2073.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2073<headSlot k) (high : headSlot k≤2074) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2074 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2074 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2074=6249 by decide +kernel] at lower
  rw [show firstHeadScore 2074=6249 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6249≤k := lower.trans starts
  have beforeEnd : k<6257 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2073 2074
    Rebate800OrdinaryScanReads2072To2073.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2073To2074

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2074To2075

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2075

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16779,.truncation 2⟩, ⟨17587,.fallback⟩, ⟨27685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11326,.truncation 3⟩, ⟨22232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15599,.truncation 2⟩, ⟨16779,.neighbor⟩, ⟨17579,.truncation 2⟩, ⟨17587,.fallback⟩, ⟨28485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21847,.truncation 1⟩, ⟨22232,.neighbor⟩, ⟨23032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21847,.truncation 1⟩, ⟨23032,.neighbor⟩, ⟨23832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16779,17587)]
  | 1, true => [(17579,17587)]
  | _, _ => []

end Stage2075

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2075.overrides,Stage2075.pieces⟩,Stage2075.quadraticRuns⟩,Stage2075.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2075 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6253 (ordinaryHeadBands% 6253,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2074 Rebate800OrdinaryScanReads2073To2074.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2074<headSlot k) (high : headSlot k≤2075) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2075 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2075 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2075=6253 by decide +kernel] at lower
  rw [show firstHeadScore 2075=6253 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6253≤k := lower.trans starts
  have beforeEnd : k<6261 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2074 2075
    Rebate800OrdinaryScanReads2073To2074.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2074To2075

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2075To2076

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2076

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16767,.truncation 2⟩, ⟨17575,.fallback⟩, ⟨27681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11310,.truncation 3⟩, ⟨22224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15587,.truncation 2⟩, ⟨16767,.neighbor⟩, ⟨17567,.truncation 2⟩, ⟨17575,.fallback⟩, ⟨28481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21839,.truncation 1⟩, ⟨22224,.neighbor⟩, ⟨23024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21839,.truncation 1⟩, ⟨23024,.neighbor⟩, ⟨23824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16767,17575)]
  | 1, true => [(17567,17575)]
  | _, _ => []

end Stage2076

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2076.overrides,Stage2076.pieces⟩,Stage2076.quadraticRuns⟩,Stage2076.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2076 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6257 (ordinaryHeadBands% 6257,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2075 Rebate800OrdinaryScanReads2074To2075.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2075<headSlot k) (high : headSlot k≤2076) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2076 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2076 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2076=6257 by decide +kernel] at lower
  rw [show firstHeadScore 2076=6257 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6257≤k := lower.trans starts
  have beforeEnd : k<6265 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2075 2076
    Rebate800OrdinaryScanReads2074To2075.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2075To2076

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2076To2077

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2077

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16755,.truncation 2⟩, ⟨17563,.fallback⟩, ⟨27677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11294,.truncation 3⟩, ⟨22216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15575,.truncation 2⟩, ⟨16755,.neighbor⟩, ⟨17555,.truncation 2⟩, ⟨17563,.fallback⟩, ⟨28477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21831,.truncation 1⟩, ⟨22216,.neighbor⟩, ⟨23016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21831,.truncation 1⟩, ⟨23016,.neighbor⟩, ⟨23816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16755,17563)]
  | 1, true => [(17555,17563)]
  | _, _ => []

end Stage2077

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2077.overrides,Stage2077.pieces⟩,Stage2077.quadraticRuns⟩,Stage2077.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2077 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6261 (ordinaryHeadBands% 6261,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2076 Rebate800OrdinaryScanReads2075To2076.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2076<headSlot k) (high : headSlot k≤2077) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2077 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2077 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2077=6261 by decide +kernel] at lower
  rw [show firstHeadScore 2077=6261 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6261≤k := lower.trans starts
  have beforeEnd : k<6269 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2076 2077
    Rebate800OrdinaryScanReads2075To2076.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2076To2077

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2077To2078

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2078

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16743,.truncation 2⟩, ⟨17551,.fallback⟩, ⟨27673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11278,.truncation 3⟩, ⟨22208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15563,.truncation 2⟩, ⟨16743,.neighbor⟩, ⟨17543,.truncation 2⟩, ⟨17551,.fallback⟩, ⟨28473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21823,.truncation 1⟩, ⟨22208,.neighbor⟩, ⟨23008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21823,.truncation 1⟩, ⟨23008,.neighbor⟩, ⟨23808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16743,17551)]
  | 1, true => [(17543,17551)]
  | _, _ => []

end Stage2078

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2078.overrides,Stage2078.pieces⟩,Stage2078.quadraticRuns⟩,Stage2078.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2078 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6265 (ordinaryHeadBands% 6265,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2077 Rebate800OrdinaryScanReads2076To2077.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2077<headSlot k) (high : headSlot k≤2078) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2078 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2078 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2078=6265 by decide +kernel] at lower
  rw [show firstHeadScore 2078=6265 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6265≤k := lower.trans starts
  have beforeEnd : k<6273 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2077 2078
    Rebate800OrdinaryScanReads2076To2077.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2077To2078

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2078To2079

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2079

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16731,.truncation 2⟩, ⟨17539,.fallback⟩, ⟨27669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11262,.truncation 3⟩, ⟨22200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15551,.truncation 2⟩, ⟨16731,.neighbor⟩, ⟨17531,.truncation 2⟩, ⟨17539,.fallback⟩, ⟨28469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21815,.truncation 1⟩, ⟨22200,.neighbor⟩, ⟨23000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21815,.truncation 1⟩, ⟨23000,.neighbor⟩, ⟨23800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16731,17539)]
  | 1, true => [(17531,17539)]
  | _, _ => []

end Stage2079

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2079.overrides,Stage2079.pieces⟩,Stage2079.quadraticRuns⟩,Stage2079.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2079 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6269 (ordinaryHeadBands% 6269,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2078 Rebate800OrdinaryScanReads2077To2078.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2078<headSlot k) (high : headSlot k≤2079) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2079 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2079 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2079=6269 by decide +kernel] at lower
  rw [show firstHeadScore 2079=6269 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6269≤k := lower.trans starts
  have beforeEnd : k<6277 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2078 2079
    Rebate800OrdinaryScanReads2077To2078.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2078To2079

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2079To2080

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2080

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16719,.truncation 2⟩, ⟨17527,.fallback⟩, ⟨27665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11246,.truncation 3⟩, ⟨22192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15539,.truncation 2⟩, ⟨16719,.neighbor⟩, ⟨17519,.truncation 2⟩, ⟨17527,.fallback⟩, ⟨28465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21807,.truncation 1⟩, ⟨22192,.neighbor⟩, ⟨22992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21807,.truncation 1⟩, ⟨22992,.neighbor⟩, ⟨23792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16719,17527)]
  | 1, true => [(17519,17527)]
  | _, _ => []

end Stage2080

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2080.overrides,Stage2080.pieces⟩,Stage2080.quadraticRuns⟩,Stage2080.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2080 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6273 (ordinaryHeadBands% 6273,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2079 Rebate800OrdinaryScanReads2078To2079.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2079<headSlot k) (high : headSlot k≤2080) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2080 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2080 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2080=6273 by decide +kernel] at lower
  rw [show firstHeadScore 2080=6273 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6273≤k := lower.trans starts
  have beforeEnd : k<6281 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2079 2080
    Rebate800OrdinaryScanReads2078To2079.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2079To2080

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2080To2081

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2081

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16707,.truncation 2⟩, ⟨17515,.fallback⟩, ⟨27661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11230,.truncation 3⟩, ⟨22184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15527,.truncation 2⟩, ⟨16707,.neighbor⟩, ⟨17507,.truncation 2⟩, ⟨17515,.fallback⟩, ⟨28461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21799,.truncation 1⟩, ⟨22184,.neighbor⟩, ⟨22984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21799,.truncation 1⟩, ⟨22984,.neighbor⟩, ⟨23784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16707,17515)]
  | 1, true => [(17507,17515)]
  | _, _ => []

end Stage2081

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2081.overrides,Stage2081.pieces⟩,Stage2081.quadraticRuns⟩,Stage2081.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2081 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6277 (ordinaryHeadBands% 6277,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2080 Rebate800OrdinaryScanReads2079To2080.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2080<headSlot k) (high : headSlot k≤2081) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2081 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2081 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2081=6277 by decide +kernel] at lower
  rw [show firstHeadScore 2081=6277 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6277≤k := lower.trans starts
  have beforeEnd : k<6285 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2080 2081
    Rebate800OrdinaryScanReads2079To2080.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2080To2081

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2081To2082

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2082

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16695,.truncation 2⟩, ⟨17503,.fallback⟩, ⟨27657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11214,.truncation 3⟩, ⟨22176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15515,.truncation 2⟩, ⟨16695,.neighbor⟩, ⟨17495,.truncation 2⟩, ⟨17503,.fallback⟩, ⟨28457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21791,.truncation 1⟩, ⟨22176,.neighbor⟩, ⟨22976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21791,.truncation 1⟩, ⟨22976,.neighbor⟩, ⟨23776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16695,17503)]
  | 1, true => [(17495,17503)]
  | _, _ => []

end Stage2082

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2082.overrides,Stage2082.pieces⟩,Stage2082.quadraticRuns⟩,Stage2082.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2082 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6281 (ordinaryHeadBands% 6281,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2081 Rebate800OrdinaryScanReads2080To2081.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2081<headSlot k) (high : headSlot k≤2082) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2082 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2082 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2082=6281 by decide +kernel] at lower
  rw [show firstHeadScore 2082=6281 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6281≤k := lower.trans starts
  have beforeEnd : k<6289 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2081 2082
    Rebate800OrdinaryScanReads2080To2081.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2081To2082

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2082To2083

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2083

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16683,.truncation 2⟩, ⟨17491,.fallback⟩, ⟨27653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11198,.truncation 3⟩, ⟨22168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15503,.truncation 2⟩, ⟨16683,.neighbor⟩, ⟨17483,.truncation 2⟩, ⟨17491,.fallback⟩, ⟨28453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21783,.truncation 1⟩, ⟨22168,.neighbor⟩, ⟨22968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21783,.truncation 1⟩, ⟨22968,.neighbor⟩, ⟨23768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16683,17491)]
  | 1, true => [(17483,17491)]
  | _, _ => []

end Stage2083

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2083.overrides,Stage2083.pieces⟩,Stage2083.quadraticRuns⟩,Stage2083.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2083 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6285 (ordinaryHeadBands% 6285,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2082 Rebate800OrdinaryScanReads2081To2082.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2082<headSlot k) (high : headSlot k≤2083) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2083 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2083 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2083=6285 by decide +kernel] at lower
  rw [show firstHeadScore 2083=6285 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6285≤k := lower.trans starts
  have beforeEnd : k<6293 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2082 2083
    Rebate800OrdinaryScanReads2081To2082.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2082To2083

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2083To2084

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2084

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16671,.truncation 2⟩, ⟨17479,.fallback⟩, ⟨27649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11182,.truncation 3⟩, ⟨22160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15491,.truncation 2⟩, ⟨16671,.neighbor⟩, ⟨17471,.truncation 2⟩, ⟨17479,.fallback⟩, ⟨28449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21775,.truncation 1⟩, ⟨22160,.neighbor⟩, ⟨22960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21775,.truncation 1⟩, ⟨22960,.neighbor⟩, ⟨23760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16671,17479)]
  | 1, true => [(17471,17479)]
  | _, _ => []

end Stage2084

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2084.overrides,Stage2084.pieces⟩,Stage2084.quadraticRuns⟩,Stage2084.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2084 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6289 (ordinaryHeadBands% 6289,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2083 Rebate800OrdinaryScanReads2082To2083.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2083<headSlot k) (high : headSlot k≤2084) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2084 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2084 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2084=6289 by decide +kernel] at lower
  rw [show firstHeadScore 2084=6289 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6289≤k := lower.trans starts
  have beforeEnd : k<6297 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2083 2084
    Rebate800OrdinaryScanReads2082To2083.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2083To2084

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2084To2085

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2085

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16659,.truncation 2⟩, ⟨17467,.fallback⟩, ⟨27645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11166,.truncation 3⟩, ⟨22152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15479,.truncation 2⟩, ⟨16659,.neighbor⟩, ⟨17459,.truncation 2⟩, ⟨17467,.fallback⟩, ⟨28445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21767,.truncation 1⟩, ⟨22152,.neighbor⟩, ⟨22952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21767,.truncation 1⟩, ⟨22952,.neighbor⟩, ⟨23752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16659,17467)]
  | 1, true => [(17459,17467)]
  | _, _ => []

end Stage2085

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2085.overrides,Stage2085.pieces⟩,Stage2085.quadraticRuns⟩,Stage2085.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2085 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6293 (ordinaryHeadBands% 6293,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2084 Rebate800OrdinaryScanReads2083To2084.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2084<headSlot k) (high : headSlot k≤2085) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2085 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2085 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2085=6293 by decide +kernel] at lower
  rw [show firstHeadScore 2085=6293 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6293≤k := lower.trans starts
  have beforeEnd : k<6301 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2084 2085
    Rebate800OrdinaryScanReads2083To2084.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2084To2085

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2085To2086

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2086

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16647,.truncation 2⟩, ⟨17455,.fallback⟩, ⟨27641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11150,.truncation 3⟩, ⟨22144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15467,.truncation 2⟩, ⟨16647,.neighbor⟩, ⟨17447,.truncation 2⟩, ⟨17455,.fallback⟩, ⟨28441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21759,.truncation 1⟩, ⟨22144,.neighbor⟩, ⟨22944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21759,.truncation 1⟩, ⟨22944,.neighbor⟩, ⟨23744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16647,17455)]
  | 1, true => [(17447,17455)]
  | _, _ => []

end Stage2086

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2086.overrides,Stage2086.pieces⟩,Stage2086.quadraticRuns⟩,Stage2086.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2086 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6297 (ordinaryHeadBands% 6297,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2085 Rebate800OrdinaryScanReads2084To2085.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2085<headSlot k) (high : headSlot k≤2086) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2086 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2086 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2086=6297 by decide +kernel] at lower
  rw [show firstHeadScore 2086=6297 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6297≤k := lower.trans starts
  have beforeEnd : k<6305 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2085 2086
    Rebate800OrdinaryScanReads2084To2085.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2085To2086

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2086To2087

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2087

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16635,.truncation 2⟩, ⟨17443,.fallback⟩, ⟨27637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11134,.truncation 3⟩, ⟨22136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15455,.truncation 2⟩, ⟨16635,.neighbor⟩, ⟨17435,.truncation 2⟩, ⟨17443,.fallback⟩, ⟨28437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21751,.truncation 1⟩, ⟨22136,.neighbor⟩, ⟨22936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21751,.truncation 1⟩, ⟨22936,.neighbor⟩, ⟨23736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16635,17443)]
  | 1, true => [(17435,17443)]
  | _, _ => []

end Stage2087

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2087.overrides,Stage2087.pieces⟩,Stage2087.quadraticRuns⟩,Stage2087.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2087 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6301 (ordinaryHeadBands% 6301,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2086 Rebate800OrdinaryScanReads2085To2086.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2086<headSlot k) (high : headSlot k≤2087) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2087 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2087 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2087=6301 by decide +kernel] at lower
  rw [show firstHeadScore 2087=6301 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6301≤k := lower.trans starts
  have beforeEnd : k<6309 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2086 2087
    Rebate800OrdinaryScanReads2085To2086.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2086To2087

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2087To2088

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage2088

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨16623,.truncation 2⟩, ⟨17431,.fallback⟩, ⟨27633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨11118,.truncation 3⟩, ⟨22128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨15442,.truncation 2⟩, ⟨16623,.neighbor⟩, ⟨17423,.truncation 2⟩, ⟨17431,.fallback⟩, ⟨28433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21743,.truncation 1⟩, ⟨22128,.neighbor⟩, ⟨22928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21743,.truncation 1⟩, ⟨22928,.neighbor⟩, ⟨23728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(16623,17431)]
  | 1, true => [(17423,17431)]
  | _, _ => []

end Stage2088

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage2088.overrides,Stage2088.pieces⟩,Stage2088.quadraticRuns⟩,Stage2088.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary2088.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 6305 (ordinaryHeadBands% 6305,8)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 2087 Rebate800OrdinaryScanReads2086To2087.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 2087<headSlot k) (high : headSlot k≤2088) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 2088 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 2088 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 2088=6305 by decide +kernel] at lower
  rw [show firstHeadScore 2088=6305 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 6305≤k := lower.trans starts
  have beforeEnd : k<6313 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 2087 2088
    Rebate800OrdinaryScanReads2086To2087.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads2087To2088

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2056To2088

theorem certified : Rebate800StageReads.CertifiedBlock 25000 2056 2088 Rebate800OrdinaryBoundary2056.packed Rebate800OrdinaryBoundary2088.packed :=
  (((((((((((((((((((((((((((((((Rebate800OrdinaryScanReads2056To2057.block).append Rebate800OrdinaryScanReads2057To2058.block).append Rebate800OrdinaryScanReads2058To2059.block).append Rebate800OrdinaryScanReads2059To2060.block).append Rebate800OrdinaryScanReads2060To2061.block).append Rebate800OrdinaryScanReads2061To2062.block).append Rebate800OrdinaryScanReads2062To2063.block).append Rebate800OrdinaryScanReads2063To2064.block).append Rebate800OrdinaryScanReads2064To2065.block).append Rebate800OrdinaryScanReads2065To2066.block).append Rebate800OrdinaryScanReads2066To2067.block).append Rebate800OrdinaryScanReads2067To2068.block).append Rebate800OrdinaryScanReads2068To2069.block).append Rebate800OrdinaryScanReads2069To2070.block).append Rebate800OrdinaryScanReads2070To2071.block).append Rebate800OrdinaryScanReads2071To2072.block).append Rebate800OrdinaryScanReads2072To2073.block).append Rebate800OrdinaryScanReads2073To2074.block).append Rebate800OrdinaryScanReads2074To2075.block).append Rebate800OrdinaryScanReads2075To2076.block).append Rebate800OrdinaryScanReads2076To2077.block).append Rebate800OrdinaryScanReads2077To2078.block).append Rebate800OrdinaryScanReads2078To2079.block).append Rebate800OrdinaryScanReads2079To2080.block).append Rebate800OrdinaryScanReads2080To2081.block).append Rebate800OrdinaryScanReads2081To2082.block).append Rebate800OrdinaryScanReads2082To2083.block).append Rebate800OrdinaryScanReads2083To2084.block).append Rebate800OrdinaryScanReads2084To2085.block).append Rebate800OrdinaryScanReads2085To2086.block).append Rebate800OrdinaryScanReads2086To2087.block).append Rebate800OrdinaryScanReads2087To2088.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch2056To2088
