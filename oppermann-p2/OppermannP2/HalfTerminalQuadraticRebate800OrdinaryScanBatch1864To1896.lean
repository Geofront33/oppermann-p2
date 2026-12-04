import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1864
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1896

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1864To1866

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1865

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30929,31501)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9838,.truncation 4⟩, ⟨19299,.truncation 2⟩, ⟨20673,.fallback⟩, ⟨28525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14686,.truncation 3⟩, ⟨23912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18120,.truncation 2⟩, ⟨19299,.neighbor⟩, ⟨20099,.truncation 2⟩, ⟨20673,.fallback⟩, ⟨29325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14342,.truncation 3⟩, ⟨14686,.neighbor⟩, ⟨15262,.truncation 3⟩, ⟨23529,.truncation 1⟩, ⟨23912,.neighbor⟩, ⟨24712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18120,.truncation 2⟩, ⟨20099,.neighbor⟩, ⟨20674,.truncation 2⟩, ⟨30125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23529,.truncation 1⟩, ⟨24712,.neighbor⟩, ⟨25512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23529,.truncation 1⟩, ⟨25512,.neighbor⟩, ⟨26083,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19299,20673)]
  | 1, true => [(20099,20673)]
  | _, _ => []

end Stage1865

namespace Stage1866

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30925,31498)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9821,.truncation 4⟩, ⟨19287,.truncation 2⟩, ⟨20663,.fallback⟩, ⟨28521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14670,.truncation 3⟩, ⟨23904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18108,.truncation 2⟩, ⟨19287,.neighbor⟩, ⟨20087,.truncation 2⟩, ⟨20663,.fallback⟩, ⟨29321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14326,.truncation 3⟩, ⟨14670,.neighbor⟩, ⟨15247,.truncation 3⟩, ⟨23521,.truncation 1⟩, ⟨23904,.neighbor⟩, ⟨24704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18108,.truncation 2⟩, ⟨20087,.neighbor⟩, ⟨20663,.truncation 2⟩, ⟨30121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23521,.truncation 1⟩, ⟨24704,.neighbor⟩, ⟨25504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23521,.truncation 1⟩, ⟨25504,.neighbor⟩, ⟨26079,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19287,20663)]
  | 1, true => [(20087,20663)]
  | _, _ => []

end Stage1866

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1865.overrides,Stage1865.pieces⟩,Stage1865.quadraticRuns⟩,Stage1865.fullRuns⟩, ⟨⟨⟨Stage1866.overrides,Stage1866.pieces⟩,Stage1866.quadraticRuns⟩,Stage1866.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1866 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5413 (ordinaryHeadBands% 5413,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1864 Rebate800OrdinaryBoundary1864.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1864<headSlot k) (high : headSlot k≤1866) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1865 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1866 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1865=5413 by decide +kernel] at lower
  rw [show firstHeadScore 1866=5417 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5413≤k := lower.trans starts
  have beforeEnd : k<5425 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1864 1866
    Rebate800OrdinaryBoundary1864.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1864To1866

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1866To1868

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1867

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30921,31498)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9802,.truncation 4⟩, ⟨19275,.truncation 2⟩, ⟨20653,.fallback⟩, ⟨28517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14654,.truncation 3⟩, ⟨23896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18096,.truncation 2⟩, ⟨19275,.neighbor⟩, ⟨20075,.truncation 2⟩, ⟨20653,.fallback⟩, ⟨29317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14314,.truncation 3⟩, ⟨14315,.neighbor⟩, ⟨14317,.truncation 3⟩, ⟨14654,.neighbor⟩, ⟨15235,.truncation 3⟩, ⟨23513,.truncation 1⟩, ⟨23896,.neighbor⟩, ⟨24696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18096,.truncation 2⟩, ⟨20075,.neighbor⟩, ⟨20654,.truncation 2⟩, ⟨30117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23513,.truncation 1⟩, ⟨24696,.neighbor⟩, ⟨25496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23513,.truncation 1⟩, ⟨25496,.neighbor⟩, ⟨26072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19275,20653)]
  | 1, true => [(20075,20653)]
  | _, _ => []

end Stage1867

namespace Stage1868

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30917,31497)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9786,.truncation 4⟩, ⟨19263,.truncation 2⟩, ⟨20645,.fallback⟩, ⟨28513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14638,.truncation 3⟩, ⟨23888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18084,.truncation 2⟩, ⟨19263,.neighbor⟩, ⟨20063,.truncation 2⟩, ⟨20645,.fallback⟩, ⟨29313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14309,.truncation 3⟩, ⟨14638,.neighbor⟩, ⟨15222,.truncation 3⟩, ⟨23505,.truncation 1⟩, ⟨23888,.neighbor⟩, ⟨24688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18084,.truncation 2⟩, ⟨20063,.neighbor⟩, ⟨20646,.truncation 2⟩, ⟨30113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23505,.truncation 1⟩, ⟨24688,.neighbor⟩, ⟨25488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23505,.truncation 1⟩, ⟨25488,.neighbor⟩, ⟨26067,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19263,20645)]
  | 1, true => [(20063,20645)]
  | _, _ => []

end Stage1868

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1867.overrides,Stage1867.pieces⟩,Stage1867.quadraticRuns⟩,Stage1867.fullRuns⟩, ⟨⟨⟨Stage1868.overrides,Stage1868.pieces⟩,Stage1868.quadraticRuns⟩,Stage1868.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1868 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5421 (ordinaryHeadBands% 5421,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1866 Rebate800OrdinaryScanReads1864To1866.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1866<headSlot k) (high : headSlot k≤1868) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1867 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1868 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1867=5421 by decide +kernel] at lower
  rw [show firstHeadScore 1868=5425 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5421≤k := lower.trans starts
  have beforeEnd : k<5433 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1866 1868
    Rebate800OrdinaryScanReads1864To1866.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1866To1868

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1868To1870

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1869

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30913,31494)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9769,.truncation 4⟩, ⟨19251,.truncation 2⟩, ⟨20635,.fallback⟩, ⟨28509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14622,.truncation 3⟩, ⟨23880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18072,.truncation 2⟩, ⟨19251,.neighbor⟩, ⟨20051,.truncation 2⟩, ⟨20635,.fallback⟩, ⟨29309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14297,.truncation 3⟩, ⟨14302,.neighbor⟩, ⟨14303,.truncation 3⟩, ⟨14622,.neighbor⟩, ⟨15207,.truncation 3⟩, ⟨23497,.truncation 1⟩, ⟨23880,.neighbor⟩, ⟨24680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18072,.truncation 2⟩, ⟨20051,.neighbor⟩, ⟨20635,.truncation 2⟩, ⟨30109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23497,.truncation 1⟩, ⟨24680,.neighbor⟩, ⟨25480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23497,.truncation 1⟩, ⟨25480,.neighbor⟩, ⟨26063,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19251,20635)]
  | 1, true => [(20051,20635)]
  | _, _ => []

end Stage1869

namespace Stage1870

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30909,31494)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9750,.truncation 4⟩, ⟨19239,.truncation 2⟩, ⟨20625,.fallback⟩, ⟨28505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14606,.truncation 3⟩, ⟨23872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18060,.truncation 2⟩, ⟨19239,.neighbor⟩, ⟨20039,.truncation 2⟩, ⟨20625,.fallback⟩, ⟨29305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14279,.truncation 3⟩, ⟨14606,.neighbor⟩, ⟨15195,.truncation 3⟩, ⟨23489,.truncation 1⟩, ⟨23872,.neighbor⟩, ⟨24672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18060,.truncation 2⟩, ⟨20039,.neighbor⟩, ⟨20626,.truncation 2⟩, ⟨30105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23489,.truncation 1⟩, ⟨24672,.neighbor⟩, ⟨25472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23489,.truncation 1⟩, ⟨25472,.neighbor⟩, ⟨26056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19239,20625)]
  | 1, true => [(20039,20625)]
  | _, _ => []

end Stage1870

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1869.overrides,Stage1869.pieces⟩,Stage1869.quadraticRuns⟩,Stage1869.fullRuns⟩, ⟨⟨⟨Stage1870.overrides,Stage1870.pieces⟩,Stage1870.quadraticRuns⟩,Stage1870.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1870 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5429 (ordinaryHeadBands% 5429,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1868 Rebate800OrdinaryScanReads1866To1868.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1868<headSlot k) (high : headSlot k≤1870) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1869 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1870 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1869=5429 by decide +kernel] at lower
  rw [show firstHeadScore 1870=5433 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5429≤k := lower.trans starts
  have beforeEnd : k<5441 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1868 1870
    Rebate800OrdinaryScanReads1866To1868.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1868To1870

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1870To1872

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1871

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30905,31493)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9734,.truncation 4⟩, ⟨19227,.truncation 2⟩, ⟨20617,.fallback⟩, ⟨28501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14590,.truncation 3⟩, ⟨23864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18048,.truncation 2⟩, ⟨19227,.neighbor⟩, ⟨20027,.truncation 2⟩, ⟨20617,.fallback⟩, ⟨29301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14269,.truncation 3⟩, ⟨14270,.neighbor⟩, ⟨14271,.truncation 3⟩, ⟨14273,.neighbor⟩, ⟨14277,.truncation 3⟩, ⟨14590,.neighbor⟩, ⟨15182,.truncation 3⟩, ⟨23481,.truncation 1⟩, ⟨23864,.neighbor⟩, ⟨24664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18048,.truncation 2⟩, ⟨20027,.neighbor⟩, ⟨20618,.truncation 2⟩, ⟨30101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23481,.truncation 1⟩, ⟨24664,.neighbor⟩, ⟨25464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23481,.truncation 1⟩, ⟨25464,.neighbor⟩, ⟨26051,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19227,20617)]
  | 1, true => [(20027,20617)]
  | _, _ => []

end Stage1871

namespace Stage1872

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30901,31490)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9717,.truncation 4⟩, ⟨19215,.truncation 2⟩, ⟨20607,.fallback⟩, ⟨28497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14574,.truncation 3⟩, ⟨23856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18036,.truncation 2⟩, ⟨19215,.neighbor⟩, ⟨20015,.truncation 2⟩, ⟨20607,.fallback⟩, ⟨29297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14262,.truncation 3⟩, ⟨14574,.neighbor⟩, ⟨15167,.truncation 3⟩, ⟨23473,.truncation 1⟩, ⟨23856,.neighbor⟩, ⟨24656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18036,.truncation 2⟩, ⟨20015,.neighbor⟩, ⟨20607,.truncation 2⟩, ⟨30097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23473,.truncation 1⟩, ⟨24656,.neighbor⟩, ⟨25456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23473,.truncation 1⟩, ⟨25456,.neighbor⟩, ⟨26047,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19215,20607)]
  | 1, true => [(20015,20607)]
  | _, _ => []

end Stage1872

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1871.overrides,Stage1871.pieces⟩,Stage1871.quadraticRuns⟩,Stage1871.fullRuns⟩, ⟨⟨⟨Stage1872.overrides,Stage1872.pieces⟩,Stage1872.quadraticRuns⟩,Stage1872.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1872 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5437 (ordinaryHeadBands% 5437,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1870 Rebate800OrdinaryScanReads1868To1870.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1870<headSlot k) (high : headSlot k≤1872) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1871 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1872 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1871=5437 by decide +kernel] at lower
  rw [show firstHeadScore 1872=5441 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5437≤k := lower.trans starts
  have beforeEnd : k<5449 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1870 1872
    Rebate800OrdinaryScanReads1868To1870.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1870To1872

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1872To1874

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1873

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30897,31489)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9698,.truncation 4⟩, ⟨19203,.truncation 2⟩, ⟨20597,.fallback⟩, ⟨28493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14558,.truncation 3⟩, ⟨23848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18024,.truncation 2⟩, ⟨19203,.neighbor⟩, ⟨20003,.truncation 2⟩, ⟨20597,.fallback⟩, ⟨29293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14247,.truncation 3⟩, ⟨14251,.neighbor⟩, ⟨14252,.truncation 3⟩, ⟨14253,.neighbor⟩, ⟨14254,.truncation 3⟩, ⟨14259,.neighbor⟩, ⟨14260,.truncation 3⟩, ⟨14558,.neighbor⟩, ⟨15154,.truncation 3⟩, ⟨23465,.truncation 1⟩, ⟨23848,.neighbor⟩, ⟨24648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18024,.truncation 2⟩, ⟨20003,.neighbor⟩, ⟨20598,.truncation 2⟩, ⟨30093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23465,.truncation 1⟩, ⟨24648,.neighbor⟩, ⟨25448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23465,.truncation 1⟩, ⟨25448,.neighbor⟩, ⟨26040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19203,20597)]
  | 1, true => [(20003,20597)]
  | _, _ => []

end Stage1873

namespace Stage1874

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30893,31489)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9681,.truncation 4⟩, ⟨19191,.truncation 2⟩, ⟨20589,.fallback⟩, ⟨28489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14542,.truncation 3⟩, ⟨23840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18012,.truncation 2⟩, ⟨19191,.neighbor⟩, ⟨19991,.truncation 2⟩, ⟨20589,.fallback⟩, ⟨29289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14231,.truncation 3⟩, ⟨14232,.neighbor⟩, ⟨14237,.truncation 3⟩, ⟨14238,.neighbor⟩, ⟨14239,.truncation 3⟩, ⟨14241,.neighbor⟩, ⟨14243,.truncation 3⟩, ⟨14542,.neighbor⟩, ⟨15142,.truncation 3⟩, ⟨23457,.truncation 1⟩, ⟨23840,.neighbor⟩, ⟨24640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18012,.truncation 2⟩, ⟨19991,.neighbor⟩, ⟨20590,.truncation 2⟩, ⟨30089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23457,.truncation 1⟩, ⟨24640,.neighbor⟩, ⟨25440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23457,.truncation 1⟩, ⟨25440,.neighbor⟩, ⟨26035,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19191,20589)]
  | 1, true => [(19991,20589)]
  | _, _ => []

end Stage1874

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1873.overrides,Stage1873.pieces⟩,Stage1873.quadraticRuns⟩,Stage1873.fullRuns⟩, ⟨⟨⟨Stage1874.overrides,Stage1874.pieces⟩,Stage1874.quadraticRuns⟩,Stage1874.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1874 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5445 (ordinaryHeadBands% 5445,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1872 Rebate800OrdinaryScanReads1870To1872.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1872<headSlot k) (high : headSlot k≤1874) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1873 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1874 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1873=5445 by decide +kernel] at lower
  rw [show firstHeadScore 1874=5449 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5445≤k := lower.trans starts
  have beforeEnd : k<5457 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1872 1874
    Rebate800OrdinaryScanReads1870To1872.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1872To1874

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1874To1876

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1875

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30889,31486)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9665,.truncation 4⟩, ⟨19179,.truncation 2⟩, ⟨20579,.fallback⟩, ⟨28485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14526,.truncation 3⟩, ⟨23832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18000,.truncation 2⟩, ⟨19179,.neighbor⟩, ⟨19979,.truncation 2⟩, ⟨20579,.fallback⟩, ⟨29285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14230,.truncation 3⟩, ⟨14526,.neighbor⟩, ⟨15127,.truncation 3⟩, ⟨23449,.truncation 1⟩, ⟨23832,.neighbor⟩, ⟨24632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18000,.truncation 2⟩, ⟨19979,.neighbor⟩, ⟨20579,.truncation 2⟩, ⟨30085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23449,.truncation 1⟩, ⟨24632,.neighbor⟩, ⟨25432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23449,.truncation 1⟩, ⟨25432,.neighbor⟩, ⟨26031,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19179,20579)]
  | 1, true => [(19979,20579)]
  | _, _ => []

end Stage1875

namespace Stage1876

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30885,31485)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9645,.truncation 4⟩, ⟨19167,.truncation 2⟩, ⟨20569,.fallback⟩, ⟨28481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14510,.truncation 3⟩, ⟨23824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17988,.truncation 2⟩, ⟨19167,.neighbor⟩, ⟨19967,.truncation 2⟩, ⟨20569,.fallback⟩, ⟨29281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14215,.truncation 3⟩, ⟨14510,.neighbor⟩, ⟨15114,.truncation 3⟩, ⟨23441,.truncation 1⟩, ⟨23824,.neighbor⟩, ⟨24624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17988,.truncation 2⟩, ⟨19967,.neighbor⟩, ⟨20570,.truncation 2⟩, ⟨30081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23441,.truncation 1⟩, ⟨24624,.neighbor⟩, ⟨25424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23441,.truncation 1⟩, ⟨25424,.neighbor⟩, ⟨26024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19167,20569)]
  | 1, true => [(19967,20569)]
  | _, _ => []

end Stage1876

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1875.overrides,Stage1875.pieces⟩,Stage1875.quadraticRuns⟩,Stage1875.fullRuns⟩, ⟨⟨⟨Stage1876.overrides,Stage1876.pieces⟩,Stage1876.quadraticRuns⟩,Stage1876.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1876 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5453 (ordinaryHeadBands% 5453,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1874 Rebate800OrdinaryScanReads1872To1874.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1874<headSlot k) (high : headSlot k≤1876) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1875 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1876 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1875=5453 by decide +kernel] at lower
  rw [show firstHeadScore 1876=5457 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5453≤k := lower.trans starts
  have beforeEnd : k<5465 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1874 1876
    Rebate800OrdinaryScanReads1872To1874.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1874To1876

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1876To1878

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1877

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30881,31485)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9629,.truncation 4⟩, ⟨19155,.truncation 2⟩, ⟨20561,.fallback⟩, ⟨28477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14494,.truncation 3⟩, ⟨23816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17976,.truncation 2⟩, ⟨19155,.neighbor⟩, ⟨19955,.truncation 2⟩, ⟨20561,.fallback⟩, ⟨29277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14202,.truncation 3⟩, ⟨14203,.neighbor⟩, ⟨14204,.truncation 3⟩, ⟨14205,.neighbor⟩, ⟨14206,.truncation 3⟩, ⟨14207,.neighbor⟩, ⟨14209,.truncation 3⟩, ⟨14210,.neighbor⟩, ⟨14211,.truncation 3⟩, ⟨14494,.neighbor⟩, ⟨15102,.truncation 3⟩, ⟨23433,.truncation 1⟩, ⟨23816,.neighbor⟩, ⟨24616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17976,.truncation 2⟩, ⟨19955,.neighbor⟩, ⟨20562,.truncation 2⟩, ⟨30077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23433,.truncation 1⟩, ⟨24616,.neighbor⟩, ⟨25416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23433,.truncation 1⟩, ⟨25416,.neighbor⟩, ⟨26019,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19155,20561)]
  | 1, true => [(19955,20561)]
  | _, _ => []

end Stage1877

namespace Stage1878

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30877,31482)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9613,.truncation 4⟩, ⟨19143,.truncation 2⟩, ⟨20551,.fallback⟩, ⟨28473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14478,.truncation 3⟩, ⟨23808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17964,.truncation 2⟩, ⟨19143,.neighbor⟩, ⟨19943,.truncation 2⟩, ⟨20551,.fallback⟩, ⟨29273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14198,.truncation 3⟩, ⟨14478,.neighbor⟩, ⟨15087,.truncation 3⟩, ⟨23425,.truncation 1⟩, ⟨23808,.neighbor⟩, ⟨24608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17964,.truncation 2⟩, ⟨19943,.neighbor⟩, ⟨20551,.truncation 2⟩, ⟨30073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23425,.truncation 1⟩, ⟨24608,.neighbor⟩, ⟨25408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23425,.truncation 1⟩, ⟨25408,.neighbor⟩, ⟨26015,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19143,20551)]
  | 1, true => [(19943,20551)]
  | _, _ => []

end Stage1878

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1877.overrides,Stage1877.pieces⟩,Stage1877.quadraticRuns⟩,Stage1877.fullRuns⟩, ⟨⟨⟨Stage1878.overrides,Stage1878.pieces⟩,Stage1878.quadraticRuns⟩,Stage1878.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1878 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5461 (ordinaryHeadBands% 5461,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1876 Rebate800OrdinaryScanReads1874To1876.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1876<headSlot k) (high : headSlot k≤1878) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1877 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1878 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1877=5461 by decide +kernel] at lower
  rw [show firstHeadScore 1878=5465 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5461≤k := lower.trans starts
  have beforeEnd : k<5473 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1876 1878
    Rebate800OrdinaryScanReads1874To1876.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1876To1878

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1878To1880

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1879

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30873,31481)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9593,.truncation 4⟩, ⟨19131,.truncation 2⟩, ⟨20541,.fallback⟩, ⟨28469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14462,.truncation 3⟩, ⟨23800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17952,.truncation 2⟩, ⟨19131,.neighbor⟩, ⟨19931,.truncation 2⟩, ⟨20541,.fallback⟩, ⟨29269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14183,.truncation 3⟩, ⟨14462,.neighbor⟩, ⟨15074,.truncation 3⟩, ⟨23417,.truncation 1⟩, ⟨23800,.neighbor⟩, ⟨24600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17952,.truncation 2⟩, ⟨19931,.neighbor⟩, ⟨20542,.truncation 2⟩, ⟨30069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23417,.truncation 1⟩, ⟨24600,.neighbor⟩, ⟨25400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23417,.truncation 1⟩, ⟨25400,.neighbor⟩, ⟨26008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19131,20541)]
  | 1, true => [(19931,20541)]
  | _, _ => []

end Stage1879

namespace Stage1880

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30869,31481)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9577,.truncation 4⟩, ⟨19119,.truncation 2⟩, ⟨20533,.fallback⟩, ⟨28465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14446,.truncation 3⟩, ⟨23792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17940,.truncation 2⟩, ⟨19119,.neighbor⟩, ⟨19919,.truncation 2⟩, ⟨20533,.fallback⟩, ⟨29265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14167,.truncation 3⟩, ⟨14168,.neighbor⟩, ⟨14174,.truncation 3⟩, ⟨14175,.neighbor⟩, ⟨14176,.truncation 3⟩, ⟨14179,.neighbor⟩, ⟨14180,.truncation 3⟩, ⟨14446,.neighbor⟩, ⟨15062,.truncation 3⟩, ⟨23409,.truncation 1⟩, ⟨23792,.neighbor⟩, ⟨24592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17940,.truncation 2⟩, ⟨19919,.neighbor⟩, ⟨20534,.truncation 2⟩, ⟨30065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23409,.truncation 1⟩, ⟨24592,.neighbor⟩, ⟨25392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23409,.truncation 1⟩, ⟨25392,.neighbor⟩, ⟨26003,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19119,20533)]
  | 1, true => [(19919,20533)]
  | _, _ => []

end Stage1880

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1879.overrides,Stage1879.pieces⟩,Stage1879.quadraticRuns⟩,Stage1879.fullRuns⟩, ⟨⟨⟨Stage1880.overrides,Stage1880.pieces⟩,Stage1880.quadraticRuns⟩,Stage1880.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1880 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5469 (ordinaryHeadBands% 5469,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1878 Rebate800OrdinaryScanReads1876To1878.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1878<headSlot k) (high : headSlot k≤1880) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1879 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1880 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1879=5469 by decide +kernel] at lower
  rw [show firstHeadScore 1880=5473 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5469≤k := lower.trans starts
  have beforeEnd : k<5481 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1878 1880
    Rebate800OrdinaryScanReads1876To1878.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1878To1880

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1880To1882

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1881

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30865,31478)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9561,.truncation 4⟩, ⟨19107,.truncation 2⟩, ⟨20523,.fallback⟩, ⟨28461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14430,.truncation 3⟩, ⟨23784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17928,.truncation 2⟩, ⟨19107,.neighbor⟩, ⟨19907,.truncation 2⟩, ⟨20523,.fallback⟩, ⟨29261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14165,.truncation 3⟩, ⟨14430,.neighbor⟩, ⟨15047,.truncation 3⟩, ⟨23401,.truncation 1⟩, ⟨23784,.neighbor⟩, ⟨24584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17928,.truncation 2⟩, ⟨19907,.neighbor⟩, ⟨20523,.truncation 2⟩, ⟨30061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23401,.truncation 1⟩, ⟨24584,.neighbor⟩, ⟨25384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23401,.truncation 1⟩, ⟨25384,.neighbor⟩, ⟨25999,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19107,20523)]
  | 1, true => [(19907,20523)]
  | _, _ => []

end Stage1881

namespace Stage1882

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30861,31477)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9541,.truncation 4⟩, ⟨19095,.truncation 2⟩, ⟨20513,.fallback⟩, ⟨28457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14414,.truncation 3⟩, ⟨23776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17916,.truncation 2⟩, ⟨19095,.neighbor⟩, ⟨19895,.truncation 2⟩, ⟨20513,.fallback⟩, ⟨29257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14150,.truncation 3⟩, ⟨14414,.neighbor⟩, ⟨15034,.truncation 3⟩, ⟨23393,.truncation 1⟩, ⟨23776,.neighbor⟩, ⟨24576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17916,.truncation 2⟩, ⟨19895,.neighbor⟩, ⟨20514,.truncation 2⟩, ⟨30057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23393,.truncation 1⟩, ⟨24576,.neighbor⟩, ⟨25376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23393,.truncation 1⟩, ⟨25376,.neighbor⟩, ⟨25992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19095,20513)]
  | 1, true => [(19895,20513)]
  | _, _ => []

end Stage1882

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1881.overrides,Stage1881.pieces⟩,Stage1881.quadraticRuns⟩,Stage1881.fullRuns⟩, ⟨⟨⟨Stage1882.overrides,Stage1882.pieces⟩,Stage1882.quadraticRuns⟩,Stage1882.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1882 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5477 (ordinaryHeadBands% 5477,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1880 Rebate800OrdinaryScanReads1878To1880.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1880<headSlot k) (high : headSlot k≤1882) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1881 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1882 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1881=5477 by decide +kernel] at lower
  rw [show firstHeadScore 1882=5481 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5477≤k := lower.trans starts
  have beforeEnd : k<5489 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1880 1882
    Rebate800OrdinaryScanReads1878To1880.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1880To1882

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1882To1884

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1883

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30857,31477)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9525,.truncation 4⟩, ⟨19083,.truncation 2⟩, ⟨20505,.fallback⟩, ⟨28453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14398,.truncation 3⟩, ⟨23768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17904,.truncation 2⟩, ⟨19083,.neighbor⟩, ⟨19883,.truncation 2⟩, ⟨20504,.fallback⟩, ⟨29253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14136,.truncation 3⟩, ⟨14137,.neighbor⟩, ⟨14139,.truncation 3⟩, ⟨14140,.neighbor⟩, ⟨14142,.truncation 3⟩, ⟨14143,.neighbor⟩, ⟨14144,.truncation 3⟩, ⟨14145,.neighbor⟩, ⟨14146,.truncation 3⟩, ⟨14398,.neighbor⟩, ⟨15022,.truncation 3⟩, ⟨23385,.truncation 1⟩, ⟨23768,.neighbor⟩, ⟨24568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17904,.truncation 2⟩, ⟨19883,.neighbor⟩, ⟨20506,.truncation 2⟩, ⟨30053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23385,.truncation 1⟩, ⟨24568,.neighbor⟩, ⟨25368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23385,.truncation 1⟩, ⟨25368,.neighbor⟩, ⟨25987,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19083,20505)]
  | 1, true => [(19883,20504)]
  | _, _ => []

end Stage1883

namespace Stage1884

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30853,31474)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9509,.truncation 4⟩, ⟨19071,.truncation 2⟩, ⟨20495,.fallback⟩, ⟨28449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14382,.truncation 3⟩, ⟨23760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17892,.truncation 2⟩, ⟨19071,.neighbor⟩, ⟨19871,.truncation 2⟩, ⟨20495,.fallback⟩, ⟨29249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14133,.truncation 3⟩, ⟨14382,.neighbor⟩, ⟨15007,.truncation 3⟩, ⟨23377,.truncation 1⟩, ⟨23760,.neighbor⟩, ⟨24560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17892,.truncation 2⟩, ⟨19871,.neighbor⟩, ⟨20495,.truncation 2⟩, ⟨30049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23377,.truncation 1⟩, ⟨24560,.neighbor⟩, ⟨25360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23377,.truncation 1⟩, ⟨25360,.neighbor⟩, ⟨25983,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19071,20495)]
  | 1, true => [(19871,20495)]
  | _, _ => []

end Stage1884

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1883.overrides,Stage1883.pieces⟩,Stage1883.quadraticRuns⟩,Stage1883.fullRuns⟩, ⟨⟨⟨Stage1884.overrides,Stage1884.pieces⟩,Stage1884.quadraticRuns⟩,Stage1884.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1884 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5485 (ordinaryHeadBands% 5485,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1882 Rebate800OrdinaryScanReads1880To1882.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1882<headSlot k) (high : headSlot k≤1884) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1883 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1884 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1883=5485 by decide +kernel] at lower
  rw [show firstHeadScore 1884=5489 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5485≤k := lower.trans starts
  have beforeEnd : k<5497 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1882 1884
    Rebate800OrdinaryScanReads1880To1882.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1882To1884

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1884To1886

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1885

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30849,31473)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9489,.truncation 4⟩, ⟨19059,.truncation 2⟩, ⟨20485,.fallback⟩, ⟨28445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14366,.truncation 3⟩, ⟨23752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17880,.truncation 2⟩, ⟨19059,.neighbor⟩, ⟨19859,.truncation 2⟩, ⟨20485,.fallback⟩, ⟨29245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14119,.truncation 3⟩, ⟨14120,.neighbor⟩, ⟨14121,.truncation 3⟩, ⟨14126,.neighbor⟩, ⟨14127,.truncation 3⟩, ⟨14366,.neighbor⟩, ⟨14994,.truncation 3⟩, ⟨23369,.truncation 1⟩, ⟨23752,.neighbor⟩, ⟨24552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17880,.truncation 2⟩, ⟨19859,.neighbor⟩, ⟨20486,.truncation 2⟩, ⟨30045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23369,.truncation 1⟩, ⟨24552,.neighbor⟩, ⟨25352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23369,.truncation 1⟩, ⟨25352,.neighbor⟩, ⟨25976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19059,20485)]
  | 1, true => [(19859,20485)]
  | _, _ => []

end Stage1885

namespace Stage1886

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30845,31473)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9473,.truncation 4⟩, ⟨19047,.truncation 2⟩, ⟨20477,.fallback⟩, ⟨28441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14350,.truncation 3⟩, ⟨23744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17868,.truncation 2⟩, ⟨19047,.neighbor⟩, ⟨19847,.truncation 2⟩, ⟨20476,.fallback⟩, ⟨29241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14106,.truncation 3⟩, ⟨14107,.neighbor⟩, ⟨14111,.truncation 3⟩, ⟨14112,.neighbor⟩, ⟨14113,.truncation 3⟩, ⟨14114,.neighbor⟩, ⟨14117,.truncation 3⟩, ⟨14350,.neighbor⟩, ⟨14982,.truncation 3⟩, ⟨23361,.truncation 1⟩, ⟨23744,.neighbor⟩, ⟨24544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17868,.truncation 2⟩, ⟨19847,.neighbor⟩, ⟨20478,.truncation 2⟩, ⟨30041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23361,.truncation 1⟩, ⟨24544,.neighbor⟩, ⟨25344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23361,.truncation 1⟩, ⟨25344,.neighbor⟩, ⟨25971,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19047,20477)]
  | 1, true => [(19847,20476)]
  | _, _ => []

end Stage1886

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1885.overrides,Stage1885.pieces⟩,Stage1885.quadraticRuns⟩,Stage1885.fullRuns⟩, ⟨⟨⟨Stage1886.overrides,Stage1886.pieces⟩,Stage1886.quadraticRuns⟩,Stage1886.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1886 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5493 (ordinaryHeadBands% 5493,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1884 Rebate800OrdinaryScanReads1882To1884.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1884<headSlot k) (high : headSlot k≤1886) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1885 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1886 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1885=5493 by decide +kernel] at lower
  rw [show firstHeadScore 1886=5497 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5493≤k := lower.trans starts
  have beforeEnd : k<5505 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1884 1886
    Rebate800OrdinaryScanReads1882To1884.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1884To1886

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1886To1888

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1887

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30841,31470)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9456,.truncation 4⟩, ⟨19035,.truncation 2⟩, ⟨20467,.fallback⟩, ⟨28437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14334,.truncation 3⟩, ⟨23736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17856,.truncation 2⟩, ⟨19035,.neighbor⟩, ⟨19835,.truncation 2⟩, ⟨20467,.fallback⟩, ⟨29237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14097,.truncation 3⟩, ⟨14098,.neighbor⟩, ⟨14102,.truncation 3⟩, ⟨14334,.neighbor⟩, ⟨14967,.truncation 3⟩, ⟨23353,.truncation 1⟩, ⟨23736,.neighbor⟩, ⟨24536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17856,.truncation 2⟩, ⟨19835,.neighbor⟩, ⟨20467,.truncation 2⟩, ⟨30037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23353,.truncation 1⟩, ⟨24536,.neighbor⟩, ⟨25336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23353,.truncation 1⟩, ⟨25336,.neighbor⟩, ⟨25967,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19035,20467)]
  | 1, true => [(19835,20467)]
  | _, _ => []

end Stage1887

namespace Stage1888

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30837,31469)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9437,.truncation 4⟩, ⟨19023,.truncation 2⟩, ⟨20457,.fallback⟩, ⟨28433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14318,.truncation 3⟩, ⟨23728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17844,.truncation 2⟩, ⟨19023,.neighbor⟩, ⟨19823,.truncation 2⟩, ⟨20457,.fallback⟩, ⟨29233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14085,.truncation 3⟩, ⟨14318,.neighbor⟩, ⟨14954,.truncation 3⟩, ⟨23345,.truncation 1⟩, ⟨23728,.neighbor⟩, ⟨24528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17844,.truncation 2⟩, ⟨19823,.neighbor⟩, ⟨20458,.truncation 2⟩, ⟨30033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23345,.truncation 1⟩, ⟨24528,.neighbor⟩, ⟨25328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23345,.truncation 1⟩, ⟨25328,.neighbor⟩, ⟨25960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19023,20457)]
  | 1, true => [(19823,20457)]
  | _, _ => []

end Stage1888

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1887.overrides,Stage1887.pieces⟩,Stage1887.quadraticRuns⟩,Stage1887.fullRuns⟩, ⟨⟨⟨Stage1888.overrides,Stage1888.pieces⟩,Stage1888.quadraticRuns⟩,Stage1888.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1888 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5501 (ordinaryHeadBands% 5501,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1886 Rebate800OrdinaryScanReads1884To1886.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1886<headSlot k) (high : headSlot k≤1888) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1887 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1888 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1887=5501 by decide +kernel] at lower
  rw [show firstHeadScore 1888=5505 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5501≤k := lower.trans starts
  have beforeEnd : k<5513 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1886 1888
    Rebate800OrdinaryScanReads1884To1886.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1886To1888

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1888To1890

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1889

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30833,31469)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9421,.truncation 4⟩, ⟨19011,.truncation 2⟩, ⟨20449,.fallback⟩, ⟨28429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14302,.truncation 3⟩, ⟨23720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17832,.truncation 2⟩, ⟨19011,.neighbor⟩, ⟨19811,.truncation 2⟩, ⟨20448,.fallback⟩, ⟨29229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14070,.truncation 3⟩, ⟨14302,.neighbor⟩, ⟨14942,.truncation 3⟩, ⟨23337,.truncation 1⟩, ⟨23720,.neighbor⟩, ⟨24520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17832,.truncation 2⟩, ⟨19811,.neighbor⟩, ⟨20450,.truncation 2⟩, ⟨30029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23337,.truncation 1⟩, ⟨24520,.neighbor⟩, ⟨25320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23337,.truncation 1⟩, ⟨25320,.neighbor⟩, ⟨25955,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19011,20449)]
  | 1, true => [(19811,20448)]
  | _, _ => []

end Stage1889

namespace Stage1890

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30829,31466)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9404,.truncation 4⟩, ⟨18999,.truncation 2⟩, ⟨20439,.fallback⟩, ⟨28425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14286,.truncation 3⟩, ⟨23712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17820,.truncation 2⟩, ⟨18999,.neighbor⟩, ⟨19799,.truncation 2⟩, ⟨20439,.fallback⟩, ⟨29225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14055,.truncation 3⟩, ⟨14056,.neighbor⟩, ⟨14057,.truncation 3⟩, ⟨14060,.neighbor⟩, ⟨14061,.truncation 3⟩, ⟨14062,.neighbor⟩, ⟨14064,.truncation 3⟩, ⟨14286,.neighbor⟩, ⟨14927,.truncation 3⟩, ⟨23329,.truncation 1⟩, ⟨23712,.neighbor⟩, ⟨24512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17820,.truncation 2⟩, ⟨19799,.neighbor⟩, ⟨20439,.truncation 2⟩, ⟨30025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23329,.truncation 1⟩, ⟨24512,.neighbor⟩, ⟨25312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23329,.truncation 1⟩, ⟨25312,.neighbor⟩, ⟨25951,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18999,20439)]
  | 1, true => [(19799,20439)]
  | _, _ => []

end Stage1890

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1889.overrides,Stage1889.pieces⟩,Stage1889.quadraticRuns⟩,Stage1889.fullRuns⟩, ⟨⟨⟨Stage1890.overrides,Stage1890.pieces⟩,Stage1890.quadraticRuns⟩,Stage1890.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1890 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5509 (ordinaryHeadBands% 5509,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1888 Rebate800OrdinaryScanReads1886To1888.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1888<headSlot k) (high : headSlot k≤1890) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1889 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1890 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1889=5509 by decide +kernel] at lower
  rw [show firstHeadScore 1890=5513 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5509≤k := lower.trans starts
  have beforeEnd : k<5521 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1888 1890
    Rebate800OrdinaryScanReads1886To1888.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1888To1890

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1890To1892

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1891

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30825,31465)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9385,.truncation 4⟩, ⟨18987,.truncation 2⟩, ⟨20429,.fallback⟩, ⟨28421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14270,.truncation 3⟩, ⟨23704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17808,.truncation 2⟩, ⟨18987,.neighbor⟩, ⟨19787,.truncation 2⟩, ⟨20429,.fallback⟩, ⟨29221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14050,.truncation 3⟩, ⟨14051,.neighbor⟩, ⟨14053,.truncation 3⟩, ⟨14270,.neighbor⟩, ⟨14914,.truncation 3⟩, ⟨23321,.truncation 1⟩, ⟨23704,.neighbor⟩, ⟨24504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17808,.truncation 2⟩, ⟨19787,.neighbor⟩, ⟨20430,.truncation 2⟩, ⟨30021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23321,.truncation 1⟩, ⟨24504,.neighbor⟩, ⟨25304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23321,.truncation 1⟩, ⟨25304,.neighbor⟩, ⟨25944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18987,20429)]
  | 1, true => [(19787,20429)]
  | _, _ => []

end Stage1891

namespace Stage1892

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30821,31465)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9368,.truncation 4⟩, ⟨18975,.truncation 2⟩, ⟨20421,.fallback⟩, ⟨28417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14254,.truncation 3⟩, ⟨23696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17796,.truncation 2⟩, ⟨18975,.neighbor⟩, ⟨19775,.truncation 2⟩, ⟨20420,.fallback⟩, ⟨29217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14038,.truncation 3⟩, ⟨14039,.neighbor⟩, ⟨14040,.truncation 3⟩, ⟨14254,.neighbor⟩, ⟨14902,.truncation 3⟩, ⟨23313,.truncation 1⟩, ⟨23696,.neighbor⟩, ⟨24496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17796,.truncation 2⟩, ⟨19775,.neighbor⟩, ⟨20422,.truncation 2⟩, ⟨30017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23313,.truncation 1⟩, ⟨24496,.neighbor⟩, ⟨25296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23313,.truncation 1⟩, ⟨25296,.neighbor⟩, ⟨25939,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18975,20421)]
  | 1, true => [(19775,20420)]
  | _, _ => []

end Stage1892

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1891.overrides,Stage1891.pieces⟩,Stage1891.quadraticRuns⟩,Stage1891.fullRuns⟩, ⟨⟨⟨Stage1892.overrides,Stage1892.pieces⟩,Stage1892.quadraticRuns⟩,Stage1892.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1892 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5517 (ordinaryHeadBands% 5517,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1890 Rebate800OrdinaryScanReads1888To1890.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1890<headSlot k) (high : headSlot k≤1892) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1891 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1892 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1891=5517 by decide +kernel] at lower
  rw [show firstHeadScore 1892=5521 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5517≤k := lower.trans starts
  have beforeEnd : k<5529 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1890 1892
    Rebate800OrdinaryScanReads1888To1890.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1890To1892

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1892To1894

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1893

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30817,31462)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9352,.truncation 4⟩, ⟨18963,.truncation 2⟩, ⟨20411,.fallback⟩, ⟨28413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14238,.truncation 3⟩, ⟨23688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17784,.truncation 2⟩, ⟨18963,.neighbor⟩, ⟨19763,.truncation 2⟩, ⟨20411,.fallback⟩, ⟨29213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14023,.truncation 3⟩, ⟨14024,.neighbor⟩, ⟨14027,.truncation 3⟩, ⟨14028,.neighbor⟩, ⟨14032,.truncation 3⟩, ⟨14033,.neighbor⟩, ⟨14035,.truncation 3⟩, ⟨14036,.neighbor⟩, ⟨14037,.truncation 3⟩, ⟨14238,.neighbor⟩, ⟨14887,.truncation 3⟩, ⟨23305,.truncation 1⟩, ⟨23688,.neighbor⟩, ⟨24488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17784,.truncation 2⟩, ⟨19763,.neighbor⟩, ⟨20411,.truncation 2⟩, ⟨30013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23305,.truncation 1⟩, ⟨24488,.neighbor⟩, ⟨25288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23305,.truncation 1⟩, ⟨25288,.neighbor⟩, ⟨25935,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18963,20411)]
  | 1, true => [(19763,20411)]
  | _, _ => []

end Stage1893

namespace Stage1894

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30813,31461)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9333,.truncation 4⟩, ⟨18951,.truncation 2⟩, ⟨20401,.fallback⟩, ⟨28409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14222,.truncation 3⟩, ⟨23680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17772,.truncation 2⟩, ⟨18951,.neighbor⟩, ⟨19751,.truncation 2⟩, ⟨20401,.fallback⟩, ⟨29209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14022,.truncation 3⟩, ⟨14222,.neighbor⟩, ⟨14874,.truncation 3⟩, ⟨23297,.truncation 1⟩, ⟨23680,.neighbor⟩, ⟨24480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17772,.truncation 2⟩, ⟨19751,.neighbor⟩, ⟨20402,.truncation 2⟩, ⟨30009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23297,.truncation 1⟩, ⟨24480,.neighbor⟩, ⟨25280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23297,.truncation 1⟩, ⟨25280,.neighbor⟩, ⟨25928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18951,20401)]
  | 1, true => [(19751,20401)]
  | _, _ => []

end Stage1894

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1893.overrides,Stage1893.pieces⟩,Stage1893.quadraticRuns⟩,Stage1893.fullRuns⟩, ⟨⟨⟨Stage1894.overrides,Stage1894.pieces⟩,Stage1894.quadraticRuns⟩,Stage1894.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1894 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5525 (ordinaryHeadBands% 5525,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1892 Rebate800OrdinaryScanReads1890To1892.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1892<headSlot k) (high : headSlot k≤1894) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1893 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1894 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1893=5525 by decide +kernel] at lower
  rw [show firstHeadScore 1894=5529 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5525≤k := lower.trans starts
  have beforeEnd : k<5537 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1892 1894
    Rebate800OrdinaryScanReads1890To1892.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1892To1894

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1894To1896

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1895

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30809,31461)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9316,.truncation 4⟩, ⟨18939,.truncation 2⟩, ⟨20393,.fallback⟩, ⟨28405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14206,.truncation 3⟩, ⟨23672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17760,.truncation 2⟩, ⟨18939,.neighbor⟩, ⟨19739,.truncation 2⟩, ⟨20393,.fallback⟩, ⟨29205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14007,.truncation 3⟩, ⟨14206,.neighbor⟩, ⟨14862,.truncation 3⟩, ⟨23289,.truncation 1⟩, ⟨23672,.neighbor⟩, ⟨24472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17760,.truncation 2⟩, ⟨19739,.neighbor⟩, ⟨20394,.truncation 2⟩, ⟨30005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23289,.truncation 1⟩, ⟨24472,.neighbor⟩, ⟨25272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23289,.truncation 1⟩, ⟨25272,.neighbor⟩, ⟨25923,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18939,20393)]
  | 1, true => [(19739,20393)]
  | _, _ => []

end Stage1895

namespace Stage1896

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30805,31458)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9300,.truncation 4⟩, ⟨18927,.truncation 2⟩, ⟨20383,.fallback⟩, ⟨28401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14190,.truncation 3⟩, ⟨23664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17748,.truncation 2⟩, ⟨18927,.neighbor⟩, ⟨19727,.truncation 2⟩, ⟨20383,.fallback⟩, ⟨29201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13991,.truncation 3⟩, ⟨13996,.neighbor⟩, ⟨13997,.truncation 3⟩, ⟨13999,.neighbor⟩, ⟨14000,.truncation 3⟩, ⟨14002,.neighbor⟩, ⟨14003,.truncation 3⟩, ⟨14190,.neighbor⟩, ⟨14847,.truncation 3⟩, ⟨23281,.truncation 1⟩, ⟨23664,.neighbor⟩, ⟨24464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17748,.truncation 2⟩, ⟨19727,.neighbor⟩, ⟨20383,.truncation 2⟩, ⟨30001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23281,.truncation 1⟩, ⟨24464,.neighbor⟩, ⟨25264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23281,.truncation 1⟩, ⟨25264,.neighbor⟩, ⟨25919,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18927,20383)]
  | 1, true => [(19727,20383)]
  | _, _ => []

end Stage1896

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1895.overrides,Stage1895.pieces⟩,Stage1895.quadraticRuns⟩,Stage1895.fullRuns⟩, ⟨⟨⟨Stage1896.overrides,Stage1896.pieces⟩,Stage1896.quadraticRuns⟩,Stage1896.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1896.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5533 (ordinaryHeadBands% 5533,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1894 Rebate800OrdinaryScanReads1892To1894.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1894<headSlot k) (high : headSlot k≤1896) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1895 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1896 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1895=5533 by decide +kernel] at lower
  rw [show firstHeadScore 1896=5537 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5533≤k := lower.trans starts
  have beforeEnd : k<5545 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1894 1896
    Rebate800OrdinaryScanReads1892To1894.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1894To1896

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1864To1896

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1864 1896 Rebate800OrdinaryBoundary1864.packed Rebate800OrdinaryBoundary1896.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1864To1866.block).append Rebate800OrdinaryScanReads1866To1868.block).append Rebate800OrdinaryScanReads1868To1870.block).append Rebate800OrdinaryScanReads1870To1872.block).append Rebate800OrdinaryScanReads1872To1874.block).append Rebate800OrdinaryScanReads1874To1876.block).append Rebate800OrdinaryScanReads1876To1878.block).append Rebate800OrdinaryScanReads1878To1880.block).append Rebate800OrdinaryScanReads1880To1882.block).append Rebate800OrdinaryScanReads1882To1884.block).append Rebate800OrdinaryScanReads1884To1886.block).append Rebate800OrdinaryScanReads1886To1888.block).append Rebate800OrdinaryScanReads1888To1890.block).append Rebate800OrdinaryScanReads1890To1892.block).append Rebate800OrdinaryScanReads1892To1894.block).append Rebate800OrdinaryScanReads1894To1896.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1864To1896
