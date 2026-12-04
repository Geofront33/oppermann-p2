import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1800
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1832

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1800To1802

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1801

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31185,31589)]
  | 5 => [(31185,31578)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10953,.truncation 4⟩, ⟨20067,.truncation 2⟩, ⟨21273,.fallback⟩, ⟨28781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15710,.truncation 3⟩, ⟨24424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10950,.truncation 4⟩, ⟨18889,.truncation 2⟩, ⟨20067,.neighbor⟩, ⟨20867,.truncation 2⟩, ⟨21273,.fallback⟩, ⟨29581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15077,.truncation 3⟩, ⟨15710,.neighbor⟩, ⟨16118,.truncation 3⟩, ⟨24041,.truncation 1⟩, ⟨24424,.neighbor⟩, ⟨25224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18889,.truncation 2⟩, ⟨20867,.neighbor⟩, ⟨21274,.truncation 2⟩, ⟨30381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16118,.neighbor⟩, ⟨24041,.truncation 1⟩, ⟨25224,.neighbor⟩, ⟨26024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24041,.truncation 1⟩, ⟨26024,.neighbor⟩, ⟨26427,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20067,21273)]
  | 1, true => [(20867,21273)]
  | _, _ => []

end Stage1801

namespace Stage1802

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31181,31586)]
  | 5 => [(31181,31577)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10933,.truncation 4⟩, ⟨20055,.truncation 2⟩, ⟨21263,.fallback⟩, ⟨28777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15694,.truncation 3⟩, ⟨24416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10933,.truncation 4⟩, ⟨18877,.truncation 2⟩, ⟨20055,.neighbor⟩, ⟨20855,.truncation 2⟩, ⟨21263,.fallback⟩, ⟨29577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15062,.truncation 3⟩, ⟨15694,.neighbor⟩, ⟨16103,.truncation 3⟩, ⟨24033,.truncation 1⟩, ⟨24416,.neighbor⟩, ⟨25216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18877,.truncation 2⟩, ⟨20855,.neighbor⟩, ⟨21263,.truncation 2⟩, ⟨30377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16103,.neighbor⟩, ⟨24033,.truncation 1⟩, ⟨25216,.neighbor⟩, ⟨26016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24033,.truncation 1⟩, ⟨26016,.neighbor⟩, ⟨26423,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20055,21263)]
  | 1, true => [(20855,21263)]
  | _, _ => []

end Stage1802

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1801.overrides,Stage1801.pieces⟩,Stage1801.quadraticRuns⟩,Stage1801.fullRuns⟩, ⟨⟨⟨Stage1802.overrides,Stage1802.pieces⟩,Stage1802.quadraticRuns⟩,Stage1802.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1802 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5157 (ordinaryHeadBands% 5157,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1800 Rebate800OrdinaryBoundary1800.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1800<headSlot k) (high : headSlot k≤1802) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1801 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1802 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1801=5157 by decide +kernel] at lower
  rw [show firstHeadScore 1802=5161 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5157≤k := lower.trans starts
  have beforeEnd : k<5169 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1800 1802
    Rebate800OrdinaryBoundary1800.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1800To1802

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1802To1804

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1803

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31177,31585)]
  | 5 => [(31177,31574)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10917,.truncation 4⟩, ⟨20043,.truncation 2⟩, ⟨21253,.fallback⟩, ⟨28773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15678,.truncation 3⟩, ⟨24408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10914,.truncation 4⟩, ⟨18865,.truncation 2⟩, ⟨20043,.neighbor⟩, ⟨20843,.truncation 2⟩, ⟨21253,.fallback⟩, ⟨29573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15048,.truncation 3⟩, ⟨15052,.neighbor⟩, ⟨15053,.truncation 3⟩, ⟨15054,.neighbor⟩, ⟨15055,.truncation 3⟩, ⟨15678,.neighbor⟩, ⟨16090,.truncation 3⟩, ⟨24025,.truncation 1⟩, ⟨24408,.neighbor⟩, ⟨25208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18865,.truncation 2⟩, ⟨20843,.neighbor⟩, ⟨21254,.truncation 2⟩, ⟨30373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16090,.neighbor⟩, ⟨24025,.truncation 1⟩, ⟨25208,.neighbor⟩, ⟨26008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24025,.truncation 1⟩, ⟨26008,.neighbor⟩, ⟨26416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20043,21253)]
  | 1, true => [(20843,21253)]
  | _, _ => []

end Stage1803

namespace Stage1804

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31173,31585)]
  | 5 => [(31173,31574)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10900,.truncation 4⟩, ⟨20031,.truncation 2⟩, ⟨21245,.fallback⟩, ⟨28769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15662,.truncation 3⟩, ⟨24400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10898,.truncation 4⟩, ⟨18853,.truncation 2⟩, ⟨20031,.neighbor⟩, ⟨20831,.truncation 2⟩, ⟨21244,.fallback⟩, ⟨29569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15042,.truncation 3⟩, ⟨15044,.neighbor⟩, ⟨15045,.truncation 3⟩, ⟨15662,.neighbor⟩, ⟨16078,.truncation 3⟩, ⟨24017,.truncation 1⟩, ⟨24400,.neighbor⟩, ⟨25200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18853,.truncation 2⟩, ⟨20831,.neighbor⟩, ⟨21246,.truncation 2⟩, ⟨30369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16078,.neighbor⟩, ⟨24017,.truncation 1⟩, ⟨25200,.neighbor⟩, ⟨26000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24017,.truncation 1⟩, ⟨26000,.neighbor⟩, ⟨26411,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20031,21245)]
  | 1, true => [(20831,21244)]
  | _, _ => []

end Stage1804

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1803.overrides,Stage1803.pieces⟩,Stage1803.quadraticRuns⟩,Stage1803.fullRuns⟩, ⟨⟨⟨Stage1804.overrides,Stage1804.pieces⟩,Stage1804.quadraticRuns⟩,Stage1804.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1804 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5165 (ordinaryHeadBands% 5165,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1802 Rebate800OrdinaryScanReads1800To1802.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1802<headSlot k) (high : headSlot k≤1804) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1803 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1804 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1803=5165 by decide +kernel] at lower
  rw [show firstHeadScore 1804=5169 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5165≤k := lower.trans starts
  have beforeEnd : k<5177 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1802 1804
    Rebate800OrdinaryScanReads1800To1802.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1802To1804

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1804To1806

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1805

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31169,31581)]
  | 5 => [(31169,31573)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10881,.truncation 4⟩, ⟨20019,.truncation 2⟩, ⟨21235,.fallback⟩, ⟨28765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15646,.truncation 3⟩, ⟨24392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10881,.truncation 4⟩, ⟨18841,.truncation 2⟩, ⟨20019,.neighbor⟩, ⟨20819,.truncation 2⟩, ⟨21235,.fallback⟩, ⟨29565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15029,.truncation 3⟩, ⟨15646,.neighbor⟩, ⟨16062,.truncation 3⟩, ⟨24009,.truncation 1⟩, ⟨24392,.neighbor⟩, ⟨25192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18841,.truncation 2⟩, ⟨20819,.neighbor⟩, ⟨21235,.truncation 2⟩, ⟨30365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16062,.neighbor⟩, ⟨24009,.truncation 1⟩, ⟨25192,.neighbor⟩, ⟨25992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24009,.truncation 1⟩, ⟨25992,.neighbor⟩, ⟨26407,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20019,21235)]
  | 1, true => [(20819,21235)]
  | _, _ => []

end Stage1805

namespace Stage1806

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31165,31581)]
  | 5 => [(31165,31570)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10864,.truncation 4⟩, ⟨20007,.truncation 2⟩, ⟨21225,.fallback⟩, ⟨28761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15630,.truncation 3⟩, ⟨24384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10862,.truncation 4⟩, ⟨18829,.truncation 2⟩, ⟨20007,.neighbor⟩, ⟨20807,.truncation 2⟩, ⟨21224,.fallback⟩, ⟨29561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15013,.truncation 3⟩, ⟨15630,.neighbor⟩, ⟨16050,.truncation 3⟩, ⟨24001,.truncation 1⟩, ⟨24384,.neighbor⟩, ⟨25184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18829,.truncation 2⟩, ⟨20807,.neighbor⟩, ⟨21226,.truncation 2⟩, ⟨30361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16050,.neighbor⟩, ⟨24001,.truncation 1⟩, ⟨25184,.neighbor⟩, ⟨25984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24001,.truncation 1⟩, ⟨25984,.neighbor⟩, ⟨26400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20007,21225)]
  | 1, true => [(20807,21224)]
  | _, _ => []

end Stage1806

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1805.overrides,Stage1805.pieces⟩,Stage1805.quadraticRuns⟩,Stage1805.fullRuns⟩, ⟨⟨⟨Stage1806.overrides,Stage1806.pieces⟩,Stage1806.quadraticRuns⟩,Stage1806.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1806 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5173 (ordinaryHeadBands% 5173,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1804 Rebate800OrdinaryScanReads1802To1804.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1804<headSlot k) (high : headSlot k≤1806) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1805 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1806 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1805=5173 by decide +kernel] at lower
  rw [show firstHeadScore 1806=5177 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5173≤k := lower.trans starts
  have beforeEnd : k<5185 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1804 1806
    Rebate800OrdinaryScanReads1802To1804.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1804To1806

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1806To1808

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1807

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31161,31581)]
  | 5 => [(31161,31570)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10848,.truncation 4⟩, ⟨19995,.truncation 2⟩, ⟨21217,.fallback⟩, ⟨28757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15614,.truncation 3⟩, ⟨24376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10846,.truncation 4⟩, ⟨18817,.truncation 2⟩, ⟨19995,.neighbor⟩, ⟨20795,.truncation 2⟩, ⟨21216,.fallback⟩, ⟨29557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15002,.truncation 3⟩, ⟨15005,.neighbor⟩, ⟨15006,.truncation 3⟩, ⟨15614,.neighbor⟩, ⟨16038,.truncation 3⟩, ⟨23993,.truncation 1⟩, ⟨24376,.neighbor⟩, ⟨25176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18817,.truncation 2⟩, ⟨20795,.neighbor⟩, ⟨21218,.truncation 2⟩, ⟨30357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16038,.neighbor⟩, ⟨23993,.truncation 1⟩, ⟨25176,.neighbor⟩, ⟨25976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23993,.truncation 1⟩, ⟨25976,.neighbor⟩, ⟨26395,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19995,21217)]
  | 1, true => [(20795,21216)]
  | _, _ => []

end Stage1807

namespace Stage1808

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31157,31577)]
  | 5 => [(31157,31569)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10829,.truncation 4⟩, ⟨19983,.truncation 2⟩, ⟨21207,.fallback⟩, ⟨28753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15598,.truncation 3⟩, ⟨24368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10829,.truncation 4⟩, ⟨18805,.truncation 2⟩, ⟨19983,.neighbor⟩, ⟨20783,.truncation 2⟩, ⟨21207,.fallback⟩, ⟨29553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14992,.truncation 3⟩, ⟨14993,.neighbor⟩, ⟨14994,.truncation 3⟩, ⟨14995,.neighbor⟩, ⟨14997,.truncation 3⟩, ⟨15598,.neighbor⟩, ⟨16022,.truncation 3⟩, ⟨23985,.truncation 1⟩, ⟨24368,.neighbor⟩, ⟨25168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18805,.truncation 2⟩, ⟨20783,.neighbor⟩, ⟨21207,.truncation 2⟩, ⟨30353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16022,.neighbor⟩, ⟨23985,.truncation 1⟩, ⟨25168,.neighbor⟩, ⟨25968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23985,.truncation 1⟩, ⟨25968,.neighbor⟩, ⟨26390,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19983,21207)]
  | 1, true => [(20783,21207)]
  | _, _ => []

end Stage1808

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1807.overrides,Stage1807.pieces⟩,Stage1807.quadraticRuns⟩,Stage1807.fullRuns⟩, ⟨⟨⟨Stage1808.overrides,Stage1808.pieces⟩,Stage1808.quadraticRuns⟩,Stage1808.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1808 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5181 (ordinaryHeadBands% 5181,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1806 Rebate800OrdinaryScanReads1804To1806.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1806<headSlot k) (high : headSlot k≤1808) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1807 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1808 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1807=5181 by decide +kernel] at lower
  rw [show firstHeadScore 1808=5185 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5181≤k := lower.trans starts
  have beforeEnd : k<5193 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1806 1808
    Rebate800OrdinaryScanReads1804To1806.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1806To1808

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1808To1810

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1809

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31153,31577)]
  | 5 => [(31153,31565)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10812,.truncation 4⟩, ⟨19971,.truncation 2⟩, ⟨21197,.fallback⟩, ⟨28749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15582,.truncation 3⟩, ⟨24360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10809,.truncation 4⟩, ⟨18793,.truncation 2⟩, ⟨19971,.neighbor⟩, ⟨20771,.truncation 2⟩, ⟨21196,.fallback⟩, ⟨29549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14983,.truncation 3⟩, ⟨15582,.neighbor⟩, ⟨16010,.truncation 3⟩, ⟨23977,.truncation 1⟩, ⟨24360,.neighbor⟩, ⟨25160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18793,.truncation 2⟩, ⟨20771,.neighbor⟩, ⟨21197,.truncation 2⟩, ⟨30349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16010,.neighbor⟩, ⟨23977,.truncation 1⟩, ⟨25160,.neighbor⟩, ⟨25960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23977,.truncation 1⟩, ⟨25960,.neighbor⟩, ⟨26384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19971,21197)]
  | 1, true => [(20771,21196)]
  | _, _ => []

end Stage1809

namespace Stage1810

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31149,31577)]
  | 5 => [(31158,31565)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10796,.truncation 4⟩, ⟨19959,.truncation 2⟩, ⟨21189,.fallback⟩, ⟨28745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15566,.truncation 3⟩, ⟨24352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10793,.truncation 4⟩, ⟨18781,.truncation 2⟩, ⟨19959,.neighbor⟩, ⟨20759,.truncation 2⟩, ⟨21188,.fallback⟩, ⟨29545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14970,.truncation 3⟩, ⟨14971,.neighbor⟩, ⟨14974,.truncation 3⟩, ⟨15566,.neighbor⟩, ⟨15998,.truncation 3⟩, ⟨23969,.truncation 1⟩, ⟨24352,.neighbor⟩, ⟨25152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18781,.truncation 2⟩, ⟨20759,.neighbor⟩, ⟨21189,.truncation 2⟩, ⟨30345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15998,.neighbor⟩, ⟨23969,.truncation 1⟩, ⟨25152,.neighbor⟩, ⟨25952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23969,.truncation 1⟩, ⟨25952,.neighbor⟩, ⟨26378,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19959,21189)]
  | 1, true => [(20759,21188)]
  | _, _ => []

end Stage1810

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1809.overrides,Stage1809.pieces⟩,Stage1809.quadraticRuns⟩,Stage1809.fullRuns⟩, ⟨⟨⟨Stage1810.overrides,Stage1810.pieces⟩,Stage1810.quadraticRuns⟩,Stage1810.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1810 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5189 (ordinaryHeadBands% 5189,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1808 Rebate800OrdinaryScanReads1806To1808.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1808<headSlot k) (high : headSlot k≤1810) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1809 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1810 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1809=5189 by decide +kernel] at lower
  rw [show firstHeadScore 1810=5193 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5189≤k := lower.trans starts
  have beforeEnd : k<5201 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1808 1810
    Rebate800OrdinaryScanReads1806To1808.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1808To1810

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1810To1812

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1811

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31145,31573)]
  | 5 => [(31182,31565)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10777,.truncation 4⟩, ⟨19947,.truncation 2⟩, ⟨21179,.fallback⟩, ⟨28741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15550,.truncation 3⟩, ⟨24344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10777,.truncation 4⟩, ⟨18769,.truncation 2⟩, ⟨19947,.neighbor⟩, ⟨20747,.truncation 2⟩, ⟨21179,.fallback⟩, ⟨29541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14960,.truncation 3⟩, ⟨14961,.neighbor⟩, ⟨14965,.truncation 3⟩, ⟨15550,.neighbor⟩, ⟨15982,.truncation 3⟩, ⟨23961,.truncation 1⟩, ⟨24344,.neighbor⟩, ⟨25144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18769,.truncation 2⟩, ⟨20747,.neighbor⟩, ⟨21179,.truncation 2⟩, ⟨30341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15982,.neighbor⟩, ⟨23961,.truncation 1⟩, ⟨25144,.neighbor⟩, ⟨25944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23961,.truncation 1⟩, ⟨25944,.neighbor⟩, ⟨26374,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19947,21179)]
  | 1, true => [(20747,21179)]
  | _, _ => []

end Stage1811

namespace Stage1812

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31141,31573)]
  | 5 => [(31206,31561)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10760,.truncation 4⟩, ⟨19935,.truncation 2⟩, ⟨21169,.fallback⟩, ⟨28737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15534,.truncation 3⟩, ⟨24336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10757,.truncation 4⟩, ⟨18757,.truncation 2⟩, ⟨19935,.neighbor⟩, ⟨20735,.truncation 2⟩, ⟨21168,.fallback⟩, ⟨29537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14950,.truncation 3⟩, ⟨15534,.neighbor⟩, ⟨15970,.truncation 3⟩, ⟨23953,.truncation 1⟩, ⟨24336,.neighbor⟩, ⟨25136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18757,.truncation 2⟩, ⟨20735,.neighbor⟩, ⟨21169,.truncation 2⟩, ⟨30337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15970,.neighbor⟩, ⟨23953,.truncation 1⟩, ⟨25136,.neighbor⟩, ⟨25936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23953,.truncation 1⟩, ⟨25936,.neighbor⟩, ⟨26368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19935,21169)]
  | 1, true => [(20735,21168)]
  | _, _ => []

end Stage1812

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1811.overrides,Stage1811.pieces⟩,Stage1811.quadraticRuns⟩,Stage1811.fullRuns⟩, ⟨⟨⟨Stage1812.overrides,Stage1812.pieces⟩,Stage1812.quadraticRuns⟩,Stage1812.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1812 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5197 (ordinaryHeadBands% 5197,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1810 Rebate800OrdinaryScanReads1808To1810.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1810<headSlot k) (high : headSlot k≤1812) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1811 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1812 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1811=5197 by decide +kernel] at lower
  rw [show firstHeadScore 1812=5201 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5197≤k := lower.trans starts
  have beforeEnd : k<5209 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1810 1812
    Rebate800OrdinaryScanReads1808To1810.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1810To1812

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1812To1814

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1813

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31137,31572)]
  | 5 => [(31230,31561)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10743,.truncation 4⟩, ⟨19923,.truncation 2⟩, ⟨21160,.fallback⟩, ⟨28733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15518,.truncation 3⟩, ⟨24328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10741,.truncation 4⟩, ⟨18745,.truncation 2⟩, ⟨19923,.neighbor⟩, ⟨20723,.truncation 2⟩, ⟨21160,.fallback⟩, ⟨29533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14935,.truncation 3⟩, ⟨15518,.neighbor⟩, ⟨15957,.truncation 3⟩, ⟨23945,.truncation 1⟩, ⟨24328,.neighbor⟩, ⟨25128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18745,.truncation 2⟩, ⟨20723,.neighbor⟩, ⟨21161,.truncation 2⟩, ⟨30333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15957,.neighbor⟩, ⟨23945,.truncation 1⟩, ⟨25128,.neighbor⟩, ⟨25928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23945,.truncation 1⟩, ⟨25928,.neighbor⟩, ⟨26362,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19923,21160)]
  | 1, true => [(20723,21160)]
  | _, _ => []

end Stage1813

namespace Stage1814

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31133,31569)]
  | 5 => [(31254,31560)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10725,.truncation 4⟩, ⟨19911,.truncation 2⟩, ⟨21151,.fallback⟩, ⟨28729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15502,.truncation 3⟩, ⟨24320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10724,.truncation 4⟩, ⟨18733,.truncation 2⟩, ⟨19911,.neighbor⟩, ⟨20711,.truncation 2⟩, ⟨21151,.fallback⟩, ⟨29529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14919,.truncation 3⟩, ⟨15502,.neighbor⟩, ⟨15942,.truncation 3⟩, ⟨23937,.truncation 1⟩, ⟨24320,.neighbor⟩, ⟨25120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18733,.truncation 2⟩, ⟨20711,.neighbor⟩, ⟨21151,.truncation 2⟩, ⟨30329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15942,.neighbor⟩, ⟨23937,.truncation 1⟩, ⟨25120,.neighbor⟩, ⟨25920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23937,.truncation 1⟩, ⟨25920,.neighbor⟩, ⟨26358,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19911,21151)]
  | 1, true => [(20711,21151)]
  | _, _ => []

end Stage1814

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1813.overrides,Stage1813.pieces⟩,Stage1813.quadraticRuns⟩,Stage1813.fullRuns⟩, ⟨⟨⟨Stage1814.overrides,Stage1814.pieces⟩,Stage1814.quadraticRuns⟩,Stage1814.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1814 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5205 (ordinaryHeadBands% 5205,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1812 Rebate800OrdinaryScanReads1810To1812.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1812<headSlot k) (high : headSlot k≤1814) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1813 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1814 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1813=5205 by decide +kernel] at lower
  rw [show firstHeadScore 1814=5209 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5205≤k := lower.trans starts
  have beforeEnd : k<5217 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1812 1814
    Rebate800OrdinaryScanReads1810To1812.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1812To1814

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1814To1816

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1815

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31129,31568)]
  | 5 => [(31278,31557)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10707,.truncation 4⟩, ⟨19899,.truncation 2⟩, ⟨21140,.fallback⟩, ⟨28725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15486,.truncation 3⟩, ⟨24312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10705,.truncation 4⟩, ⟨18721,.truncation 2⟩, ⟨19899,.neighbor⟩, ⟨20699,.truncation 2⟩, ⟨21140,.fallback⟩, ⟨29525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14903,.truncation 3⟩, ⟨14904,.neighbor⟩, ⟨14906,.truncation 3⟩, ⟨14908,.neighbor⟩, ⟨14910,.truncation 3⟩, ⟨14911,.neighbor⟩, ⟨14913,.truncation 3⟩, ⟨15486,.neighbor⟩, ⟨15929,.truncation 3⟩, ⟨23929,.truncation 1⟩, ⟨24312,.neighbor⟩, ⟨25112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18721,.truncation 2⟩, ⟨20699,.neighbor⟩, ⟨21141,.truncation 2⟩, ⟨30325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15929,.neighbor⟩, ⟨23929,.truncation 1⟩, ⟨25112,.neighbor⟩, ⟨25912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23929,.truncation 1⟩, ⟨25912,.neighbor⟩, ⟨26352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19899,21140)]
  | 1, true => [(20699,21140)]
  | _, _ => []

end Stage1815

namespace Stage1816

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31125,31568)]
  | 5 => [(31302,31556)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10691,.truncation 4⟩, ⟨19887,.truncation 2⟩, ⟨21132,.fallback⟩, ⟨28721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15470,.truncation 3⟩, ⟨24304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10688,.truncation 4⟩, ⟨18709,.truncation 2⟩, ⟨19887,.neighbor⟩, ⟨20687,.truncation 2⟩, ⟨21131,.fallback⟩, ⟨29521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14902,.truncation 3⟩, ⟨15470,.neighbor⟩, ⟨15917,.truncation 3⟩, ⟨23921,.truncation 1⟩, ⟨24304,.neighbor⟩, ⟨25104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18709,.truncation 2⟩, ⟨20687,.neighbor⟩, ⟨21133,.truncation 2⟩, ⟨30321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15917,.neighbor⟩, ⟨23921,.truncation 1⟩, ⟨25104,.neighbor⟩, ⟨25904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23921,.truncation 1⟩, ⟨25904,.neighbor⟩, ⟨26346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19887,21132)]
  | 1, true => [(20687,21131)]
  | _, _ => []

end Stage1816

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1815.overrides,Stage1815.pieces⟩,Stage1815.quadraticRuns⟩,Stage1815.fullRuns⟩, ⟨⟨⟨Stage1816.overrides,Stage1816.pieces⟩,Stage1816.quadraticRuns⟩,Stage1816.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1816 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5213 (ordinaryHeadBands% 5213,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1814 Rebate800OrdinaryScanReads1812To1814.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1814<headSlot k) (high : headSlot k≤1816) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1815 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1816 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1815=5213 by decide +kernel] at lower
  rw [show firstHeadScore 1816=5217 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5213≤k := lower.trans starts
  have beforeEnd : k<5225 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1814 1816
    Rebate800OrdinaryScanReads1812To1814.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1814To1816

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1816To1818

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1817

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31121,31565)]
  | 5 => [(31326,31556)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10673,.truncation 4⟩, ⟨19875,.truncation 2⟩, ⟨21123,.fallback⟩, ⟨28717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15454,.truncation 3⟩, ⟨24296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10672,.truncation 4⟩, ⟨18697,.truncation 2⟩, ⟨19875,.neighbor⟩, ⟨20675,.truncation 2⟩, ⟨21123,.fallback⟩, ⟨29517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14887,.truncation 3⟩, ⟨14888,.neighbor⟩, ⟨14889,.truncation 3⟩, ⟨15454,.neighbor⟩, ⟨15902,.truncation 3⟩, ⟨23913,.truncation 1⟩, ⟨24296,.neighbor⟩, ⟨25096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18697,.truncation 2⟩, ⟨20675,.neighbor⟩, ⟨21123,.truncation 2⟩, ⟨30317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15902,.neighbor⟩, ⟨23913,.truncation 1⟩, ⟨25096,.neighbor⟩, ⟨25896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23913,.truncation 1⟩, ⟨25896,.neighbor⟩, ⟨26342,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19875,21123)]
  | 1, true => [(20675,21123)]
  | _, _ => []

end Stage1817

namespace Stage1818

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31117,31564)]
  | 5 => [(31350,31553)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10655,.truncation 4⟩, ⟨19863,.truncation 2⟩, ⟨21112,.fallback⟩, ⟨28713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15438,.truncation 3⟩, ⟨24288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10653,.truncation 4⟩, ⟨18685,.truncation 2⟩, ⟨19863,.neighbor⟩, ⟨20663,.truncation 2⟩, ⟨21111,.fallback⟩, ⟨29513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14873,.truncation 3⟩, ⟨14874,.neighbor⟩, ⟨14875,.truncation 3⟩, ⟨14876,.neighbor⟩, ⟨14882,.truncation 3⟩, ⟨14883,.neighbor⟩, ⟨14885,.truncation 3⟩, ⟨15438,.neighbor⟩, ⟨15889,.truncation 3⟩, ⟨23905,.truncation 1⟩, ⟨24288,.neighbor⟩, ⟨25088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18685,.truncation 2⟩, ⟨20663,.neighbor⟩, ⟨21113,.truncation 2⟩, ⟨30313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15889,.neighbor⟩, ⟨23905,.truncation 1⟩, ⟨25088,.neighbor⟩, ⟨25888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23905,.truncation 1⟩, ⟨25888,.neighbor⟩, ⟨26336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19863,21112)]
  | 1, true => [(20663,21111)]
  | _, _ => []

end Stage1818

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1817.overrides,Stage1817.pieces⟩,Stage1817.quadraticRuns⟩,Stage1817.fullRuns⟩, ⟨⟨⟨Stage1818.overrides,Stage1818.pieces⟩,Stage1818.quadraticRuns⟩,Stage1818.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1818 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5221 (ordinaryHeadBands% 5221,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1816 Rebate800OrdinaryScanReads1814To1816.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1816<headSlot k) (high : headSlot k≤1818) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1817 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1818 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1817=5221 by decide +kernel] at lower
  rw [show firstHeadScore 1818=5225 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5221≤k := lower.trans starts
  have beforeEnd : k<5233 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1816 1818
    Rebate800OrdinaryScanReads1814To1816.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1816To1818

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1818To1820

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1819

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31113,31564)]
  | 5 => [(31374,31552)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10639,.truncation 4⟩, ⟨19851,.truncation 2⟩, ⟨21104,.fallback⟩, ⟨28709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15422,.truncation 3⟩, ⟨24280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10636,.truncation 4⟩, ⟨18673,.truncation 2⟩, ⟨19851,.neighbor⟩, ⟨20651,.truncation 2⟩, ⟨21103,.fallback⟩, ⟨29509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14855,.truncation 3⟩, ⟨14856,.neighbor⟩, ⟨14858,.truncation 3⟩, ⟨14859,.neighbor⟩, ⟨14868,.truncation 3⟩, ⟨15422,.neighbor⟩, ⟨15877,.truncation 3⟩, ⟨23897,.truncation 1⟩, ⟨24280,.neighbor⟩, ⟨25080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18673,.truncation 2⟩, ⟨20651,.neighbor⟩, ⟨21105,.truncation 2⟩, ⟨30309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15877,.neighbor⟩, ⟨23897,.truncation 1⟩, ⟨25080,.neighbor⟩, ⟨25880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23897,.truncation 1⟩, ⟨25880,.neighbor⟩, ⟨26330,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19851,21104)]
  | 1, true => [(20651,21103)]
  | _, _ => []

end Stage1819

namespace Stage1820

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31109,31561)]
  | 5 => [(31398,31552)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10621,.truncation 4⟩, ⟨19839,.truncation 2⟩, ⟨21095,.fallback⟩, ⟨28705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15406,.truncation 3⟩, ⟨24272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10620,.truncation 4⟩, ⟨18661,.truncation 2⟩, ⟨19839,.neighbor⟩, ⟨20639,.truncation 2⟩, ⟨21095,.fallback⟩, ⟨29505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14853,.truncation 3⟩, ⟨15406,.neighbor⟩, ⟨15862,.truncation 3⟩, ⟨23889,.truncation 1⟩, ⟨24272,.neighbor⟩, ⟨25072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18661,.truncation 2⟩, ⟨20639,.neighbor⟩, ⟨21095,.truncation 2⟩, ⟨30305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15862,.neighbor⟩, ⟨23889,.truncation 1⟩, ⟨25072,.neighbor⟩, ⟨25872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23889,.truncation 1⟩, ⟨25872,.neighbor⟩, ⟨26325,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19839,21095)]
  | 1, true => [(20639,21095)]
  | _, _ => []

end Stage1820

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1819.overrides,Stage1819.pieces⟩,Stage1819.quadraticRuns⟩,Stage1819.fullRuns⟩, ⟨⟨⟨Stage1820.overrides,Stage1820.pieces⟩,Stage1820.quadraticRuns⟩,Stage1820.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1820 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5229 (ordinaryHeadBands% 5229,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1818 Rebate800OrdinaryScanReads1816To1818.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1818<headSlot k) (high : headSlot k≤1820) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1819 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1820 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1819=5229 by decide +kernel] at lower
  rw [show firstHeadScore 1820=5233 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5229≤k := lower.trans starts
  have beforeEnd : k<5241 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1818 1820
    Rebate800OrdinaryScanReads1816To1818.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1818To1820

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1820To1822

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1821

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31105,31560)]
  | 5 => [(31422,31549)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10602,.truncation 4⟩, ⟨19827,.truncation 2⟩, ⟨21084,.fallback⟩, ⟨28701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15390,.truncation 3⟩, ⟨24264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10601,.truncation 4⟩, ⟨18649,.truncation 2⟩, ⟨19827,.neighbor⟩, ⟨20627,.truncation 2⟩, ⟨21083,.fallback⟩, ⟨29501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14840,.truncation 3⟩, ⟨15390,.neighbor⟩, ⟨15849,.truncation 3⟩, ⟨23881,.truncation 1⟩, ⟨24264,.neighbor⟩, ⟨25064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18649,.truncation 2⟩, ⟨20627,.neighbor⟩, ⟨21085,.truncation 2⟩, ⟨30301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15849,.neighbor⟩, ⟨23881,.truncation 1⟩, ⟨25064,.neighbor⟩, ⟨25864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23881,.truncation 1⟩, ⟨25864,.neighbor⟩, ⟨26320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19827,21084)]
  | 1, true => [(20627,21083)]
  | _, _ => []

end Stage1821

namespace Stage1822

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31101,31560)]
  | 5 => [(31446,31548)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10586,.truncation 4⟩, ⟨19815,.truncation 2⟩, ⟨21076,.fallback⟩, ⟨28697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15374,.truncation 3⟩, ⟨24256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10584,.truncation 4⟩, ⟨18637,.truncation 2⟩, ⟨19815,.neighbor⟩, ⟨20615,.truncation 2⟩, ⟨21075,.fallback⟩, ⟨29497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14823,.truncation 3⟩, ⟨14824,.neighbor⟩, ⟨14830,.truncation 3⟩, ⟨14831,.neighbor⟩, ⟨14832,.truncation 3⟩, ⟨14833,.neighbor⟩, ⟨14836,.truncation 3⟩, ⟨15374,.neighbor⟩, ⟨15837,.truncation 3⟩, ⟨23873,.truncation 1⟩, ⟨24256,.neighbor⟩, ⟨25056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18637,.truncation 2⟩, ⟨20615,.neighbor⟩, ⟨21076,.truncation 2⟩, ⟨30297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15837,.neighbor⟩, ⟨23873,.truncation 1⟩, ⟨25056,.neighbor⟩, ⟨25856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23873,.truncation 1⟩, ⟨25856,.neighbor⟩, ⟨26313,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19815,21076)]
  | 1, true => [(20615,21075)]
  | _, _ => []

end Stage1822

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1821.overrides,Stage1821.pieces⟩,Stage1821.quadraticRuns⟩,Stage1821.fullRuns⟩, ⟨⟨⟨Stage1822.overrides,Stage1822.pieces⟩,Stage1822.quadraticRuns⟩,Stage1822.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1822 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5237 (ordinaryHeadBands% 5237,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1820 Rebate800OrdinaryScanReads1818To1820.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1820<headSlot k) (high : headSlot k≤1822) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1821 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1822 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1821=5237 by decide +kernel] at lower
  rw [show firstHeadScore 1822=5241 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5237≤k := lower.trans starts
  have beforeEnd : k<5249 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1820 1822
    Rebate800OrdinaryScanReads1818To1820.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1820To1822

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1822To1824

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1823

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31097,31557)]
  | 5 => [(31470,31547)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10569,.truncation 4⟩, ⟨19803,.truncation 2⟩, ⟨21067,.fallback⟩, ⟨28693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15358,.truncation 3⟩, ⟨24248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10567,.truncation 4⟩, ⟨18625,.truncation 2⟩, ⟨19803,.neighbor⟩, ⟨20603,.truncation 2⟩, ⟨21067,.fallback⟩, ⟨29493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14814,.truncation 3⟩, ⟨14815,.neighbor⟩, ⟨14817,.truncation 3⟩, ⟨14818,.neighbor⟩, ⟨14820,.truncation 3⟩, ⟨14821,.neighbor⟩, ⟨14822,.truncation 3⟩, ⟨15358,.neighbor⟩, ⟨15822,.truncation 3⟩, ⟨23865,.truncation 1⟩, ⟨24248,.neighbor⟩, ⟨25048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18625,.truncation 2⟩, ⟨20603,.neighbor⟩, ⟨21067,.truncation 2⟩, ⟨30293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15822,.neighbor⟩, ⟨23865,.truncation 1⟩, ⟨25048,.neighbor⟩, ⟨25848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23865,.truncation 1⟩, ⟨25848,.neighbor⟩, ⟨26309,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19803,21067)]
  | 1, true => [(20603,21067)]
  | _, _ => []

end Stage1823

namespace Stage1824

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31093,31556)]
  | 5 => [(31494,31545)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10550,.truncation 4⟩, ⟨19791,.truncation 2⟩, ⟨21056,.fallback⟩, ⟨28689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15342,.truncation 3⟩, ⟨24240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10549,.truncation 4⟩, ⟨18613,.truncation 2⟩, ⟨19791,.neighbor⟩, ⟨20591,.truncation 2⟩, ⟨21055,.fallback⟩, ⟨29489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14808,.truncation 3⟩, ⟨15342,.neighbor⟩, ⟨15809,.truncation 3⟩, ⟨23857,.truncation 1⟩, ⟨24240,.neighbor⟩, ⟨25040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18613,.truncation 2⟩, ⟨20591,.neighbor⟩, ⟨21056,.truncation 2⟩, ⟨30289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15809,.neighbor⟩, ⟨23857,.truncation 1⟩, ⟨25040,.neighbor⟩, ⟨25840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23857,.truncation 1⟩, ⟨25840,.neighbor⟩, ⟨26304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19791,21056)]
  | 1, true => [(20591,21055)]
  | _, _ => []

end Stage1824

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1823.overrides,Stage1823.pieces⟩,Stage1823.quadraticRuns⟩,Stage1823.fullRuns⟩, ⟨⟨⟨Stage1824.overrides,Stage1824.pieces⟩,Stage1824.quadraticRuns⟩,Stage1824.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1824 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5245 (ordinaryHeadBands% 5245,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1822 Rebate800OrdinaryScanReads1820To1822.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1822<headSlot k) (high : headSlot k≤1824) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1823 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1824 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1823=5245 by decide +kernel] at lower
  rw [show firstHeadScore 1824=5249 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5245≤k := lower.trans starts
  have beforeEnd : k<5257 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1822 1824
    Rebate800OrdinaryScanReads1820To1822.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1822To1824

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1824To1826

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1825

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31089,31555)]
  | 5 => [(31518,31543)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10534,.truncation 4⟩, ⟨19779,.truncation 2⟩, ⟨21047,.fallback⟩, ⟨28685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15326,.truncation 3⟩, ⟨24232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10531,.truncation 4⟩, ⟨18601,.truncation 2⟩, ⟨19779,.neighbor⟩, ⟨20579,.truncation 2⟩, ⟨21047,.fallback⟩, ⟨29485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14791,.truncation 3⟩, ⟨14792,.neighbor⟩, ⟨14793,.truncation 3⟩, ⟨14796,.neighbor⟩, ⟨14797,.truncation 3⟩, ⟨14800,.neighbor⟩, ⟨14801,.truncation 3⟩, ⟨14802,.neighbor⟩, ⟨14805,.truncation 3⟩, ⟨15326,.neighbor⟩, ⟨15796,.truncation 3⟩, ⟨23849,.truncation 1⟩, ⟨24232,.neighbor⟩, ⟨25032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18601,.truncation 2⟩, ⟨20579,.neighbor⟩, ⟨21048,.truncation 2⟩, ⟨30285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15796,.neighbor⟩, ⟨23849,.truncation 1⟩, ⟨25032,.neighbor⟩, ⟨25832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23849,.truncation 1⟩, ⟨25832,.neighbor⟩, ⟨26297,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19779,21047)]
  | 1, true => [(20579,21047)]
  | _, _ => []

end Stage1825

namespace Stage1826

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31085,31553)]
  | 5 => [(31542,31543)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10517,.truncation 4⟩, ⟨19767,.truncation 2⟩, ⟨21039,.fallback⟩, ⟨28681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15310,.truncation 3⟩, ⟨24224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10515,.truncation 4⟩, ⟨18589,.truncation 2⟩, ⟨19767,.neighbor⟩, ⟨20567,.truncation 2⟩, ⟨21039,.fallback⟩, ⟨29481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14778,.truncation 3⟩, ⟨14779,.neighbor⟩, ⟨14781,.truncation 3⟩, ⟨14785,.neighbor⟩, ⟨14786,.truncation 3⟩, ⟨15310,.neighbor⟩, ⟨15782,.truncation 3⟩, ⟨23841,.truncation 1⟩, ⟨24224,.neighbor⟩, ⟨25024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18589,.truncation 2⟩, ⟨20567,.neighbor⟩, ⟨21039,.truncation 2⟩, ⟨30281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15782,.neighbor⟩, ⟨23841,.truncation 1⟩, ⟨25024,.neighbor⟩, ⟨25824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23841,.truncation 1⟩, ⟨25824,.neighbor⟩, ⟨26293,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19767,21039)]
  | 1, true => [(20567,21039)]
  | _, _ => []

end Stage1826

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1825.overrides,Stage1825.pieces⟩,Stage1825.quadraticRuns⟩,Stage1825.fullRuns⟩, ⟨⟨⟨Stage1826.overrides,Stage1826.pieces⟩,Stage1826.quadraticRuns⟩,Stage1826.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1826 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5253 (ordinaryHeadBands% 5253,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1824 Rebate800OrdinaryScanReads1822To1824.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1824<headSlot k) (high : headSlot k≤1826) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1825 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1826 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1825=5253 by decide +kernel] at lower
  rw [show firstHeadScore 1826=5257 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5253≤k := lower.trans starts
  have beforeEnd : k<5265 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1824 1826
    Rebate800OrdinaryScanReads1822To1824.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1824To1826

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1826To1828

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1827

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31081,31551)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10498,.truncation 4⟩, ⟨19755,.truncation 2⟩, ⟨21027,.fallback⟩, ⟨28677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15294,.truncation 3⟩, ⟨24216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18577,.truncation 2⟩, ⟨19755,.neighbor⟩, ⟨20555,.truncation 2⟩, ⟨21027,.fallback⟩, ⟨29477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14772,.truncation 3⟩, ⟨14773,.neighbor⟩, ⟨14774,.truncation 3⟩, ⟨15294,.neighbor⟩, ⟨15768,.truncation 3⟩, ⟨23833,.truncation 1⟩, ⟨24216,.neighbor⟩, ⟨25016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18577,.truncation 2⟩, ⟨20555,.neighbor⟩, ⟨21028,.truncation 2⟩, ⟨30277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23833,.truncation 1⟩, ⟨25016,.neighbor⟩, ⟨25816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23833,.truncation 1⟩, ⟨25816,.neighbor⟩, ⟨26288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19755,21027)]
  | 1, true => [(20555,21027)]
  | _, _ => []

end Stage1827

namespace Stage1828

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31077,31551)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10481,.truncation 4⟩, ⟨19743,.truncation 2⟩, ⟨21019,.fallback⟩, ⟨28673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15278,.truncation 3⟩, ⟨24208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18565,.truncation 2⟩, ⟨19743,.neighbor⟩, ⟨20543,.truncation 2⟩, ⟨21019,.fallback⟩, ⟨29473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14759,.truncation 3⟩, ⟨14762,.neighbor⟩, ⟨14763,.truncation 3⟩, ⟨15278,.neighbor⟩, ⟨15756,.truncation 3⟩, ⟨23825,.truncation 1⟩, ⟨24208,.neighbor⟩, ⟨25008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18565,.truncation 2⟩, ⟨20543,.neighbor⟩, ⟨21020,.truncation 2⟩, ⟨30273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23825,.truncation 1⟩, ⟨25008,.neighbor⟩, ⟨25808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23825,.truncation 1⟩, ⟨25808,.neighbor⟩, ⟨26281,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19743,21019)]
  | 1, true => [(20543,21019)]
  | _, _ => []

end Stage1828

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1827.overrides,Stage1827.pieces⟩,Stage1827.quadraticRuns⟩,Stage1827.fullRuns⟩, ⟨⟨⟨Stage1828.overrides,Stage1828.pieces⟩,Stage1828.quadraticRuns⟩,Stage1828.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1828 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5261 (ordinaryHeadBands% 5261,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1826 Rebate800OrdinaryScanReads1824To1826.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1826<headSlot k) (high : headSlot k≤1828) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1827 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1828 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1827=5261 by decide +kernel] at lower
  rw [show firstHeadScore 1828=5265 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5261≤k := lower.trans starts
  have beforeEnd : k<5273 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1826 1828
    Rebate800OrdinaryScanReads1824To1826.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1826To1828

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1828To1830

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1829

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31073,31549)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10465,.truncation 4⟩, ⟨19731,.truncation 2⟩, ⟨21011,.fallback⟩, ⟨28669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15262,.truncation 3⟩, ⟨24200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18553,.truncation 2⟩, ⟨19731,.neighbor⟩, ⟨20531,.truncation 2⟩, ⟨21010,.fallback⟩, ⟨29469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14743,.truncation 3⟩, ⟨14744,.neighbor⟩, ⟨14749,.truncation 3⟩, ⟨14750,.neighbor⟩, ⟨14751,.truncation 3⟩, ⟨14755,.neighbor⟩, ⟨14756,.truncation 3⟩, ⟨15262,.neighbor⟩, ⟨15742,.truncation 3⟩, ⟨23817,.truncation 1⟩, ⟨24200,.neighbor⟩, ⟨25000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18553,.truncation 2⟩, ⟨20531,.neighbor⟩, ⟨21011,.truncation 2⟩, ⟨30269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23817,.truncation 1⟩, ⟨25000,.neighbor⟩, ⟨25800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23817,.truncation 1⟩, ⟨25800,.neighbor⟩, ⟨26277,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19731,21011)]
  | 1, true => [(20531,21010)]
  | _, _ => []

end Stage1829

namespace Stage1830

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31069,31547)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10445,.truncation 4⟩, ⟨19719,.truncation 2⟩, ⟨20999,.fallback⟩, ⟨28665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15246,.truncation 3⟩, ⟨24192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18541,.truncation 2⟩, ⟨19719,.neighbor⟩, ⟨20519,.truncation 2⟩, ⟨20999,.fallback⟩, ⟨29465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14741,.truncation 3⟩, ⟨15246,.neighbor⟩, ⟨15728,.truncation 3⟩, ⟨23809,.truncation 1⟩, ⟨24192,.neighbor⟩, ⟨24992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18541,.truncation 2⟩, ⟨20519,.neighbor⟩, ⟨21000,.truncation 2⟩, ⟨30265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23809,.truncation 1⟩, ⟨24992,.neighbor⟩, ⟨25792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23809,.truncation 1⟩, ⟨25792,.neighbor⟩, ⟨26272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19719,20999)]
  | 1, true => [(20519,20999)]
  | _, _ => []

end Stage1830

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1829.overrides,Stage1829.pieces⟩,Stage1829.quadraticRuns⟩,Stage1829.fullRuns⟩, ⟨⟨⟨Stage1830.overrides,Stage1830.pieces⟩,Stage1830.quadraticRuns⟩,Stage1830.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1830 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5269 (ordinaryHeadBands% 5269,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1828 Rebate800OrdinaryScanReads1826To1828.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1828<headSlot k) (high : headSlot k≤1830) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1829 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1830 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1829=5269 by decide +kernel] at lower
  rw [show firstHeadScore 1830=5273 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5269≤k := lower.trans starts
  have beforeEnd : k<5281 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1828 1830
    Rebate800OrdinaryScanReads1826To1828.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1828To1830

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1830To1832

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1831

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31065,31547)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10429,.truncation 4⟩, ⟨19707,.truncation 2⟩, ⟨20991,.fallback⟩, ⟨28661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15230,.truncation 3⟩, ⟨24184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18529,.truncation 2⟩, ⟨19707,.neighbor⟩, ⟨20507,.truncation 2⟩, ⟨20990,.fallback⟩, ⟨29461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14726,.truncation 3⟩, ⟨15230,.neighbor⟩, ⟨15716,.truncation 3⟩, ⟨23801,.truncation 1⟩, ⟨24184,.neighbor⟩, ⟨24984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18529,.truncation 2⟩, ⟨20507,.neighbor⟩, ⟨20992,.truncation 2⟩, ⟨30261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23801,.truncation 1⟩, ⟨24984,.neighbor⟩, ⟨25784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23801,.truncation 1⟩, ⟨25784,.neighbor⟩, ⟨26265,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19707,20991)]
  | 1, true => [(20507,20990)]
  | _, _ => []

end Stage1831

namespace Stage1832

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31061,31545)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10413,.truncation 4⟩, ⟨19695,.truncation 2⟩, ⟨20983,.fallback⟩, ⟨28657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15214,.truncation 3⟩, ⟨24176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18517,.truncation 2⟩, ⟨19695,.neighbor⟩, ⟨20495,.truncation 2⟩, ⟨20982,.fallback⟩, ⟨29457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14711,.truncation 3⟩, ⟨14721,.neighbor⟩, ⟨14722,.truncation 3⟩, ⟨14725,.neighbor⟩, ⟨14726,.truncation 3⟩, ⟨15214,.neighbor⟩, ⟨15702,.truncation 3⟩, ⟨23793,.truncation 1⟩, ⟨24176,.neighbor⟩, ⟨24976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18517,.truncation 2⟩, ⟨20495,.neighbor⟩, ⟨20983,.truncation 2⟩, ⟨30257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23793,.truncation 1⟩, ⟨24976,.neighbor⟩, ⟨25776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23793,.truncation 1⟩, ⟨25776,.neighbor⟩, ⟨26261,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19695,20983)]
  | 1, true => [(20495,20982)]
  | _, _ => []

end Stage1832

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1831.overrides,Stage1831.pieces⟩,Stage1831.quadraticRuns⟩,Stage1831.fullRuns⟩, ⟨⟨⟨Stage1832.overrides,Stage1832.pieces⟩,Stage1832.quadraticRuns⟩,Stage1832.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1832.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5277 (ordinaryHeadBands% 5277,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1830 Rebate800OrdinaryScanReads1828To1830.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1830<headSlot k) (high : headSlot k≤1832) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1831 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1832 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1831=5277 by decide +kernel] at lower
  rw [show firstHeadScore 1832=5281 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5277≤k := lower.trans starts
  have beforeEnd : k<5289 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1830 1832
    Rebate800OrdinaryScanReads1828To1830.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1830To1832

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1800To1832

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1800 1832 Rebate800OrdinaryBoundary1800.packed Rebate800OrdinaryBoundary1832.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1800To1802.block).append Rebate800OrdinaryScanReads1802To1804.block).append Rebate800OrdinaryScanReads1804To1806.block).append Rebate800OrdinaryScanReads1806To1808.block).append Rebate800OrdinaryScanReads1808To1810.block).append Rebate800OrdinaryScanReads1810To1812.block).append Rebate800OrdinaryScanReads1812To1814.block).append Rebate800OrdinaryScanReads1814To1816.block).append Rebate800OrdinaryScanReads1816To1818.block).append Rebate800OrdinaryScanReads1818To1820.block).append Rebate800OrdinaryScanReads1820To1822.block).append Rebate800OrdinaryScanReads1822To1824.block).append Rebate800OrdinaryScanReads1824To1826.block).append Rebate800OrdinaryScanReads1826To1828.block).append Rebate800OrdinaryScanReads1828To1830.block).append Rebate800OrdinaryScanReads1830To1832.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1800To1832
