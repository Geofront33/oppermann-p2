import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary294
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary326

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads294To296

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage295

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25050,.truncation 4⟩, ⟨28859,.truncation 2⟩, ⟨32043,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26965,.truncation 3⟩, ⟨30754,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25046,.truncation 4⟩, ⟨28635,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32843,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26784,.truncation 3⟩, ⟨26965,.neighbor⟩, ⟨30529,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25041,.truncation 4⟩, ⟨28635,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33643,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26784,.truncation 3⟩, ⟨26965,.neighbor⟩, ⟨30529,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25037,.truncation 4⟩, ⟨28635,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26781,.truncation 3⟩, ⟨26782,.neighbor⟩, ⟨26783,.truncation 3⟩, ⟨26965,.neighbor⟩, ⟨30529,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage295

namespace Stage296

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25049,.truncation 4⟩, ⟨28857,.truncation 2⟩, ⟨32042,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26961,.truncation 3⟩, ⟨30753,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25045,.truncation 4⟩, ⟨28632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26779,.truncation 3⟩, ⟨26961,.neighbor⟩, ⟨30527,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25041,.truncation 4⟩, ⟨28632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33642,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26779,.truncation 3⟩, ⟨26961,.neighbor⟩, ⟨30527,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25037,.truncation 4⟩, ⟨28632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26772,.truncation 3⟩, ⟨26773,.neighbor⟩, ⟨26775,.truncation 3⟩, ⟨26961,.neighbor⟩, ⟨30527,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage296

private def plans : List Plan := [⟨Stage295.overrides,Stage295.pieces⟩, ⟨Stage296.overrides,Stage296.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 296 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1895 (ordinaryHeadBands% 1895,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 294 Rebate800OrdinaryBoundary294.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 294<headSlot k) (high : headSlot k≤296) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 295 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 296 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 295=1895 by decide +kernel] at lower
  rw [show firstHeadScore 296=1896 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1895≤k := lower.trans starts
  have beforeEnd : k<1904 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 294 296
    Rebate800OrdinaryBoundary294.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads294To296

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads296To298

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage297

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25024,.truncation 4⟩, ⟨28855,.truncation 2⟩, ⟨32041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26958,.truncation 3⟩, ⟨30752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25016,.truncation 4⟩, ⟨28629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26772,.truncation 3⟩, ⟨26958,.neighbor⟩, ⟨30525,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25008,.truncation 4⟩, ⟨28629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26769,.truncation 3⟩, ⟨26770,.neighbor⟩, ⟨26772,.truncation 3⟩, ⟨26958,.neighbor⟩, ⟨30525,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25000,.truncation 4⟩, ⟨28629,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26768,.truncation 3⟩, ⟨26958,.neighbor⟩, ⟨30525,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage297

namespace Stage298

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24996,.truncation 4⟩, ⟨28853,.truncation 2⟩, ⟨32040,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26955,.truncation 3⟩, ⟨30751,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24983,.truncation 4⟩, ⟨28626,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32840,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26769,.truncation 3⟩, ⟨26955,.neighbor⟩, ⟨30523,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24971,.truncation 4⟩, ⟨28626,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33640,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26768,.truncation 3⟩, ⟨26955,.neighbor⟩, ⟨30523,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24958,.truncation 4⟩, ⟨28626,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26768,.truncation 3⟩, ⟨26955,.neighbor⟩, ⟨30523,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage298

private def plans : List Plan := [⟨Stage297.overrides,Stage297.pieces⟩, ⟨Stage298.overrides,Stage298.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 298 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1897 (ordinaryHeadBands% 1897,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 296 Rebate800OrdinaryScanReads294To296.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 296<headSlot k) (high : headSlot k≤298) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 297 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 298 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 297=1897 by decide +kernel] at lower
  rw [show firstHeadScore 298=1898 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1897≤k := lower.trans starts
  have beforeEnd : k<1906 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 296 298
    Rebate800OrdinaryScanReads294To296.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads296To298

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads298To300

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage299

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25027,.truncation 4⟩, ⟨28851,.truncation 2⟩, ⟨32039,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26952,.truncation 3⟩, ⟨30749,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25022,.truncation 4⟩, ⟨28623,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32839,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26764,.truncation 3⟩, ⟨26952,.neighbor⟩, ⟨30521,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25016,.truncation 4⟩, ⟨28623,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33639,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26764,.truncation 3⟩, ⟨26952,.neighbor⟩, ⟨30521,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25011,.truncation 4⟩, ⟨28623,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26761,.truncation 3⟩, ⟨26952,.neighbor⟩, ⟨30521,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage299

namespace Stage300

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25017,.truncation 4⟩, ⟨28848,.truncation 2⟩, ⟨32038,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26948,.truncation 3⟩, ⟨30748,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25010,.truncation 4⟩, ⟨28620,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26761,.truncation 3⟩, ⟨26948,.neighbor⟩, ⟨30519,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25003,.truncation 4⟩, ⟨28620,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33638,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26761,.truncation 3⟩, ⟨26948,.neighbor⟩, ⟨30519,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24996,.truncation 4⟩, ⟨28620,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26761,.truncation 3⟩, ⟨26948,.neighbor⟩, ⟨30519,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage300

private def plans : List Plan := [⟨Stage299.overrides,Stage299.pieces⟩, ⟨Stage300.overrides,Stage300.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 300 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1899 (ordinaryHeadBands% 1899,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 298 Rebate800OrdinaryScanReads296To298.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 298<headSlot k) (high : headSlot k≤300) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 299 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 300 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 299=1899 by decide +kernel] at lower
  rw [show firstHeadScore 300=1900 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1899≤k := lower.trans starts
  have beforeEnd : k<1908 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 298 300
    Rebate800OrdinaryScanReads296To298.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads298To300

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads300To302

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage301

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24962,.truncation 4⟩, ⟨28846,.truncation 2⟩, ⟨32037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26945,.truncation 3⟩, ⟨30747,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24945,.truncation 4⟩, ⟨28617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26761,.truncation 3⟩, ⟨26945,.neighbor⟩, ⟨30518,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24928,.truncation 4⟩, ⟨28617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26761,.truncation 3⟩, ⟨26945,.neighbor⟩, ⟨30518,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24912,.truncation 4⟩, ⟨28617,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26760,.truncation 3⟩, ⟨26945,.neighbor⟩, ⟨30518,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage301

namespace Stage302

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25008,.truncation 4⟩, ⟨28844,.truncation 2⟩, ⟨32036,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26942,.truncation 3⟩, ⟨30746,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25001,.truncation 4⟩, ⟨28615,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32836,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26760,.truncation 3⟩, ⟨26942,.neighbor⟩, ⟨30516,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24994,.truncation 4⟩, ⟨28615,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33636,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26760,.truncation 3⟩, ⟨26942,.neighbor⟩, ⟨30516,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24987,.truncation 4⟩, ⟨28615,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26756,.truncation 3⟩, ⟨26757,.neighbor⟩, ⟨26758,.truncation 3⟩, ⟨26942,.neighbor⟩, ⟨30516,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage302

private def plans : List Plan := [⟨Stage301.overrides,Stage301.pieces⟩, ⟨Stage302.overrides,Stage302.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 302 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1901 (ordinaryHeadBands% 1901,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 300 Rebate800OrdinaryScanReads298To300.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 300<headSlot k) (high : headSlot k≤302) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 301 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 302 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 301=1901 by decide +kernel] at lower
  rw [show firstHeadScore 302=1902 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1901≤k := lower.trans starts
  have beforeEnd : k<1910 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 300 302
    Rebate800OrdinaryScanReads298To300.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads300To302

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads302To304

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage303

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24995,.truncation 4⟩, ⟨28842,.truncation 2⟩, ⟨32035,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26939,.truncation 3⟩, ⟨30745,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24986,.truncation 4⟩, ⟨28612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32835,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26756,.truncation 3⟩, ⟨26939,.neighbor⟩, ⟨30514,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24977,.truncation 4⟩, ⟨28612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33635,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26756,.truncation 3⟩, ⟨26939,.neighbor⟩, ⟨30514,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24968,.truncation 4⟩, ⟨28612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26753,.truncation 3⟩, ⟨26939,.neighbor⟩, ⟨30514,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage303

namespace Stage304

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24916,.truncation 4⟩, ⟨28840,.truncation 2⟩, ⟨32034,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26936,.truncation 3⟩, ⟨30744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24893,.truncation 4⟩, ⟨28609,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26753,.truncation 3⟩, ⟨26755,.neighbor⟩, ⟨26756,.truncation 3⟩, ⟨26936,.neighbor⟩, ⟨30512,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24869,.truncation 4⟩, ⟨28609,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33634,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26753,.truncation 3⟩, ⟨26755,.neighbor⟩, ⟨26756,.truncation 3⟩, ⟨26936,.neighbor⟩, ⟨30512,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24846,.truncation 4⟩, ⟨28609,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26752,.truncation 3⟩, ⟨26936,.neighbor⟩, ⟨30512,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage304

private def plans : List Plan := [⟨Stage303.overrides,Stage303.pieces⟩, ⟨Stage304.overrides,Stage304.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 304 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1903 (ordinaryHeadBands% 1903,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 302 Rebate800OrdinaryScanReads300To302.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 302<headSlot k) (high : headSlot k≤304) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 303 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 304 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 303=1903 by decide +kernel] at lower
  rw [show firstHeadScore 304=1904 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1903≤k := lower.trans starts
  have beforeEnd : k<1912 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 302 304
    Rebate800OrdinaryScanReads300To302.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads302To304

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads304To306

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage305

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25009,.truncation 4⟩, ⟨28838,.truncation 2⟩, ⟨32033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26933,.truncation 3⟩, ⟨30743,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25004,.truncation 4⟩, ⟨28606,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26746,.truncation 3⟩, ⟨26747,.neighbor⟩, ⟨26748,.truncation 3⟩, ⟨26933,.neighbor⟩, ⟨30510,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25000,.truncation 4⟩, ⟨28606,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26746,.truncation 3⟩, ⟨26747,.neighbor⟩, ⟨26748,.truncation 3⟩, ⟨26933,.neighbor⟩, ⟨30510,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24996,.truncation 4⟩, ⟨28606,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26742,.truncation 3⟩, ⟨26743,.neighbor⟩, ⟨26745,.truncation 3⟩, ⟨26933,.neighbor⟩, ⟨30510,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage305

namespace Stage306

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24970,.truncation 4⟩, ⟨28836,.truncation 2⟩, ⟨32032,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26930,.truncation 3⟩, ⟨30742,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24958,.truncation 4⟩, ⟨28603,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32832,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26742,.truncation 3⟩, ⟨26743,.neighbor⟩, ⟨26745,.truncation 3⟩, ⟨26930,.neighbor⟩, ⟨30508,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24947,.truncation 4⟩, ⟨28603,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33632,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26742,.truncation 3⟩, ⟨26743,.neighbor⟩, ⟨26745,.truncation 3⟩, ⟨26930,.neighbor⟩, ⟨30508,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24936,.truncation 4⟩, ⟨28603,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26741,.truncation 3⟩, ⟨26930,.neighbor⟩, ⟨30508,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage306

private def plans : List Plan := [⟨Stage305.overrides,Stage305.pieces⟩, ⟨Stage306.overrides,Stage306.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 306 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1905 (ordinaryHeadBands% 1905,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 304 Rebate800OrdinaryScanReads302To304.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 304<headSlot k) (high : headSlot k≤306) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 305 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 306 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 305=1905 by decide +kernel] at lower
  rw [show firstHeadScore 306=1906 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1905≤k := lower.trans starts
  have beforeEnd : k<1914 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 304 306
    Rebate800OrdinaryScanReads302To304.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads304To306

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads306To308

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage307

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24976,.truncation 4⟩, ⟨28834,.truncation 2⟩, ⟨32031,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26927,.truncation 3⟩, ⟨30741,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24967,.truncation 4⟩, ⟨28600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32831,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26741,.truncation 3⟩, ⟨26927,.neighbor⟩, ⟨30507,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24957,.truncation 4⟩, ⟨28600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33631,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26741,.truncation 3⟩, ⟨26927,.neighbor⟩, ⟨30507,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24947,.truncation 4⟩, ⟨28600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26741,.truncation 3⟩, ⟨26927,.neighbor⟩, ⟨30507,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage307

namespace Stage308

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24971,.truncation 4⟩, ⟨28832,.truncation 2⟩, ⟨32030,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26924,.truncation 3⟩, ⟨30739,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24962,.truncation 4⟩, ⟨28598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26741,.truncation 3⟩, ⟨26924,.neighbor⟩, ⟨30505,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24952,.truncation 4⟩, ⟨28598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33630,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26741,.truncation 3⟩, ⟨26924,.neighbor⟩, ⟨30505,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24942,.truncation 4⟩, ⟨28598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26737,.truncation 3⟩, ⟨26924,.neighbor⟩, ⟨30505,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage308

private def plans : List Plan := [⟨Stage307.overrides,Stage307.pieces⟩, ⟨Stage308.overrides,Stage308.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 308 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1907 (ordinaryHeadBands% 1907,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 306 Rebate800OrdinaryScanReads304To306.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 306<headSlot k) (high : headSlot k≤308) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 307 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 308 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 307=1907 by decide +kernel] at lower
  rw [show firstHeadScore 308=1908 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1907≤k := lower.trans starts
  have beforeEnd : k<1916 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 306 308
    Rebate800OrdinaryScanReads304To306.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads306To308

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads308To310

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage309

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24987,.truncation 4⟩, ⟨28829,.truncation 2⟩, ⟨32029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26921,.truncation 3⟩, ⟨30738,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24981,.truncation 4⟩, ⟨28595,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26737,.truncation 3⟩, ⟨26921,.neighbor⟩, ⟨30503,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24976,.truncation 4⟩, ⟨28595,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26737,.truncation 3⟩, ⟨26921,.neighbor⟩, ⟨30503,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24970,.truncation 4⟩, ⟨28595,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26736,.truncation 3⟩, ⟨26921,.neighbor⟩, ⟨30503,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage309

namespace Stage310

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24949,.truncation 4⟩, ⟨28827,.truncation 2⟩, ⟨32028,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26918,.truncation 3⟩, ⟨30737,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24937,.truncation 4⟩, ⟨28592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32828,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26736,.truncation 3⟩, ⟨26918,.neighbor⟩, ⟨30501,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24925,.truncation 4⟩, ⟨28592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33628,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26736,.truncation 3⟩, ⟨26918,.neighbor⟩, ⟨30501,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24913,.truncation 4⟩, ⟨28592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26733,.truncation 3⟩, ⟨26918,.neighbor⟩, ⟨30501,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage310

private def plans : List Plan := [⟨Stage309.overrides,Stage309.pieces⟩, ⟨Stage310.overrides,Stage310.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 310 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1909 (ordinaryHeadBands% 1909,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 308 Rebate800OrdinaryScanReads306To308.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 308<headSlot k) (high : headSlot k≤310) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 309 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 310 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 309=1909 by decide +kernel] at lower
  rw [show firstHeadScore 310=1910 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1909≤k := lower.trans starts
  have beforeEnd : k<1918 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 308 310
    Rebate800OrdinaryScanReads306To308.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads308To310

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads310To312

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage311

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24977,.truncation 4⟩, ⟨28825,.truncation 2⟩, ⟨32027,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26914,.truncation 3⟩, ⟨30736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24972,.truncation 4⟩, ⟨28589,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32827,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26728,.truncation 3⟩, ⟨26729,.neighbor⟩, ⟨26732,.truncation 3⟩, ⟨26914,.neighbor⟩, ⟨30499,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24966,.truncation 4⟩, ⟨28589,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33627,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26728,.truncation 3⟩, ⟨26729,.neighbor⟩, ⟨26732,.truncation 3⟩, ⟨26914,.neighbor⟩, ⟨30499,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24960,.truncation 4⟩, ⟨28589,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26725,.truncation 3⟩, ⟨26914,.neighbor⟩, ⟨30499,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage311

namespace Stage312

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24973,.truncation 4⟩, ⟨28823,.truncation 2⟩, ⟨32026,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26911,.truncation 3⟩, ⟨30735,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24967,.truncation 4⟩, ⟨28586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26725,.truncation 3⟩, ⟨26911,.neighbor⟩, ⟨30497,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24961,.truncation 4⟩, ⟨28586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33626,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26725,.truncation 3⟩, ⟨26911,.neighbor⟩, ⟨30497,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24956,.truncation 4⟩, ⟨28586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26723,.truncation 3⟩, ⟨26911,.neighbor⟩, ⟨30497,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage312

private def plans : List Plan := [⟨Stage311.overrides,Stage311.pieces⟩, ⟨Stage312.overrides,Stage312.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 312 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1911 (ordinaryHeadBands% 1911,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 310 Rebate800OrdinaryScanReads308To310.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 310<headSlot k) (high : headSlot k≤312) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 311 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 312 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 311=1911 by decide +kernel] at lower
  rw [show firstHeadScore 312=1912 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1911≤k := lower.trans starts
  have beforeEnd : k<1920 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 310 312
    Rebate800OrdinaryScanReads308To310.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads310To312

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads312To314

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage313

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24955,.truncation 4⟩, ⟨28821,.truncation 2⟩, ⟨32025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26908,.truncation 3⟩, ⟨30733,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24947,.truncation 4⟩, ⟨28583,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26722,.truncation 3⟩, ⟨26908,.neighbor⟩, ⟨30495,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24938,.truncation 4⟩, ⟨28583,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26721,.truncation 3⟩, ⟨26908,.neighbor⟩, ⟨30495,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24930,.truncation 4⟩, ⟨28583,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26718,.truncation 3⟩, ⟨26908,.neighbor⟩, ⟨30495,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage313

namespace Stage314

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24912,.truncation 4⟩, ⟨28819,.truncation 2⟩, ⟨32024,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26905,.truncation 3⟩, ⟨30733,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24896,.truncation 4⟩, ⟨28580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32824,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26718,.truncation 3⟩, ⟨26719,.neighbor⟩, ⟨26721,.truncation 3⟩, ⟨26905,.neighbor⟩, ⟨30493,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24880,.truncation 4⟩, ⟨28580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33624,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26718,.truncation 3⟩, ⟨26719,.neighbor⟩, ⟨26720,.truncation 3⟩, ⟨26905,.neighbor⟩, ⟨30493,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24864,.truncation 4⟩, ⟨28580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26715,.truncation 3⟩, ⟨26716,.neighbor⟩, ⟨26717,.truncation 3⟩, ⟨26905,.neighbor⟩, ⟨30493,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage314

private def plans : List Plan := [⟨Stage313.overrides,Stage313.pieces⟩, ⟨Stage314.overrides,Stage314.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 314 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1913 (ordinaryHeadBands% 1913,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 312 Rebate800OrdinaryScanReads310To312.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 312<headSlot k) (high : headSlot k≤314) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 313 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 314 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 313=1913 by decide +kernel] at lower
  rw [show firstHeadScore 314=1914 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1913≤k := lower.trans starts
  have beforeEnd : k<1922 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 312 314
    Rebate800OrdinaryScanReads310To312.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads312To314

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads314To316

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage315

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24953,.truncation 4⟩, ⟨28817,.truncation 2⟩, ⟨32023,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26902,.truncation 3⟩, ⟨30731,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24946,.truncation 4⟩, ⟨28577,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32823,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26713,.truncation 3⟩, ⟨26902,.neighbor⟩, ⟨30491,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24939,.truncation 4⟩, ⟨28577,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33623,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26713,.truncation 3⟩, ⟨26902,.neighbor⟩, ⟨30491,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24932,.truncation 4⟩, ⟨28577,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26713,.truncation 3⟩, ⟨26902,.neighbor⟩, ⟨30491,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage315

namespace Stage316

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24918,.truncation 4⟩, ⟨28815,.truncation 2⟩, ⟨32022,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26899,.truncation 3⟩, ⟨30730,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24905,.truncation 4⟩, ⟨28575,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26713,.truncation 3⟩, ⟨26899,.neighbor⟩, ⟨30490,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24891,.truncation 4⟩, ⟨28575,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33622,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26713,.truncation 3⟩, ⟨26899,.neighbor⟩, ⟨30490,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24878,.truncation 4⟩, ⟨28575,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26709,.truncation 3⟩, ⟨26710,.neighbor⟩, ⟨26711,.truncation 3⟩, ⟨26899,.neighbor⟩, ⟨30490,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage316

private def plans : List Plan := [⟨Stage315.overrides,Stage315.pieces⟩, ⟨Stage316.overrides,Stage316.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 316 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1915 (ordinaryHeadBands% 1915,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 314 Rebate800OrdinaryScanReads312To314.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 314<headSlot k) (high : headSlot k≤316) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 315 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 316 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 315=1915 by decide +kernel] at lower
  rw [show firstHeadScore 316=1916 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1915≤k := lower.trans starts
  have beforeEnd : k<1924 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 314 316
    Rebate800OrdinaryScanReads312To314.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads314To316

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads316To318

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage317

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24950,.truncation 4⟩, ⟨28812,.truncation 2⟩, ⟨32021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26896,.truncation 3⟩, ⟨30729,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24944,.truncation 4⟩, ⟨28572,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26709,.truncation 3⟩, ⟨26896,.neighbor⟩, ⟨30488,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24937,.truncation 4⟩, ⟨28572,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26706,.truncation 3⟩, ⟨26707,.neighbor⟩, ⟨26709,.truncation 3⟩, ⟨26896,.neighbor⟩, ⟨30488,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24931,.truncation 4⟩, ⟨28572,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26702,.truncation 3⟩, ⟨26896,.neighbor⟩, ⟨30488,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage317

namespace Stage318

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24957,.truncation 4⟩, ⟨28810,.truncation 2⟩, ⟨32020,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26892,.truncation 3⟩, ⟨30728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24953,.truncation 4⟩, ⟨28569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32820,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26702,.truncation 3⟩, ⟨26892,.neighbor⟩, ⟨30485,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24949,.truncation 4⟩, ⟨28569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33620,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26702,.truncation 3⟩, ⟨26892,.neighbor⟩, ⟨30485,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24945,.truncation 4⟩, ⟨28569,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26698,.truncation 3⟩, ⟨26701,.neighbor⟩, ⟨26702,.truncation 3⟩, ⟨26892,.neighbor⟩, ⟨30485,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage318

private def plans : List Plan := [⟨Stage317.overrides,Stage317.pieces⟩, ⟨Stage318.overrides,Stage318.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 318 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1917 (ordinaryHeadBands% 1917,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 316 Rebate800OrdinaryScanReads314To316.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 316<headSlot k) (high : headSlot k≤318) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 317 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 318 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 317=1917 by decide +kernel] at lower
  rw [show firstHeadScore 318=1918 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1917≤k := lower.trans starts
  have beforeEnd : k<1926 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 316 318
    Rebate800OrdinaryScanReads314To316.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads316To318

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads318To320

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage319

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24945,.truncation 4⟩, ⟨28808,.truncation 2⟩, ⟨32019,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26889,.truncation 3⟩, ⟨30726,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24939,.truncation 4⟩, ⟨28565,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32819,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26695,.truncation 3⟩, ⟨26890,.neighbor⟩, ⟨30483,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24934,.truncation 4⟩, ⟨28565,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33619,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26695,.truncation 3⟩, ⟨26889,.neighbor⟩, ⟨30483,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24929,.truncation 4⟩, ⟨28565,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26690,.truncation 3⟩, ⟨26890,.neighbor⟩, ⟨30483,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage319

namespace Stage320

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24897,.truncation 4⟩, ⟨28806,.truncation 2⟩, ⟨32018,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26886,.truncation 3⟩, ⟨30725,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24883,.truncation 4⟩, ⟨28562,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26691,.truncation 3⟩, ⟨26692,.neighbor⟩, ⟨26694,.truncation 3⟩, ⟨26886,.neighbor⟩, ⟨30482,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24869,.truncation 4⟩, ⟨28562,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33618,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26691,.truncation 3⟩, ⟨26692,.neighbor⟩, ⟨26694,.truncation 3⟩, ⟨26886,.neighbor⟩, ⟨30482,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24855,.truncation 4⟩, ⟨28562,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26690,.truncation 3⟩, ⟨26886,.neighbor⟩, ⟨30482,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage320

private def plans : List Plan := [⟨Stage319.overrides,Stage319.pieces⟩, ⟨Stage320.overrides,Stage320.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 320 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1919 (ordinaryHeadBands% 1919,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 318 Rebate800OrdinaryScanReads316To318.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 318<headSlot k) (high : headSlot k≤320) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 319 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 320 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 319=1919 by decide +kernel] at lower
  rw [show firstHeadScore 320=1920 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1919≤k := lower.trans starts
  have beforeEnd : k<1928 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 318 320
    Rebate800OrdinaryScanReads316To318.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads318To320

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads320To322

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage321

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24936,.truncation 4⟩, ⟨28803,.truncation 2⟩, ⟨32017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26883,.truncation 3⟩, ⟨30724,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24930,.truncation 4⟩, ⟨28560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26687,.truncation 3⟩, ⟨26883,.neighbor⟩, ⟨30479,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24925,.truncation 4⟩, ⟨28560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26687,.truncation 3⟩, ⟨26883,.neighbor⟩, ⟨30479,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24919,.truncation 4⟩, ⟨28560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26686,.truncation 3⟩, ⟨26883,.neighbor⟩, ⟨30479,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage321

namespace Stage322

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24935,.truncation 4⟩, ⟨28801,.truncation 2⟩, ⟨32016,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26879,.truncation 3⟩, ⟨30723,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24930,.truncation 4⟩, ⟨28556,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32816,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26682,.truncation 3⟩, ⟨26879,.neighbor⟩, ⟨30477,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24925,.truncation 4⟩, ⟨28556,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33616,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26682,.truncation 3⟩, ⟨26879,.neighbor⟩, ⟨30477,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24920,.truncation 4⟩, ⟨28556,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26679,.truncation 3⟩, ⟨26879,.neighbor⟩, ⟨30477,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage322

private def plans : List Plan := [⟨Stage321.overrides,Stage321.pieces⟩, ⟨Stage322.overrides,Stage322.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 322 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1921 (ordinaryHeadBands% 1921,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 320 Rebate800OrdinaryScanReads318To320.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 320<headSlot k) (high : headSlot k≤322) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 321 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 322 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 321=1921 by decide +kernel] at lower
  rw [show firstHeadScore 322=1922 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1921≤k := lower.trans starts
  have beforeEnd : k<1930 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 320 322
    Rebate800OrdinaryScanReads318To320.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads320To322

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads322To324

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage323

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24881,.truncation 4⟩, ⟨28799,.truncation 2⟩, ⟨32015,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26876,.truncation 3⟩, ⟨30722,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24866,.truncation 4⟩, ⟨28553,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32815,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26679,.truncation 3⟩, ⟨26680,.neighbor⟩, ⟨26681,.truncation 3⟩, ⟨26876,.neighbor⟩, ⟨30476,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24852,.truncation 4⟩, ⟨28553,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33615,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26679,.truncation 3⟩, ⟨26680,.neighbor⟩, ⟨26681,.truncation 3⟩, ⟨26876,.neighbor⟩, ⟨30476,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24837,.truncation 4⟩, ⟨28553,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26678,.truncation 3⟩, ⟨26876,.neighbor⟩, ⟨30476,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage323

namespace Stage324

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24922,.truncation 4⟩, ⟨28797,.truncation 2⟩, ⟨32014,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26873,.truncation 3⟩, ⟨30721,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24916,.truncation 4⟩, ⟨28551,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26676,.truncation 3⟩, ⟨26677,.neighbor⟩, ⟨26678,.truncation 3⟩, ⟨26873,.neighbor⟩, ⟨30473,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24910,.truncation 4⟩, ⟨28551,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33614,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26676,.truncation 3⟩, ⟨26677,.neighbor⟩, ⟨26678,.truncation 3⟩, ⟨26873,.neighbor⟩, ⟨30473,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24904,.truncation 4⟩, ⟨28551,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26674,.truncation 3⟩, ⟨26873,.neighbor⟩, ⟨30473,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage324

private def plans : List Plan := [⟨Stage323.overrides,Stage323.pieces⟩, ⟨Stage324.overrides,Stage324.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 324 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1923 (ordinaryHeadBands% 1923,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 322 Rebate800OrdinaryScanReads320To322.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 322<headSlot k) (high : headSlot k≤324) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 323 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 324 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 323=1923 by decide +kernel] at lower
  rw [show firstHeadScore 324=1924 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1923≤k := lower.trans starts
  have beforeEnd : k<1932 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 322 324
    Rebate800OrdinaryScanReads320To322.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads322To324

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads324To326

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage325

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24930,.truncation 4⟩, ⟨28794,.truncation 2⟩, ⟨32013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26870,.truncation 3⟩, ⟨30719,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24927,.truncation 4⟩, ⟨28547,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26666,.truncation 3⟩, ⟨26870,.neighbor⟩, ⟨30471,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24923,.truncation 4⟩, ⟨28547,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26666,.truncation 3⟩, ⟨26870,.neighbor⟩, ⟨30471,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24920,.truncation 4⟩, ⟨28547,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26663,.truncation 3⟩, ⟨26870,.neighbor⟩, ⟨30471,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage325

namespace Stage326

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24900,.truncation 4⟩, ⟨28792,.truncation 2⟩, ⟨32012,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26866,.truncation 3⟩, ⟨30718,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24891,.truncation 4⟩, ⟨28544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32812,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26663,.truncation 3⟩, ⟨26866,.neighbor⟩, ⟨30469,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24883,.truncation 4⟩, ⟨28544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33612,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26663,.truncation 3⟩, ⟨26866,.neighbor⟩, ⟨30469,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24874,.truncation 4⟩, ⟨28544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26656,.truncation 3⟩, ⟨26866,.neighbor⟩, ⟨30469,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage326

private def plans : List Plan := [⟨Stage325.overrides,Stage325.pieces⟩, ⟨Stage326.overrides,Stage326.pieces⟩]

def packed := Rebate800OrdinaryBoundary326.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1925 (ordinaryHeadBands% 1925,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 324 Rebate800OrdinaryScanReads322To324.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 324<headSlot k) (high : headSlot k≤326) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 325 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 326 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 325=1925 by decide +kernel] at lower
  rw [show firstHeadScore 326=1926 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1925≤k := lower.trans starts
  have beforeEnd : k<1934 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 324 326
    Rebate800OrdinaryScanReads322To324.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads324To326

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch294To326

theorem certified : Rebate800StageReads.CertifiedBlock 25000 294 326 Rebate800OrdinaryBoundary294.packed Rebate800OrdinaryBoundary326.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads294To296.block).append Rebate800OrdinaryScanReads296To298.block).append Rebate800OrdinaryScanReads298To300.block).append Rebate800OrdinaryScanReads300To302.block).append Rebate800OrdinaryScanReads302To304.block).append Rebate800OrdinaryScanReads304To306.block).append Rebate800OrdinaryScanReads306To308.block).append Rebate800OrdinaryScanReads308To310.block).append Rebate800OrdinaryScanReads310To312.block).append Rebate800OrdinaryScanReads312To314.block).append Rebate800OrdinaryScanReads314To316.block).append Rebate800OrdinaryScanReads316To318.block).append Rebate800OrdinaryScanReads318To320.block).append Rebate800OrdinaryScanReads320To322.block).append Rebate800OrdinaryScanReads322To324.block).append Rebate800OrdinaryScanReads324To326.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch294To326
