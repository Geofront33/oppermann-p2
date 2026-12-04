import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1672
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1704

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1672To1674

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1673

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31697,31773)]
  | 5 => [(31697,31768)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13190,.truncation 4⟩, ⟨21603,.truncation 2⟩, ⟨22483,.fallback⟩, ⟨29293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17758,.truncation 3⟩, ⟨25448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13188,.truncation 4⟩, ⟨20424,.truncation 2⟩, ⟨21603,.neighbor⟩, ⟨22403,.truncation 2⟩, ⟨22483,.fallback⟩, ⟨30093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16628,.truncation 3⟩, ⟨17758,.neighbor⟩, ⟨17838,.truncation 3⟩, ⟨25065,.truncation 1⟩, ⟨25448,.neighbor⟩, ⟨26248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20424,.truncation 2⟩, ⟨22403,.neighbor⟩, ⟨22483,.truncation 2⟩, ⟨30893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16581,.truncation 3⟩, ⟨17838,.neighbor⟩, ⟨25065,.truncation 1⟩, ⟨26248,.neighbor⟩, ⟨27048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25065,.truncation 1⟩, ⟨27048,.neighbor⟩, ⟨27127,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21603,22483)]
  | 1, true => [(22403,22483)]
  | _, _ => []

end Stage1673

namespace Stage1674

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31693,31773)]
  | 5 => [(31693,31768)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13173,.truncation 4⟩, ⟨21591,.truncation 2⟩, ⟨22473,.fallback⟩, ⟨29289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17742,.truncation 3⟩, ⟨25440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13172,.truncation 4⟩, ⟨20412,.truncation 2⟩, ⟨21591,.neighbor⟩, ⟨22391,.truncation 2⟩, ⟨22472,.fallback⟩, ⟨30089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16613,.truncation 3⟩, ⟨17742,.neighbor⟩, ⟨17826,.truncation 3⟩, ⟨25057,.truncation 1⟩, ⟨25440,.neighbor⟩, ⟨26240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20412,.truncation 2⟩, ⟨22391,.neighbor⟩, ⟨22474,.truncation 2⟩, ⟨30889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16565,.truncation 3⟩, ⟨17826,.neighbor⟩, ⟨25057,.truncation 1⟩, ⟨26240,.neighbor⟩, ⟨27040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25057,.truncation 1⟩, ⟨27040,.neighbor⟩, ⟨27120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21591,22473)]
  | 1, true => [(22391,22472)]
  | _, _ => []

end Stage1674

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1673.overrides,Stage1673.pieces⟩,Stage1673.quadraticRuns⟩,Stage1673.fullRuns⟩, ⟨⟨⟨Stage1674.overrides,Stage1674.pieces⟩,Stage1674.quadraticRuns⟩,Stage1674.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1674 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4645 (ordinaryHeadBands% 4645,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1672 Rebate800OrdinaryBoundary1672.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1672<headSlot k) (high : headSlot k≤1674) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1673 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1674 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1673=4645 by decide +kernel] at lower
  rw [show firstHeadScore 1674=4649 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4645≤k := lower.trans starts
  have beforeEnd : k<4657 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1672 1674
    Rebate800OrdinaryBoundary1672.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1672To1674

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1674To1676

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1675

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31689,31773)]
  | 5 => [(31689,31765)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13153,.truncation 4⟩, ⟨21579,.truncation 2⟩, ⟨22465,.fallback⟩, ⟨29285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17726,.truncation 3⟩, ⟨25432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13153,.truncation 4⟩, ⟨20400,.truncation 2⟩, ⟨21579,.neighbor⟩, ⟨22379,.truncation 2⟩, ⟨22464,.fallback⟩, ⟨30085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16596,.truncation 3⟩, ⟨17726,.neighbor⟩, ⟨17814,.truncation 3⟩, ⟨25049,.truncation 1⟩, ⟨25432,.neighbor⟩, ⟨26232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20400,.truncation 2⟩, ⟨22379,.neighbor⟩, ⟨22465,.truncation 2⟩, ⟨30885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16550,.truncation 3⟩, ⟨16551,.neighbor⟩, ⟨16553,.truncation 3⟩, ⟨16554,.neighbor⟩, ⟨16555,.truncation 3⟩, ⟨17814,.neighbor⟩, ⟨25049,.truncation 1⟩, ⟨26232,.neighbor⟩, ⟨27032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25049,.truncation 1⟩, ⟨27032,.neighbor⟩, ⟨27114,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21579,22465)]
  | 1, true => [(22379,22464)]
  | _, _ => []

end Stage1675

namespace Stage1676

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31685,31769)]
  | 5 => [(31685,31763)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13137,.truncation 4⟩, ⟨21567,.truncation 2⟩, ⟨22455,.fallback⟩, ⟨29281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17710,.truncation 3⟩, ⟨25424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13135,.truncation 4⟩, ⟨20388,.truncation 2⟩, ⟨21567,.neighbor⟩, ⟨22367,.truncation 2⟩, ⟨22455,.fallback⟩, ⟨30081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16581,.truncation 3⟩, ⟨17710,.neighbor⟩, ⟨17798,.truncation 3⟩, ⟨25041,.truncation 1⟩, ⟨25424,.neighbor⟩, ⟨26224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20388,.truncation 2⟩, ⟨22367,.neighbor⟩, ⟨22455,.truncation 2⟩, ⟨30881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16544,.truncation 3⟩, ⟨16545,.neighbor⟩, ⟨16546,.truncation 3⟩, ⟨17798,.neighbor⟩, ⟨25041,.truncation 1⟩, ⟨26224,.neighbor⟩, ⟨27024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25041,.truncation 1⟩, ⟨27024,.neighbor⟩, ⟨27110,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21567,22455)]
  | 1, true => [(22367,22455)]
  | _, _ => []

end Stage1676

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1675.overrides,Stage1675.pieces⟩,Stage1675.quadraticRuns⟩,Stage1675.fullRuns⟩, ⟨⟨⟨Stage1676.overrides,Stage1676.pieces⟩,Stage1676.quadraticRuns⟩,Stage1676.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1676 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4653 (ordinaryHeadBands% 4653,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1674 Rebate800OrdinaryScanReads1672To1674.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1674<headSlot k) (high : headSlot k≤1676) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1675 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1676 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1675=4653 by decide +kernel] at lower
  rw [show firstHeadScore 1676=4657 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4653≤k := lower.trans starts
  have beforeEnd : k<4665 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1674 1676
    Rebate800OrdinaryScanReads1672To1674.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1674To1676

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1676To1678

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1677

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31681,31768)]
  | 5 => [(31681,31763)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13121,.truncation 4⟩, ⟨21555,.truncation 2⟩, ⟨22444,.fallback⟩, ⟨29277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17694,.truncation 3⟩, ⟨25416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13119,.truncation 4⟩, ⟨20376,.truncation 2⟩, ⟨21555,.neighbor⟩, ⟨22355,.truncation 2⟩, ⟨22444,.fallback⟩, ⟨30077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16566,.truncation 3⟩, ⟨16567,.neighbor⟩, ⟨16570,.truncation 3⟩, ⟨16574,.neighbor⟩, ⟨16575,.truncation 3⟩, ⟨17694,.neighbor⟩, ⟨17785,.truncation 3⟩, ⟨25033,.truncation 1⟩, ⟨25416,.neighbor⟩, ⟨26216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20376,.truncation 2⟩, ⟨22355,.neighbor⟩, ⟨22445,.truncation 2⟩, ⟨30877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16521,.truncation 3⟩, ⟨16522,.neighbor⟩, ⟨16532,.truncation 3⟩, ⟨17785,.neighbor⟩, ⟨25033,.truncation 1⟩, ⟨26216,.neighbor⟩, ⟨27016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25033,.truncation 1⟩, ⟨27016,.neighbor⟩, ⟨27104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21555,22444)]
  | 1, true => [(22355,22444)]
  | _, _ => []

end Stage1677

namespace Stage1678

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31677,31768)]
  | 5 => [(31677,31761)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13101,.truncation 4⟩, ⟨21543,.truncation 2⟩, ⟨22436,.fallback⟩, ⟨29273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17678,.truncation 3⟩, ⟨25408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13101,.truncation 4⟩, ⟨20364,.truncation 2⟩, ⟨21543,.neighbor⟩, ⟨22343,.truncation 2⟩, ⟨22435,.fallback⟩, ⟨30073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16558,.truncation 3⟩, ⟨16559,.neighbor⟩, ⟨16564,.truncation 3⟩, ⟨17678,.neighbor⟩, ⟨17773,.truncation 3⟩, ⟨25025,.truncation 1⟩, ⟨25408,.neighbor⟩, ⟨26208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20364,.truncation 2⟩, ⟨22343,.neighbor⟩, ⟨22436,.truncation 2⟩, ⟨30873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16517,.truncation 3⟩, ⟨17773,.neighbor⟩, ⟨25025,.truncation 1⟩, ⟨26208,.neighbor⟩, ⟨27008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25025,.truncation 1⟩, ⟨27008,.neighbor⟩, ⟨27097,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21543,22436)]
  | 1, true => [(22343,22435)]
  | _, _ => []

end Stage1678

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1677.overrides,Stage1677.pieces⟩,Stage1677.quadraticRuns⟩,Stage1677.fullRuns⟩, ⟨⟨⟨Stage1678.overrides,Stage1678.pieces⟩,Stage1678.quadraticRuns⟩,Stage1678.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1678 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4661 (ordinaryHeadBands% 4661,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1676 Rebate800OrdinaryScanReads1674To1676.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1676<headSlot k) (high : headSlot k≤1678) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1677 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1678 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1677=4661 by decide +kernel] at lower
  rw [show firstHeadScore 1678=4665 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4661≤k := lower.trans starts
  have beforeEnd : k<4673 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1676 1678
    Rebate800OrdinaryScanReads1674To1676.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1676To1678

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1678To1680

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1679

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31673,31765)]
  | 5 => [(31673,31758)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13084,.truncation 4⟩, ⟨21531,.truncation 2⟩, ⟨22427,.fallback⟩, ⟨29269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17662,.truncation 3⟩, ⟨25400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13082,.truncation 4⟩, ⟨20352,.truncation 2⟩, ⟨21531,.neighbor⟩, ⟨22331,.truncation 2⟩, ⟨22427,.fallback⟩, ⟨30069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16549,.truncation 3⟩, ⟨17662,.neighbor⟩, ⟨17758,.truncation 3⟩, ⟨25017,.truncation 1⟩, ⟨25400,.neighbor⟩, ⟨26200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20352,.truncation 2⟩, ⟨22331,.neighbor⟩, ⟨22427,.truncation 2⟩, ⟨30869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16501,.truncation 3⟩, ⟨17758,.neighbor⟩, ⟨25017,.truncation 1⟩, ⟨26200,.neighbor⟩, ⟨27000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25017,.truncation 1⟩, ⟨27000,.neighbor⟩, ⟨27093,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21531,22427)]
  | 1, true => [(22331,22427)]
  | _, _ => []

end Stage1679

namespace Stage1680

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31669,31763)]
  | 5 => [(31669,31758)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13068,.truncation 4⟩, ⟨21519,.truncation 2⟩, ⟨22416,.fallback⟩, ⟨29265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17646,.truncation 3⟩, ⟨25392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13066,.truncation 4⟩, ⟨20340,.truncation 2⟩, ⟨21519,.neighbor⟩, ⟨22319,.truncation 2⟩, ⟨22415,.fallback⟩, ⟨30065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16534,.truncation 3⟩, ⟨17646,.neighbor⟩, ⟨17744,.truncation 3⟩, ⟨25009,.truncation 1⟩, ⟨25392,.neighbor⟩, ⟨26192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20340,.truncation 2⟩, ⟨22319,.neighbor⟩, ⟨22416,.truncation 2⟩, ⟨30865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16486,.truncation 3⟩, ⟨17744,.neighbor⟩, ⟨25009,.truncation 1⟩, ⟨26192,.neighbor⟩, ⟨26992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25009,.truncation 1⟩, ⟨26992,.neighbor⟩, ⟨27088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21519,22416)]
  | 1, true => [(22319,22415)]
  | _, _ => []

end Stage1680

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1679.overrides,Stage1679.pieces⟩,Stage1679.quadraticRuns⟩,Stage1679.fullRuns⟩, ⟨⟨⟨Stage1680.overrides,Stage1680.pieces⟩,Stage1680.quadraticRuns⟩,Stage1680.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1680 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4669 (ordinaryHeadBands% 4669,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1678 Rebate800OrdinaryScanReads1676To1678.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1678<headSlot k) (high : headSlot k≤1680) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1679 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1680 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1679=4669 by decide +kernel] at lower
  rw [show firstHeadScore 1680=4673 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4669≤k := lower.trans starts
  have beforeEnd : k<4681 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1678 1680
    Rebate800OrdinaryScanReads1676To1678.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1678To1680

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1680To1682

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1681

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31665,31763)]
  | 5 => [(31665,31757)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13049,.truncation 4⟩, ⟨21507,.truncation 2⟩, ⟨22407,.fallback⟩, ⟨29261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17630,.truncation 3⟩, ⟨25384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13049,.truncation 4⟩, ⟨20328,.truncation 2⟩, ⟨21507,.neighbor⟩, ⟨22307,.truncation 2⟩, ⟨22407,.fallback⟩, ⟨30061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16518,.truncation 3⟩, ⟨17630,.neighbor⟩, ⟨17732,.truncation 3⟩, ⟨25001,.truncation 1⟩, ⟨25384,.neighbor⟩, ⟨26184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20328,.truncation 2⟩, ⟨22307,.neighbor⟩, ⟨22408,.truncation 2⟩, ⟨30861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16481,.truncation 3⟩, ⟨16482,.neighbor⟩, ⟨16484,.truncation 3⟩, ⟨17732,.neighbor⟩, ⟨25001,.truncation 1⟩, ⟨26184,.neighbor⟩, ⟨26984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25001,.truncation 1⟩, ⟨26984,.neighbor⟩, ⟨27081,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21507,22407)]
  | 1, true => [(22307,22407)]
  | _, _ => []

end Stage1681

namespace Stage1682

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31661,31761)]
  | 5 => [(31661,31753)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13031,.truncation 4⟩, ⟨21495,.truncation 2⟩, ⟨22399,.fallback⟩, ⟨29257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17614,.truncation 3⟩, ⟨25376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13029,.truncation 4⟩, ⟨20316,.truncation 2⟩, ⟨21495,.neighbor⟩, ⟨22295,.truncation 2⟩, ⟨22398,.fallback⟩, ⟨30057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16504,.truncation 3⟩, ⟨16505,.neighbor⟩, ⟨16506,.truncation 3⟩, ⟨16507,.neighbor⟩, ⟨16512,.truncation 3⟩, ⟨16513,.neighbor⟩, ⟨16515,.truncation 3⟩, ⟨17614,.neighbor⟩, ⟨17718,.truncation 3⟩, ⟨24993,.truncation 1⟩, ⟨25376,.neighbor⟩, ⟨26176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20316,.truncation 2⟩, ⟨22295,.neighbor⟩, ⟨22399,.truncation 2⟩, ⟨30857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16468,.truncation 3⟩, ⟨17718,.neighbor⟩, ⟨24993,.truncation 1⟩, ⟨26176,.neighbor⟩, ⟨26976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24993,.truncation 1⟩, ⟨26976,.neighbor⟩, ⟨27076,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21495,22399)]
  | 1, true => [(22295,22398)]
  | _, _ => []

end Stage1682

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1681.overrides,Stage1681.pieces⟩,Stage1681.quadraticRuns⟩,Stage1681.fullRuns⟩, ⟨⟨⟨Stage1682.overrides,Stage1682.pieces⟩,Stage1682.quadraticRuns⟩,Stage1682.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1682 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4677 (ordinaryHeadBands% 4677,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1680 Rebate800OrdinaryScanReads1678To1680.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1680<headSlot k) (high : headSlot k≤1682) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1681 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1682 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1681=4677 by decide +kernel] at lower
  rw [show firstHeadScore 1682=4681 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4677≤k := lower.trans starts
  have beforeEnd : k<4689 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1680 1682
    Rebate800OrdinaryScanReads1678To1680.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1680To1682

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1682To1684

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1683

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31657,31758)]
  | 5 => [(31657,31753)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨13015,.truncation 4⟩, ⟨21483,.truncation 2⟩, ⟨22387,.fallback⟩, ⟨29253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17598,.truncation 3⟩, ⟨25368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨13013,.truncation 4⟩, ⟨20304,.truncation 2⟩, ⟨21483,.neighbor⟩, ⟨22283,.truncation 2⟩, ⟨22387,.fallback⟩, ⟨30053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16500,.truncation 3⟩, ⟨17598,.neighbor⟩, ⟨17703,.truncation 3⟩, ⟨24985,.truncation 1⟩, ⟨25368,.neighbor⟩, ⟨26168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20304,.truncation 2⟩, ⟨22283,.neighbor⟩, ⟨22387,.truncation 2⟩, ⟨30853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16453,.truncation 3⟩, ⟨17703,.neighbor⟩, ⟨24985,.truncation 1⟩, ⟨26168,.neighbor⟩, ⟨26968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20304,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24985,.truncation 1⟩, ⟨26968,.neighbor⟩, ⟨27072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21483,22387)]
  | 1, true => [(22283,22387)]
  | _, _ => []

end Stage1683

namespace Stage1684

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31653,31758)]
  | 5 => [(31653,31753)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12997,.truncation 4⟩, ⟨21471,.truncation 2⟩, ⟨22379,.fallback⟩, ⟨29249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17582,.truncation 3⟩, ⟨25360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12997,.truncation 4⟩, ⟨20292,.truncation 2⟩, ⟨21471,.neighbor⟩, ⟨22271,.truncation 2⟩, ⟨22378,.fallback⟩, ⟨30049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16485,.truncation 3⟩, ⟨17582,.neighbor⟩, ⟨17691,.truncation 3⟩, ⟨24977,.truncation 1⟩, ⟨25360,.neighbor⟩, ⟨26160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20292,.truncation 2⟩, ⟨22271,.neighbor⟩, ⟨22379,.truncation 2⟩, ⟨30849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16437,.truncation 3⟩, ⟨17691,.neighbor⟩, ⟨24977,.truncation 1⟩, ⟨26160,.neighbor⟩, ⟨26960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20292,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24977,.truncation 1⟩, ⟨26960,.neighbor⟩, ⟨27064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21471,22379)]
  | 1, true => [(22271,22378)]
  | _, _ => []

end Stage1684

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1683.overrides,Stage1683.pieces⟩,Stage1683.quadraticRuns⟩,Stage1683.fullRuns⟩, ⟨⟨⟨Stage1684.overrides,Stage1684.pieces⟩,Stage1684.quadraticRuns⟩,Stage1684.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1684 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4685 (ordinaryHeadBands% 4685,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1682 Rebate800OrdinaryScanReads1680To1682.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1682<headSlot k) (high : headSlot k≤1684) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1683 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1684 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1683=4685 by decide +kernel] at lower
  rw [show firstHeadScore 1684=4689 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4685≤k := lower.trans starts
  have beforeEnd : k<4697 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1682 1684
    Rebate800OrdinaryScanReads1680To1682.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1682To1684

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1684To1686

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1685

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31649,31757)]
  | 5 => [(31649,31749)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12978,.truncation 4⟩, ⟨21459,.truncation 2⟩, ⟨22370,.fallback⟩, ⟨29245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17566,.truncation 3⟩, ⟨25352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12977,.truncation 4⟩, ⟨20280,.truncation 2⟩, ⟨21459,.neighbor⟩, ⟨22259,.truncation 2⟩, ⟨22370,.fallback⟩, ⟨30045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16470,.truncation 3⟩, ⟨16471,.neighbor⟩, ⟨16474,.truncation 3⟩, ⟨17566,.neighbor⟩, ⟨17678,.truncation 3⟩, ⟨24969,.truncation 1⟩, ⟨25352,.neighbor⟩, ⟨26152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20280,.truncation 2⟩, ⟨22259,.neighbor⟩, ⟨22371,.truncation 2⟩, ⟨30845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16423,.truncation 3⟩, ⟨17678,.neighbor⟩, ⟨24969,.truncation 1⟩, ⟨26152,.neighbor⟩, ⟨26952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20280,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24969,.truncation 1⟩, ⟨26952,.neighbor⟩, ⟨27059,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21459,22370)]
  | 1, true => [(22259,22370)]
  | _, _ => []

end Stage1685

namespace Stage1686

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31645,31754)]
  | 5 => [(31645,31748)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12962,.truncation 4⟩, ⟨21447,.truncation 2⟩, ⟨22359,.fallback⟩, ⟨29241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17550,.truncation 3⟩, ⟨25344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12960,.truncation 4⟩, ⟨20268,.truncation 2⟩, ⟨21447,.neighbor⟩, ⟨22247,.truncation 2⟩, ⟨22359,.fallback⟩, ⟨30041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16464,.truncation 3⟩, ⟨16465,.neighbor⟩, ⟨16466,.truncation 3⟩, ⟨16467,.neighbor⟩, ⟨16468,.truncation 3⟩, ⟨17550,.neighbor⟩, ⟨17663,.truncation 3⟩, ⟨24961,.truncation 1⟩, ⟨25344,.neighbor⟩, ⟨26144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20268,.truncation 2⟩, ⟨22247,.neighbor⟩, ⟨22359,.truncation 2⟩, ⟨30841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16415,.truncation 3⟩, ⟨16419,.neighbor⟩, ⟨16420,.truncation 3⟩, ⟨17663,.neighbor⟩, ⟨24961,.truncation 1⟩, ⟨26144,.neighbor⟩, ⟨26944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20268,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24961,.truncation 1⟩, ⟨26944,.neighbor⟩, ⟨27055,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21447,22359)]
  | 1, true => [(22247,22359)]
  | _, _ => []

end Stage1686

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1685.overrides,Stage1685.pieces⟩,Stage1685.quadraticRuns⟩,Stage1685.fullRuns⟩, ⟨⟨⟨Stage1686.overrides,Stage1686.pieces⟩,Stage1686.quadraticRuns⟩,Stage1686.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1686 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4693 (ordinaryHeadBands% 4693,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1684 Rebate800OrdinaryScanReads1682To1684.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1684<headSlot k) (high : headSlot k≤1686) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1685 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1686 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1685=4693 by decide +kernel] at lower
  rw [show firstHeadScore 1686=4697 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4693≤k := lower.trans starts
  have beforeEnd : k<4705 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1684 1686
    Rebate800OrdinaryScanReads1682To1684.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1684To1686

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1686To1688

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1687

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31641,31753)]
  | 5 => [(31641,31748)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12945,.truncation 4⟩, ⟨21435,.truncation 2⟩, ⟨22350,.fallback⟩, ⟨29237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17534,.truncation 3⟩, ⟨25336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12944,.truncation 4⟩, ⟨20256,.truncation 2⟩, ⟨21435,.neighbor⟩, ⟨22235,.truncation 2⟩, ⟨22349,.fallback⟩, ⟨30037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16438,.truncation 3⟩, ⟨16439,.neighbor⟩, ⟨16452,.truncation 3⟩, ⟨17534,.neighbor⟩, ⟨17650,.truncation 3⟩, ⟨24953,.truncation 1⟩, ⟨25336,.neighbor⟩, ⟨26136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20256,.truncation 2⟩, ⟨22235,.neighbor⟩, ⟨22350,.truncation 2⟩, ⟨30837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16404,.truncation 3⟩, ⟨17650,.neighbor⟩, ⟨24953,.truncation 1⟩, ⟨26136,.neighbor⟩, ⟨26936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20256,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24953,.truncation 1⟩, ⟨26936,.neighbor⟩, ⟨27048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21435,22350)]
  | 1, true => [(22235,22349)]
  | _, _ => []

end Stage1687

namespace Stage1688

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31637,31753)]
  | 5 => [(31637,31745)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12925,.truncation 4⟩, ⟨21423,.truncation 2⟩, ⟨22342,.fallback⟩, ⟨29233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17518,.truncation 3⟩, ⟨25328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12925,.truncation 4⟩, ⟨20244,.truncation 2⟩, ⟨21423,.neighbor⟩, ⟨22223,.truncation 2⟩, ⟨22341,.fallback⟩, ⟨30033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16437,.truncation 3⟩, ⟨17518,.neighbor⟩, ⟨17638,.truncation 3⟩, ⟨24945,.truncation 1⟩, ⟨25328,.neighbor⟩, ⟨26128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20244,.truncation 2⟩, ⟨22223,.neighbor⟩, ⟨22342,.truncation 2⟩, ⟨30833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16389,.truncation 3⟩, ⟨17638,.neighbor⟩, ⟨24945,.truncation 1⟩, ⟨26128,.neighbor⟩, ⟨26928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20244,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24945,.truncation 1⟩, ⟨26928,.neighbor⟩, ⟨27043,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21423,22342)]
  | 1, true => [(22223,22341)]
  | _, _ => []

end Stage1688

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1687.overrides,Stage1687.pieces⟩,Stage1687.quadraticRuns⟩,Stage1687.fullRuns⟩, ⟨⟨⟨Stage1688.overrides,Stage1688.pieces⟩,Stage1688.quadraticRuns⟩,Stage1688.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1688 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4701 (ordinaryHeadBands% 4701,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1686 Rebate800OrdinaryScanReads1684To1686.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1686<headSlot k) (high : headSlot k≤1688) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1687 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1688 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1687=4701 by decide +kernel] at lower
  rw [show firstHeadScore 1688=4705 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4701≤k := lower.trans starts
  have beforeEnd : k<4713 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1686 1688
    Rebate800OrdinaryScanReads1684To1686.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1686To1688

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1688To1690

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1689

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31633,31749)]
  | 5 => [(31633,31743)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12909,.truncation 4⟩, ⟨21411,.truncation 2⟩, ⟨22331,.fallback⟩, ⟨29229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17502,.truncation 3⟩, ⟨25320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12907,.truncation 4⟩, ⟨20232,.truncation 2⟩, ⟨21411,.neighbor⟩, ⟨22211,.truncation 2⟩, ⟨22331,.fallback⟩, ⟨30029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16421,.truncation 3⟩, ⟨17502,.neighbor⟩, ⟨17622,.truncation 3⟩, ⟨24937,.truncation 1⟩, ⟨25320,.neighbor⟩, ⟨26120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20232,.truncation 2⟩, ⟨22211,.neighbor⟩, ⟨22331,.truncation 2⟩, ⟨30829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16373,.truncation 3⟩, ⟨17622,.neighbor⟩, ⟨24937,.truncation 1⟩, ⟨26120,.neighbor⟩, ⟨26920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20232,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24937,.truncation 1⟩, ⟨26920,.neighbor⟩, ⟨27039,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21411,22331)]
  | 1, true => [(22211,22331)]
  | _, _ => []

end Stage1689

namespace Stage1690

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31629,31749)]
  | 5 => [(31629,31743)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12893,.truncation 4⟩, ⟨21399,.truncation 2⟩, ⟨22321,.fallback⟩, ⟨29225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17486,.truncation 3⟩, ⟨25312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12891,.truncation 4⟩, ⟨20220,.truncation 2⟩, ⟨21399,.neighbor⟩, ⟨22199,.truncation 2⟩, ⟨22320,.fallback⟩, ⟨30025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16407,.truncation 3⟩, ⟨16408,.neighbor⟩, ⟨16409,.truncation 3⟩, ⟨16410,.neighbor⟩, ⟨16412,.truncation 3⟩, ⟨16413,.neighbor⟩, ⟨16414,.truncation 3⟩, ⟨17486,.neighbor⟩, ⟨17610,.truncation 3⟩, ⟨24929,.truncation 1⟩, ⟨25312,.neighbor⟩, ⟨26112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20220,.truncation 2⟩, ⟨22199,.neighbor⟩, ⟨22321,.truncation 2⟩, ⟨30825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16366,.truncation 3⟩, ⟨16367,.neighbor⟩, ⟨16368,.truncation 3⟩, ⟨17610,.neighbor⟩, ⟨24929,.truncation 1⟩, ⟨26112,.neighbor⟩, ⟨26912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20220,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24929,.truncation 1⟩, ⟨26912,.neighbor⟩, ⟨27032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21399,22321)]
  | 1, true => [(22199,22320)]
  | _, _ => []

end Stage1690

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1689.overrides,Stage1689.pieces⟩,Stage1689.quadraticRuns⟩,Stage1689.fullRuns⟩, ⟨⟨⟨Stage1690.overrides,Stage1690.pieces⟩,Stage1690.quadraticRuns⟩,Stage1690.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1690 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4709 (ordinaryHeadBands% 4709,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1688 Rebate800OrdinaryScanReads1686To1688.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1688<headSlot k) (high : headSlot k≤1690) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1689 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1690 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1689=4709 by decide +kernel] at lower
  rw [show firstHeadScore 1690=4713 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4709≤k := lower.trans starts
  have beforeEnd : k<4721 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1688 1690
    Rebate800OrdinaryScanReads1686To1688.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1688To1690

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1690To1692

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1691

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31625,31749)]
  | 5 => [(31625,31741)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12873,.truncation 4⟩, ⟨21387,.truncation 2⟩, ⟨22313,.fallback⟩, ⟨29221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17470,.truncation 3⟩, ⟨25304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12873,.truncation 4⟩, ⟨20208,.truncation 2⟩, ⟨21387,.neighbor⟩, ⟨22187,.truncation 2⟩, ⟨22312,.fallback⟩, ⟨30021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16395,.truncation 3⟩, ⟨16396,.neighbor⟩, ⟨16400,.truncation 3⟩, ⟨16402,.neighbor⟩, ⟨16403,.truncation 3⟩, ⟨17470,.neighbor⟩, ⟨17598,.truncation 3⟩, ⟨24921,.truncation 1⟩, ⟨25304,.neighbor⟩, ⟨26104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20208,.truncation 2⟩, ⟨22187,.neighbor⟩, ⟨22313,.truncation 2⟩, ⟨30821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16344,.truncation 3⟩, ⟨16345,.neighbor⟩, ⟨16356,.truncation 3⟩, ⟨17598,.neighbor⟩, ⟨24921,.truncation 1⟩, ⟨26104,.neighbor⟩, ⟨26904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20208,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24921,.truncation 1⟩, ⟨26904,.neighbor⟩, ⟨27026,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21387,22313)]
  | 1, true => [(22187,22312)]
  | _, _ => []

end Stage1691

namespace Stage1692

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31621,31745)]
  | 5 => [(31621,31738)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12856,.truncation 4⟩, ⟨21375,.truncation 2⟩, ⟨22303,.fallback⟩, ⟨29217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17454,.truncation 3⟩, ⟨25296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12854,.truncation 4⟩, ⟨20196,.truncation 2⟩, ⟨21375,.neighbor⟩, ⟨22175,.truncation 2⟩, ⟨22303,.fallback⟩, ⟨30017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16389,.truncation 3⟩, ⟨17454,.neighbor⟩, ⟨17582,.truncation 3⟩, ⟨24913,.truncation 1⟩, ⟨25296,.neighbor⟩, ⟨26096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20196,.truncation 2⟩, ⟨22175,.neighbor⟩, ⟨22303,.truncation 2⟩, ⟨30817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16340,.truncation 3⟩, ⟨17582,.neighbor⟩, ⟨24913,.truncation 1⟩, ⟨26096,.neighbor⟩, ⟨26896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20196,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24913,.truncation 1⟩, ⟨26896,.neighbor⟩, ⟨27022,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21375,22303)]
  | 1, true => [(22175,22303)]
  | _, _ => []

end Stage1692

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1691.overrides,Stage1691.pieces⟩,Stage1691.quadraticRuns⟩,Stage1691.fullRuns⟩, ⟨⟨⟨Stage1692.overrides,Stage1692.pieces⟩,Stage1692.quadraticRuns⟩,Stage1692.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1692 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4717 (ordinaryHeadBands% 4717,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1690 Rebate800OrdinaryScanReads1688To1690.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1690<headSlot k) (high : headSlot k≤1692) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1691 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1692 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1691=4717 by decide +kernel] at lower
  rw [show firstHeadScore 1692=4721 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4717≤k := lower.trans starts
  have beforeEnd : k<4729 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1690 1692
    Rebate800OrdinaryScanReads1688To1690.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1690To1692

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1692To1694

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1693

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31617,31744)]
  | 5 => [(31617,31738)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12840,.truncation 4⟩, ⟨21363,.truncation 2⟩, ⟨22292,.fallback⟩, ⟨29213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17438,.truncation 3⟩, ⟨25288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12838,.truncation 4⟩, ⟨20184,.truncation 2⟩, ⟨21363,.neighbor⟩, ⟨22163,.truncation 2⟩, ⟨22291,.fallback⟩, ⟨30013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16373,.truncation 3⟩, ⟨17438,.neighbor⟩, ⟨17569,.truncation 3⟩, ⟨24905,.truncation 1⟩, ⟨25288,.neighbor⟩, ⟨26088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20184,.truncation 2⟩, ⟨22163,.neighbor⟩, ⟨22293,.truncation 2⟩, ⟨30813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16325,.truncation 3⟩, ⟨17569,.neighbor⟩, ⟨24905,.truncation 1⟩, ⟨26088,.neighbor⟩, ⟨26888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20184,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24905,.truncation 1⟩, ⟨26888,.neighbor⟩, ⟨27016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21363,22292)]
  | 1, true => [(22163,22291)]
  | _, _ => []

end Stage1693

namespace Stage1694

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31613,31744)]
  | 5 => [(31613,31737)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12821,.truncation 4⟩, ⟨21351,.truncation 2⟩, ⟨22284,.fallback⟩, ⟨29209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17422,.truncation 3⟩, ⟨25280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12821,.truncation 4⟩, ⟨20172,.truncation 2⟩, ⟨21351,.neighbor⟩, ⟨22151,.truncation 2⟩, ⟨22283,.fallback⟩, ⟨30009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16360,.truncation 3⟩, ⟨16363,.neighbor⟩, ⟨16365,.truncation 3⟩, ⟨17422,.neighbor⟩, ⟨17557,.truncation 3⟩, ⟨24897,.truncation 1⟩, ⟨25280,.neighbor⟩, ⟨26080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20172,.truncation 2⟩, ⟨22151,.neighbor⟩, ⟨22284,.truncation 2⟩, ⟨30809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16310,.truncation 3⟩, ⟨17557,.neighbor⟩, ⟨24897,.truncation 1⟩, ⟨26080,.neighbor⟩, ⟨26880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20172,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24897,.truncation 1⟩, ⟨26880,.neighbor⟩, ⟨27009,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21351,22284)]
  | 1, true => [(22151,22283)]
  | _, _ => []

end Stage1694

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1693.overrides,Stage1693.pieces⟩,Stage1693.quadraticRuns⟩,Stage1693.fullRuns⟩, ⟨⟨⟨Stage1694.overrides,Stage1694.pieces⟩,Stage1694.quadraticRuns⟩,Stage1694.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1694 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4725 (ordinaryHeadBands% 4725,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1692 Rebate800OrdinaryScanReads1690To1692.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1692<headSlot k) (high : headSlot k≤1694) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1693 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1694 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1693=4725 by decide +kernel] at lower
  rw [show firstHeadScore 1694=4729 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4725≤k := lower.trans starts
  have beforeEnd : k<4737 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1692 1694
    Rebate800OrdinaryScanReads1690To1692.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1692To1694

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1694To1696

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1695

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31609,31741)]
  | 5 => [(31609,31733)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12803,.truncation 4⟩, ⟨21339,.truncation 2⟩, ⟨22275,.fallback⟩, ⟨29205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17406,.truncation 3⟩, ⟨25272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12801,.truncation 4⟩, ⟨20160,.truncation 2⟩, ⟨21339,.neighbor⟩, ⟨22139,.truncation 2⟩, ⟨22275,.fallback⟩, ⟨30005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16344,.truncation 3⟩, ⟨16347,.neighbor⟩, ⟨16348,.truncation 3⟩, ⟨16350,.neighbor⟩, ⟨16356,.truncation 3⟩, ⟨17406,.neighbor⟩, ⟨17542,.truncation 3⟩, ⟨24889,.truncation 1⟩, ⟨25272,.neighbor⟩, ⟨26072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20160,.truncation 2⟩, ⟨22139,.neighbor⟩, ⟨22275,.truncation 2⟩, ⟨30805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16294,.truncation 3⟩, ⟨16297,.neighbor⟩, ⟨16299,.truncation 3⟩, ⟨16300,.neighbor⟩, ⟨16307,.truncation 3⟩, ⟨17542,.neighbor⟩, ⟨24889,.truncation 1⟩, ⟨26072,.neighbor⟩, ⟨26872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24889,.truncation 1⟩, ⟨26872,.neighbor⟩, ⟨27005,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21339,22275)]
  | 1, true => [(22139,22275)]
  | _, _ => []

end Stage1695

namespace Stage1696

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31605,31739)]
  | 5 => [(31605,31733)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12787,.truncation 4⟩, ⟨21327,.truncation 2⟩, ⟨22263,.fallback⟩, ⟨29201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17390,.truncation 3⟩, ⟨25264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12785,.truncation 4⟩, ⟨20148,.truncation 2⟩, ⟨21327,.neighbor⟩, ⟨22127,.truncation 2⟩, ⟨22263,.fallback⟩, ⟨30001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16326,.truncation 3⟩, ⟨16327,.neighbor⟩, ⟨16333,.truncation 3⟩, ⟨16334,.neighbor⟩, ⟨16338,.truncation 3⟩, ⟨16339,.neighbor⟩, ⟨16340,.truncation 3⟩, ⟨17390,.neighbor⟩, ⟨17528,.truncation 3⟩, ⟨24881,.truncation 1⟩, ⟨25264,.neighbor⟩, ⟨26064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20148,.truncation 2⟩, ⟨22127,.neighbor⟩, ⟨22264,.truncation 2⟩, ⟨30801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16292,.truncation 3⟩, ⟨17528,.neighbor⟩, ⟨24881,.truncation 1⟩, ⟨26064,.neighbor⟩, ⟨26864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20148,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24881,.truncation 1⟩, ⟨26864,.neighbor⟩, ⟨27000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21327,22263)]
  | 1, true => [(22127,22263)]
  | _, _ => []

end Stage1696

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1695.overrides,Stage1695.pieces⟩,Stage1695.quadraticRuns⟩,Stage1695.fullRuns⟩, ⟨⟨⟨Stage1696.overrides,Stage1696.pieces⟩,Stage1696.quadraticRuns⟩,Stage1696.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1696 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4733 (ordinaryHeadBands% 4733,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1694 Rebate800OrdinaryScanReads1692To1694.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1694<headSlot k) (high : headSlot k≤1696) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1695 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1696 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1695=4733 by decide +kernel] at lower
  rw [show firstHeadScore 1696=4737 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4733≤k := lower.trans starts
  have beforeEnd : k<4745 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1694 1696
    Rebate800OrdinaryScanReads1692To1694.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1694To1696

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1696To1698

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1697

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31601,31739)]
  | 5 => [(31601,31733)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12769,.truncation 4⟩, ⟨21315,.truncation 2⟩, ⟨22255,.fallback⟩, ⟨29197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17374,.truncation 3⟩, ⟨25256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12769,.truncation 4⟩, ⟨20136,.truncation 2⟩, ⟨21315,.neighbor⟩, ⟨22115,.truncation 2⟩, ⟨22255,.fallback⟩, ⟨29997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16325,.truncation 3⟩, ⟨17374,.neighbor⟩, ⟨17516,.truncation 3⟩, ⟨24873,.truncation 1⟩, ⟨25256,.neighbor⟩, ⟨26056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20136,.truncation 2⟩, ⟨22115,.neighbor⟩, ⟨22256,.truncation 2⟩, ⟨30797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16277,.truncation 3⟩, ⟨17516,.neighbor⟩, ⟨24873,.truncation 1⟩, ⟨26056,.neighbor⟩, ⟨26856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24873,.truncation 1⟩, ⟨26856,.neighbor⟩, ⟨26993,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21315,22255)]
  | 1, true => [(22115,22255)]
  | _, _ => []

end Stage1697

namespace Stage1698

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31597,31737)]
  | 5 => [(31597,31729)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12750,.truncation 4⟩, ⟨21303,.truncation 2⟩, ⟨22247,.fallback⟩, ⟨29193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17358,.truncation 3⟩, ⟨25248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12749,.truncation 4⟩, ⟨20124,.truncation 2⟩, ⟨21303,.neighbor⟩, ⟨22103,.truncation 2⟩, ⟨22246,.fallback⟩, ⟨29993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16310,.truncation 3⟩, ⟨17358,.neighbor⟩, ⟨17502,.truncation 3⟩, ⟨24865,.truncation 1⟩, ⟨25248,.neighbor⟩, ⟨26048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20124,.truncation 2⟩, ⟨22103,.neighbor⟩, ⟨22247,.truncation 2⟩, ⟨30793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16261,.truncation 3⟩, ⟨17502,.neighbor⟩, ⟨24865,.truncation 1⟩, ⟨26048,.neighbor⟩, ⟨26848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24865,.truncation 1⟩, ⟨26848,.neighbor⟩, ⟨26988,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21303,22247)]
  | 1, true => [(22103,22246)]
  | _, _ => []

end Stage1698

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1697.overrides,Stage1697.pieces⟩,Stage1697.quadraticRuns⟩,Stage1697.fullRuns⟩, ⟨⟨⟨Stage1698.overrides,Stage1698.pieces⟩,Stage1698.quadraticRuns⟩,Stage1698.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1698 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4741 (ordinaryHeadBands% 4741,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1696 Rebate800OrdinaryScanReads1694To1696.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1696<headSlot k) (high : headSlot k≤1698) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1697 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1698 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1697=4741 by decide +kernel] at lower
  rw [show firstHeadScore 1698=4745 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4741≤k := lower.trans starts
  have beforeEnd : k<4753 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1696 1698
    Rebate800OrdinaryScanReads1694To1696.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1696To1698

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1698To1700

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1699

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31593,31735)]
  | 5 => [(31593,31728)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12734,.truncation 4⟩, ⟨21291,.truncation 2⟩, ⟨22235,.fallback⟩, ⟨29189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17342,.truncation 3⟩, ⟨25240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12732,.truncation 4⟩, ⟨20112,.truncation 2⟩, ⟨21291,.neighbor⟩, ⟨22091,.truncation 2⟩, ⟨22235,.fallback⟩, ⟨29989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16294,.truncation 3⟩, ⟨16300,.neighbor⟩, ⟨16303,.truncation 3⟩, ⟨16305,.neighbor⟩, ⟨16306,.truncation 3⟩, ⟨17342,.neighbor⟩, ⟨17488,.truncation 3⟩, ⟨24857,.truncation 1⟩, ⟨25240,.neighbor⟩, ⟨26040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20112,.truncation 2⟩, ⟨22091,.neighbor⟩, ⟨22235,.truncation 2⟩, ⟨30789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16246,.truncation 3⟩, ⟨16248,.neighbor⟩, ⟨16249,.truncation 3⟩, ⟨16250,.neighbor⟩, ⟨16252,.truncation 3⟩, ⟨16253,.neighbor⟩, ⟨16254,.truncation 3⟩, ⟨17488,.neighbor⟩, ⟨24857,.truncation 1⟩, ⟨26040,.neighbor⟩, ⟨26840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20112,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24857,.truncation 1⟩, ⟨26840,.neighbor⟩, ⟨26984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21291,22235)]
  | 1, true => [(22091,22235)]
  | _, _ => []

end Stage1699

namespace Stage1700

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31589,31734)]
  | 5 => [(31589,31728)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12717,.truncation 4⟩, ⟨21279,.truncation 2⟩, ⟨22227,.fallback⟩, ⟨29185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17326,.truncation 3⟩, ⟨25232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12716,.truncation 4⟩, ⟨20100,.truncation 2⟩, ⟨21279,.neighbor⟩, ⟨22079,.truncation 2⟩, ⟨22226,.fallback⟩, ⟨29985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16288,.truncation 3⟩, ⟨16290,.neighbor⟩, ⟨16292,.truncation 3⟩, ⟨17326,.neighbor⟩, ⟨17475,.truncation 3⟩, ⟨24849,.truncation 1⟩, ⟨25232,.neighbor⟩, ⟨26032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20100,.truncation 2⟩, ⟨22079,.neighbor⟩, ⟨22227,.truncation 2⟩, ⟨30785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16238,.truncation 3⟩, ⟨16243,.neighbor⟩, ⟨16244,.truncation 3⟩, ⟨17475,.neighbor⟩, ⟨24849,.truncation 1⟩, ⟨26032,.neighbor⟩, ⟨26832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24849,.truncation 1⟩, ⟨26832,.neighbor⟩, ⟨26976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21279,22227)]
  | 1, true => [(22079,22226)]
  | _, _ => []

end Stage1700

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1699.overrides,Stage1699.pieces⟩,Stage1699.quadraticRuns⟩,Stage1699.fullRuns⟩, ⟨⟨⟨Stage1700.overrides,Stage1700.pieces⟩,Stage1700.quadraticRuns⟩,Stage1700.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1700 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4749 (ordinaryHeadBands% 4749,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1698 Rebate800OrdinaryScanReads1696To1698.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1698<headSlot k) (high : headSlot k≤1700) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1699 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1700 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1699=4749 by decide +kernel] at lower
  rw [show firstHeadScore 1700=4753 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4749≤k := lower.trans starts
  have beforeEnd : k<4761 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1698 1700
    Rebate800OrdinaryScanReads1696To1698.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1698To1700

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1700To1702

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1701

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31585,31733)]
  | 5 => [(31585,31725)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12698,.truncation 4⟩, ⟨21267,.truncation 2⟩, ⟨22218,.fallback⟩, ⟨29181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17310,.truncation 3⟩, ⟨25224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12697,.truncation 4⟩, ⟨20088,.truncation 2⟩, ⟨21267,.neighbor⟩, ⟨22067,.truncation 2⟩, ⟨22218,.fallback⟩, ⟨29981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16277,.truncation 3⟩, ⟨17310,.neighbor⟩, ⟨17462,.truncation 3⟩, ⟨24841,.truncation 1⟩, ⟨25224,.neighbor⟩, ⟨26024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20088,.truncation 2⟩, ⟨22067,.neighbor⟩, ⟨22219,.truncation 2⟩, ⟨30781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16228,.truncation 3⟩, ⟨17462,.neighbor⟩, ⟨24841,.truncation 1⟩, ⟨26024,.neighbor⟩, ⟨26824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24841,.truncation 1⟩, ⟨26824,.neighbor⟩, ⟨26972,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21267,22218)]
  | 1, true => [(22067,22218)]
  | _, _ => []

end Stage1701

namespace Stage1702

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31581,31730)]
  | 5 => [(31581,31723)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12681,.truncation 4⟩, ⟨21255,.truncation 2⟩, ⟨22207,.fallback⟩, ⟨29177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17294,.truncation 3⟩, ⟨25216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12679,.truncation 4⟩, ⟨20076,.truncation 2⟩, ⟨21255,.neighbor⟩, ⟨22055,.truncation 2⟩, ⟨22207,.fallback⟩, ⟨29977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16260,.truncation 3⟩, ⟨17294,.neighbor⟩, ⟨17447,.truncation 3⟩, ⟨24833,.truncation 1⟩, ⟨25216,.neighbor⟩, ⟨26016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20076,.truncation 2⟩, ⟨22055,.neighbor⟩, ⟨22207,.truncation 2⟩, ⟨30777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16212,.truncation 3⟩, ⟨16213,.neighbor⟩, ⟨16214,.truncation 3⟩, ⟨17447,.neighbor⟩, ⟨24833,.truncation 1⟩, ⟨26016,.neighbor⟩, ⟨26816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24833,.truncation 1⟩, ⟨26816,.neighbor⟩, ⟨26967,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21255,22207)]
  | 1, true => [(22055,22207)]
  | _, _ => []

end Stage1702

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1701.overrides,Stage1701.pieces⟩,Stage1701.quadraticRuns⟩,Stage1701.fullRuns⟩, ⟨⟨⟨Stage1702.overrides,Stage1702.pieces⟩,Stage1702.quadraticRuns⟩,Stage1702.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1702 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4757 (ordinaryHeadBands% 4757,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1700 Rebate800OrdinaryScanReads1698To1700.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1700<headSlot k) (high : headSlot k≤1702) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1701 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1702 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1701=4757 by decide +kernel] at lower
  rw [show firstHeadScore 1702=4761 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4757≤k := lower.trans starts
  have beforeEnd : k<4769 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1700 1702
    Rebate800OrdinaryScanReads1698To1700.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1700To1702

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1702To1704

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1703

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31577,31730)]
  | 5 => [(31577,31723)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12665,.truncation 4⟩, ⟨21243,.truncation 2⟩, ⟨22198,.fallback⟩, ⟨29173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17278,.truncation 3⟩, ⟨25208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12663,.truncation 4⟩, ⟨20064,.truncation 2⟩, ⟨21243,.neighbor⟩, ⟨22043,.truncation 2⟩, ⟨22197,.fallback⟩, ⟨29973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16246,.truncation 3⟩, ⟨16248,.neighbor⟩, ⟨16249,.truncation 3⟩, ⟨16250,.neighbor⟩, ⟨16252,.truncation 3⟩, ⟨16253,.neighbor⟩, ⟨16254,.truncation 3⟩, ⟨17278,.neighbor⟩, ⟨17435,.truncation 3⟩, ⟨24825,.truncation 1⟩, ⟨25208,.neighbor⟩, ⟨26008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20064,.truncation 2⟩, ⟨22043,.neighbor⟩, ⟨22198,.truncation 2⟩, ⟨30773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16199,.truncation 3⟩, ⟨17435,.neighbor⟩, ⟨24825,.truncation 1⟩, ⟨26008,.neighbor⟩, ⟨26808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24825,.truncation 1⟩, ⟨26808,.neighbor⟩, ⟨26960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21243,22198)]
  | 1, true => [(22043,22197)]
  | _, _ => []

end Stage1703

namespace Stage1704

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31573,31729)]
  | 5 => [(31573,31721)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12645,.truncation 4⟩, ⟨21231,.truncation 2⟩, ⟨22190,.fallback⟩, ⟨29169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17262,.truncation 3⟩, ⟨25200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12645,.truncation 4⟩, ⟨20052,.truncation 2⟩, ⟨21231,.neighbor⟩, ⟨22031,.truncation 2⟩, ⟨22189,.fallback⟩, ⟨29969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16238,.truncation 3⟩, ⟨17262,.neighbor⟩, ⟨17422,.truncation 3⟩, ⟨24817,.truncation 1⟩, ⟨25200,.neighbor⟩, ⟨26000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20052,.truncation 2⟩, ⟨22031,.neighbor⟩, ⟨22190,.truncation 2⟩, ⟨30769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16183,.truncation 3⟩, ⟨16184,.neighbor⟩, ⟨16185,.truncation 3⟩, ⟨17422,.neighbor⟩, ⟨24817,.truncation 1⟩, ⟨26000,.neighbor⟩, ⟨26800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24817,.truncation 1⟩, ⟨26800,.neighbor⟩, ⟨26955,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21231,22190)]
  | 1, true => [(22031,22189)]
  | _, _ => []

end Stage1704

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1703.overrides,Stage1703.pieces⟩,Stage1703.quadraticRuns⟩,Stage1703.fullRuns⟩, ⟨⟨⟨Stage1704.overrides,Stage1704.pieces⟩,Stage1704.quadraticRuns⟩,Stage1704.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1704.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4765 (ordinaryHeadBands% 4765,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1702 Rebate800OrdinaryScanReads1700To1702.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1702<headSlot k) (high : headSlot k≤1704) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1703 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1704 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1703=4765 by decide +kernel] at lower
  rw [show firstHeadScore 1704=4769 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4765≤k := lower.trans starts
  have beforeEnd : k<4777 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1702 1704
    Rebate800OrdinaryScanReads1700To1702.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1702To1704

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1672To1704

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1672 1704 Rebate800OrdinaryBoundary1672.packed Rebate800OrdinaryBoundary1704.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1672To1674.block).append Rebate800OrdinaryScanReads1674To1676.block).append Rebate800OrdinaryScanReads1676To1678.block).append Rebate800OrdinaryScanReads1678To1680.block).append Rebate800OrdinaryScanReads1680To1682.block).append Rebate800OrdinaryScanReads1682To1684.block).append Rebate800OrdinaryScanReads1684To1686.block).append Rebate800OrdinaryScanReads1686To1688.block).append Rebate800OrdinaryScanReads1688To1690.block).append Rebate800OrdinaryScanReads1690To1692.block).append Rebate800OrdinaryScanReads1692To1694.block).append Rebate800OrdinaryScanReads1694To1696.block).append Rebate800OrdinaryScanReads1696To1698.block).append Rebate800OrdinaryScanReads1698To1700.block).append Rebate800OrdinaryScanReads1700To1702.block).append Rebate800OrdinaryScanReads1702To1704.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1672To1704
