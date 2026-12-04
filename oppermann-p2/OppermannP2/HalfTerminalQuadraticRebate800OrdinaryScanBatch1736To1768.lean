import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1736
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1768

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1736To1738

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1737

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31441,31679)]
  | 5 => [(31441,31671)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12069,.truncation 4⟩, ⟨20835,.truncation 2⟩, ⟨21875,.fallback⟩, ⟨29037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16734,.truncation 3⟩, ⟨24936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12067,.truncation 4⟩, ⟨19656,.truncation 2⟩, ⟨20835,.neighbor⟩, ⟨21635,.truncation 2⟩, ⟨21875,.fallback⟩, ⟨29837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15833,.truncation 3⟩, ⟨15840,.neighbor⟩, ⟨15841,.truncation 3⟩, ⟨15842,.neighbor⟩, ⟨15844,.truncation 3⟩, ⟨16734,.neighbor⟩, ⟨16976,.truncation 3⟩, ⟨24553,.truncation 1⟩, ⟨24936,.neighbor⟩, ⟨25736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19656,.truncation 2⟩, ⟨21635,.neighbor⟩, ⟨21875,.truncation 2⟩, ⟨30637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15768,.truncation 3⟩, ⟨15769,.neighbor⟩, ⟨15771,.truncation 3⟩, ⟨15772,.neighbor⟩, ⟨15778,.truncation 3⟩, ⟨15780,.neighbor⟩, ⟨15781,.truncation 3⟩, ⟨16976,.neighbor⟩, ⟨24553,.truncation 1⟩, ⟨25736,.neighbor⟩, ⟨26536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24553,.truncation 1⟩, ⟨26536,.neighbor⟩, ⟨26776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20835,21875)]
  | 1, true => [(21635,21875)]
  | _, _ => []

end Stage1737

namespace Stage1738

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31437,31678)]
  | 5 => [(31437,31670)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12053,.truncation 4⟩, ⟨20823,.truncation 2⟩, ⟨21867,.fallback⟩, ⟨29033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16718,.truncation 3⟩, ⟨24928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12050,.truncation 4⟩, ⟨19644,.truncation 2⟩, ⟨20823,.neighbor⟩, ⟨21623,.truncation 2⟩, ⟨21866,.fallback⟩, ⟨29833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15822,.truncation 3⟩, ⟨15823,.neighbor⟩, ⟨15824,.truncation 3⟩, ⟨15825,.neighbor⟩, ⟨15829,.truncation 3⟩, ⟨16718,.neighbor⟩, ⟨16963,.truncation 3⟩, ⟨24545,.truncation 1⟩, ⟨24928,.neighbor⟩, ⟨25728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19644,.truncation 2⟩, ⟨21623,.neighbor⟩, ⟨21867,.truncation 2⟩, ⟨30633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15765,.truncation 3⟩, ⟨16963,.neighbor⟩, ⟨24545,.truncation 1⟩, ⟨25728,.neighbor⟩, ⟨26528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24545,.truncation 1⟩, ⟨26528,.neighbor⟩, ⟨26768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20823,21867)]
  | 1, true => [(21623,21866)]
  | _, _ => []

end Stage1738

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1737.overrides,Stage1737.pieces⟩,Stage1737.quadraticRuns⟩,Stage1737.fullRuns⟩, ⟨⟨⟨Stage1738.overrides,Stage1738.pieces⟩,Stage1738.quadraticRuns⟩,Stage1738.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1738 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4901 (ordinaryHeadBands% 4901,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1736 Rebate800OrdinaryBoundary1736.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1736<headSlot k) (high : headSlot k≤1738) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1737 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1738 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1737=4901 by decide +kernel] at lower
  rw [show firstHeadScore 1738=4905 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4901≤k := lower.trans starts
  have beforeEnd : k<4913 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1736 1738
    Rebate800OrdinaryBoundary1736.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1736To1738

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1738To1740

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1739

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31433,31677)]
  | 5 => [(31433,31669)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12033,.truncation 4⟩, ⟨20811,.truncation 2⟩, ⟨21858,.fallback⟩, ⟨29029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16702,.truncation 3⟩, ⟨24920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12033,.truncation 4⟩, ⟨19632,.truncation 2⟩, ⟨20811,.neighbor⟩, ⟨21611,.truncation 2⟩, ⟨21858,.fallback⟩, ⟨29829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15813,.truncation 3⟩, ⟨16702,.neighbor⟩, ⟨16950,.truncation 3⟩, ⟨24537,.truncation 1⟩, ⟨24920,.neighbor⟩, ⟨25720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19632,.truncation 2⟩, ⟨21611,.neighbor⟩, ⟨21859,.truncation 2⟩, ⟨30629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15750,.truncation 3⟩, ⟨16950,.neighbor⟩, ⟨24537,.truncation 1⟩, ⟨25720,.neighbor⟩, ⟨26520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24537,.truncation 1⟩, ⟨26520,.neighbor⟩, ⟨26764,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20811,21858)]
  | 1, true => [(21611,21858)]
  | _, _ => []

end Stage1739

namespace Stage1740

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31429,31674)]
  | 5 => [(31429,31666)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12016,.truncation 4⟩, ⟨20799,.truncation 2⟩, ⟨21847,.fallback⟩, ⟨29025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16686,.truncation 3⟩, ⟨24912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12014,.truncation 4⟩, ⟨19620,.truncation 2⟩, ⟨20799,.neighbor⟩, ⟨21599,.truncation 2⟩, ⟨21847,.fallback⟩, ⟨29825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15798,.truncation 3⟩, ⟨16686,.neighbor⟩, ⟨16935,.truncation 3⟩, ⟨24529,.truncation 1⟩, ⟨24912,.neighbor⟩, ⟨25712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19620,.truncation 2⟩, ⟨21599,.neighbor⟩, ⟨21847,.truncation 2⟩, ⟨30625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15734,.truncation 3⟩, ⟨15735,.neighbor⟩, ⟨15737,.truncation 3⟩, ⟨15743,.neighbor⟩, ⟨15744,.truncation 3⟩, ⟨16935,.neighbor⟩, ⟨24529,.truncation 1⟩, ⟨25712,.neighbor⟩, ⟨26512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24529,.truncation 1⟩, ⟨26512,.neighbor⟩, ⟨26760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20799,21847)]
  | 1, true => [(21599,21847)]
  | _, _ => []

end Stage1740

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1739.overrides,Stage1739.pieces⟩,Stage1739.quadraticRuns⟩,Stage1739.fullRuns⟩, ⟨⟨⟨Stage1740.overrides,Stage1740.pieces⟩,Stage1740.quadraticRuns⟩,Stage1740.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1740 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4909 (ordinaryHeadBands% 4909,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1738 Rebate800OrdinaryScanReads1736To1738.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1738<headSlot k) (high : headSlot k≤1740) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1739 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1740 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1739=4909 by decide +kernel] at lower
  rw [show firstHeadScore 1740=4913 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4909≤k := lower.trans starts
  have beforeEnd : k<4921 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1738 1740
    Rebate800OrdinaryScanReads1736To1738.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1738To1740

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1740To1742

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1741

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31425,31674)]
  | 5 => [(31425,31666)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12000,.truncation 4⟩, ⟨20787,.truncation 2⟩, ⟨21838,.fallback⟩, ⟨29021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16670,.truncation 3⟩, ⟨24904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11998,.truncation 4⟩, ⟨19608,.truncation 2⟩, ⟨20787,.neighbor⟩, ⟨21587,.truncation 2⟩, ⟨21837,.fallback⟩, ⟨29821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15788,.truncation 3⟩, ⟨15793,.neighbor⟩, ⟨15794,.truncation 3⟩, ⟨16670,.neighbor⟩, ⟨16923,.truncation 3⟩, ⟨24521,.truncation 1⟩, ⟨24904,.neighbor⟩, ⟨25704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19608,.truncation 2⟩, ⟨21587,.neighbor⟩, ⟨21838,.truncation 2⟩, ⟨30621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15719,.truncation 3⟩, ⟨15720,.neighbor⟩, ⟨15724,.truncation 3⟩, ⟨15725,.neighbor⟩, ⟨15728,.truncation 3⟩, ⟨15729,.neighbor⟩, ⟨15731,.truncation 3⟩, ⟨16923,.neighbor⟩, ⟨24521,.truncation 1⟩, ⟨25704,.neighbor⟩, ⟨26504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24521,.truncation 1⟩, ⟨26504,.neighbor⟩, ⟨26752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20787,21838)]
  | 1, true => [(21587,21837)]
  | _, _ => []

end Stage1741

namespace Stage1742

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31421,31673)]
  | 5 => [(31421,31665)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11981,.truncation 4⟩, ⟨20775,.truncation 2⟩, ⟨21830,.fallback⟩, ⟨29017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16654,.truncation 3⟩, ⟨24896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11981,.truncation 4⟩, ⟨19596,.truncation 2⟩, ⟨20775,.neighbor⟩, ⟨21575,.truncation 2⟩, ⟨21829,.fallback⟩, ⟨29817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15767,.truncation 3⟩, ⟨15769,.neighbor⟩, ⟨15770,.truncation 3⟩, ⟨15773,.neighbor⟩, ⟨15777,.truncation 3⟩, ⟨15780,.neighbor⟩, ⟨15781,.truncation 3⟩, ⟨16654,.neighbor⟩, ⟨16910,.truncation 3⟩, ⟨24513,.truncation 1⟩, ⟨24896,.neighbor⟩, ⟨25696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19596,.truncation 2⟩, ⟨21575,.neighbor⟩, ⟨21830,.truncation 2⟩, ⟨30617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15710,.truncation 3⟩, ⟨15711,.neighbor⟩, ⟨15712,.truncation 3⟩, ⟨15713,.neighbor⟩, ⟨15716,.truncation 3⟩, ⟨16910,.neighbor⟩, ⟨24513,.truncation 1⟩, ⟨25696,.neighbor⟩, ⟨26496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24513,.truncation 1⟩, ⟨26496,.neighbor⟩, ⟨26747,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20775,21830)]
  | 1, true => [(21575,21829)]
  | _, _ => []

end Stage1742

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1741.overrides,Stage1741.pieces⟩,Stage1741.quadraticRuns⟩,Stage1741.fullRuns⟩, ⟨⟨⟨Stage1742.overrides,Stage1742.pieces⟩,Stage1742.quadraticRuns⟩,Stage1742.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1742 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4917 (ordinaryHeadBands% 4917,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1740 Rebate800OrdinaryScanReads1738To1740.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1740<headSlot k) (high : headSlot k≤1742) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1741 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1742 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1741=4917 by decide +kernel] at lower
  rw [show firstHeadScore 1742=4921 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4917≤k := lower.trans starts
  have beforeEnd : k<4929 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1740 1742
    Rebate800OrdinaryScanReads1738To1740.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1740To1742

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1742To1744

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1743

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31417,31670)]
  | 5 => [(31417,31661)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11963,.truncation 4⟩, ⟨20763,.truncation 2⟩, ⟨21819,.fallback⟩, ⟨29013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16638,.truncation 3⟩, ⟨24888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11961,.truncation 4⟩, ⟨19584,.truncation 2⟩, ⟨20763,.neighbor⟩, ⟨21563,.truncation 2⟩, ⟨21819,.fallback⟩, ⟨29813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15763,.truncation 3⟩, ⟨16638,.neighbor⟩, ⟨16895,.truncation 3⟩, ⟨24505,.truncation 1⟩, ⟨24888,.neighbor⟩, ⟨25688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19584,.truncation 2⟩, ⟨21563,.neighbor⟩, ⟨21819,.truncation 2⟩, ⟨30613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15701,.truncation 3⟩, ⟨16895,.neighbor⟩, ⟨24505,.truncation 1⟩, ⟨25688,.neighbor⟩, ⟨26488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24505,.truncation 1⟩, ⟨26488,.neighbor⟩, ⟨26743,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20763,21819)]
  | 1, true => [(21563,21819)]
  | _, _ => []

end Stage1743

namespace Stage1744

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31413,31669)]
  | 5 => [(31413,31661)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11947,.truncation 4⟩, ⟨20751,.truncation 2⟩, ⟨21809,.fallback⟩, ⟨29009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16622,.truncation 3⟩, ⟨24880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11945,.truncation 4⟩, ⟨19572,.truncation 2⟩, ⟨20751,.neighbor⟩, ⟨21551,.truncation 2⟩, ⟨21809,.fallback⟩, ⟨29809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15750,.truncation 3⟩, ⟨16622,.neighbor⟩, ⟨16882,.truncation 3⟩, ⟨24497,.truncation 1⟩, ⟨24880,.neighbor⟩, ⟨25680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19572,.truncation 2⟩, ⟨21551,.neighbor⟩, ⟨21810,.truncation 2⟩, ⟨30609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15686,.truncation 3⟩, ⟨16882,.neighbor⟩, ⟨24497,.truncation 1⟩, ⟨25680,.neighbor⟩, ⟨26480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24497,.truncation 1⟩, ⟨26480,.neighbor⟩, ⟨26736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20751,21809)]
  | 1, true => [(21551,21809)]
  | _, _ => []

end Stage1744

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1743.overrides,Stage1743.pieces⟩,Stage1743.quadraticRuns⟩,Stage1743.fullRuns⟩, ⟨⟨⟨Stage1744.overrides,Stage1744.pieces⟩,Stage1744.quadraticRuns⟩,Stage1744.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1744 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4925 (ordinaryHeadBands% 4925,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1742 Rebate800OrdinaryScanReads1740To1742.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1742<headSlot k) (high : headSlot k≤1744) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1743 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1744 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1743=4925 by decide +kernel] at lower
  rw [show firstHeadScore 1744=4929 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4925≤k := lower.trans starts
  have beforeEnd : k<4937 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1742 1744
    Rebate800OrdinaryScanReads1740To1742.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1742To1744

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1744To1746

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1745

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31409,31669)]
  | 5 => [(31409,31661)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11929,.truncation 4⟩, ⟨20739,.truncation 2⟩, ⟨21801,.fallback⟩, ⟨29005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16606,.truncation 3⟩, ⟨24872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11929,.truncation 4⟩, ⟨19560,.truncation 2⟩, ⟨20739,.neighbor⟩, ⟨21539,.truncation 2⟩, ⟨21801,.fallback⟩, ⟨29805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15734,.truncation 3⟩, ⟨15736,.neighbor⟩, ⟨15737,.truncation 3⟩, ⟨15743,.neighbor⟩, ⟨15744,.truncation 3⟩, ⟨16606,.neighbor⟩, ⟨16870,.truncation 3⟩, ⟨24489,.truncation 1⟩, ⟨24872,.neighbor⟩, ⟨25672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19560,.truncation 2⟩, ⟨21539,.neighbor⟩, ⟨21802,.truncation 2⟩, ⟨30605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15675,.truncation 3⟩, ⟨15677,.neighbor⟩, ⟨15678,.truncation 3⟩, ⟨15679,.neighbor⟩, ⟨15681,.truncation 3⟩, ⟨16870,.neighbor⟩, ⟨24489,.truncation 1⟩, ⟨25672,.neighbor⟩, ⟨26472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24489,.truncation 1⟩, ⟨26472,.neighbor⟩, ⟨26731,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20739,21801)]
  | 1, true => [(21539,21801)]
  | _, _ => []

end Stage1745

namespace Stage1746

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31405,31665)]
  | 5 => [(31405,31657)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11911,.truncation 4⟩, ⟨20727,.truncation 2⟩, ⟨21791,.fallback⟩, ⟨29001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16590,.truncation 3⟩, ⟨24864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11909,.truncation 4⟩, ⟨19548,.truncation 2⟩, ⟨20727,.neighbor⟩, ⟨21527,.truncation 2⟩, ⟨21791,.fallback⟩, ⟨29801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15719,.truncation 3⟩, ⟨15721,.neighbor⟩, ⟨15724,.truncation 3⟩, ⟨15725,.neighbor⟩, ⟨15727,.truncation 3⟩, ⟨15730,.neighbor⟩, ⟨15731,.truncation 3⟩, ⟨16590,.neighbor⟩, ⟨16854,.truncation 3⟩, ⟨24481,.truncation 1⟩, ⟨24864,.neighbor⟩, ⟨25664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19548,.truncation 2⟩, ⟨21527,.neighbor⟩, ⟨21791,.truncation 2⟩, ⟨30601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15669,.truncation 3⟩, ⟨16854,.neighbor⟩, ⟨24481,.truncation 1⟩, ⟨25664,.neighbor⟩, ⟨26464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24481,.truncation 1⟩, ⟨26464,.neighbor⟩, ⟨26727,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20727,21791)]
  | 1, true => [(21527,21791)]
  | _, _ => []

end Stage1746

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1745.overrides,Stage1745.pieces⟩,Stage1745.quadraticRuns⟩,Stage1745.fullRuns⟩, ⟨⟨⟨Stage1746.overrides,Stage1746.pieces⟩,Stage1746.quadraticRuns⟩,Stage1746.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1746 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4933 (ordinaryHeadBands% 4933,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1744 Rebate800OrdinaryScanReads1742To1744.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1744<headSlot k) (high : headSlot k≤1746) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1745 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1746 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1745=4933 by decide +kernel] at lower
  rw [show firstHeadScore 1746=4937 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4933≤k := lower.trans starts
  have beforeEnd : k<4945 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1744 1746
    Rebate800OrdinaryScanReads1742To1744.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1744To1746

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1746To1748

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1747

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31401,31665)]
  | 5 => [(31401,31656)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11895,.truncation 4⟩, ⟨20715,.truncation 2⟩, ⟨21781,.fallback⟩, ⟨28997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16574,.truncation 3⟩, ⟨24856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11892,.truncation 4⟩, ⟨19536,.truncation 2⟩, ⟨20715,.neighbor⟩, ⟨21515,.truncation 2⟩, ⟨21780,.fallback⟩, ⟨29797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15710,.truncation 3⟩, ⟨15713,.neighbor⟩, ⟨15716,.truncation 3⟩, ⟨16574,.neighbor⟩, ⟨16842,.truncation 3⟩, ⟨24473,.truncation 1⟩, ⟨24856,.neighbor⟩, ⟨25656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19536,.truncation 2⟩, ⟨21515,.neighbor⟩, ⟨21781,.truncation 2⟩, ⟨30597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15653,.truncation 3⟩, ⟨16842,.neighbor⟩, ⟨24473,.truncation 1⟩, ⟨25656,.neighbor⟩, ⟨26456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24473,.truncation 1⟩, ⟨26456,.neighbor⟩, ⟨26720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20715,21781)]
  | 1, true => [(21515,21780)]
  | _, _ => []

end Stage1747

namespace Stage1748

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31397,31665)]
  | 5 => [(31397,31656)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11877,.truncation 4⟩, ⟨20703,.truncation 2⟩, ⟨21773,.fallback⟩, ⟨28993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16558,.truncation 3⟩, ⟨24848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11876,.truncation 4⟩, ⟨19524,.truncation 2⟩, ⟨20703,.neighbor⟩, ⟨21503,.truncation 2⟩, ⟨21772,.fallback⟩, ⟨29793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15701,.truncation 3⟩, ⟨16558,.neighbor⟩, ⟨16830,.truncation 3⟩, ⟨24465,.truncation 1⟩, ⟨24848,.neighbor⟩, ⟨25648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19524,.truncation 2⟩, ⟨21503,.neighbor⟩, ⟨21773,.truncation 2⟩, ⟨30593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15638,.truncation 3⟩, ⟨16830,.neighbor⟩, ⟨24465,.truncation 1⟩, ⟨25648,.neighbor⟩, ⟨26448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24465,.truncation 1⟩, ⟨26448,.neighbor⟩, ⟨26714,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20703,21773)]
  | 1, true => [(21503,21772)]
  | _, _ => []

end Stage1748

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1747.overrides,Stage1747.pieces⟩,Stage1747.quadraticRuns⟩,Stage1747.fullRuns⟩, ⟨⟨⟨Stage1748.overrides,Stage1748.pieces⟩,Stage1748.quadraticRuns⟩,Stage1748.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1748 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4941 (ordinaryHeadBands% 4941,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1746 Rebate800OrdinaryScanReads1744To1746.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1746<headSlot k) (high : headSlot k≤1748) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1747 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1748 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1747=4941 by decide +kernel] at lower
  rw [show firstHeadScore 1748=4945 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4941≤k := lower.trans starts
  have beforeEnd : k<4953 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1746 1748
    Rebate800OrdinaryScanReads1744To1746.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1746To1748

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1748To1750

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1749

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31393,31661)]
  | 5 => [(31393,31653)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11858,.truncation 4⟩, ⟨20691,.truncation 2⟩, ⟨21763,.fallback⟩, ⟨28989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16542,.truncation 3⟩, ⟨24840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11857,.truncation 4⟩, ⟨19512,.truncation 2⟩, ⟨20691,.neighbor⟩, ⟨21491,.truncation 2⟩, ⟨21763,.fallback⟩, ⟨29789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15686,.truncation 3⟩, ⟨16542,.neighbor⟩, ⟨16814,.truncation 3⟩, ⟨24457,.truncation 1⟩, ⟨24840,.neighbor⟩, ⟨25640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19512,.truncation 2⟩, ⟨21491,.neighbor⟩, ⟨21763,.truncation 2⟩, ⟨30589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15622,.truncation 3⟩, ⟨15625,.neighbor⟩, ⟨15626,.truncation 3⟩, ⟨15628,.neighbor⟩, ⟨15629,.truncation 3⟩, ⟨16814,.neighbor⟩, ⟨24457,.truncation 1⟩, ⟨25640,.neighbor⟩, ⟨26440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24457,.truncation 1⟩, ⟨26440,.neighbor⟩, ⟨26710,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20691,21763)]
  | 1, true => [(21491,21763)]
  | _, _ => []

end Stage1749

namespace Stage1750

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31389,31660)]
  | 5 => [(31389,31652)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11842,.truncation 4⟩, ⟨20679,.truncation 2⟩, ⟨21752,.fallback⟩, ⟨28985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16526,.truncation 3⟩, ⟨24832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11840,.truncation 4⟩, ⟨19500,.truncation 2⟩, ⟨20679,.neighbor⟩, ⟨21479,.truncation 2⟩, ⟨21752,.fallback⟩, ⟨29785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15676,.truncation 3⟩, ⟨15677,.neighbor⟩, ⟨15681,.truncation 3⟩, ⟨16526,.neighbor⟩, ⟨16801,.truncation 3⟩, ⟨24449,.truncation 1⟩, ⟨24832,.neighbor⟩, ⟨25632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19500,.truncation 2⟩, ⟨21479,.neighbor⟩, ⟨21753,.truncation 2⟩, ⟨30585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15616,.truncation 3⟩, ⟨15617,.neighbor⟩, ⟨15618,.truncation 3⟩, ⟨16801,.neighbor⟩, ⟨24449,.truncation 1⟩, ⟨25632,.neighbor⟩, ⟨26432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24449,.truncation 1⟩, ⟨26432,.neighbor⟩, ⟨26704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20679,21752)]
  | 1, true => [(21479,21752)]
  | _, _ => []

end Stage1750

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1749.overrides,Stage1749.pieces⟩,Stage1749.quadraticRuns⟩,Stage1749.fullRuns⟩, ⟨⟨⟨Stage1750.overrides,Stage1750.pieces⟩,Stage1750.quadraticRuns⟩,Stage1750.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1750 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4949 (ordinaryHeadBands% 4949,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1748 Rebate800OrdinaryScanReads1746To1748.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1748<headSlot k) (high : headSlot k≤1750) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1749 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1750 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1749=4949 by decide +kernel] at lower
  rw [show firstHeadScore 1750=4953 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4949≤k := lower.trans starts
  have beforeEnd : k<4961 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1748 1750
    Rebate800OrdinaryScanReads1746To1748.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1748To1750

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1750To1752

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1751

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31385,31660)]
  | 5 => [(31385,31651)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11825,.truncation 4⟩, ⟨20667,.truncation 2⟩, ⟨21744,.fallback⟩, ⟨28981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16510,.truncation 3⟩, ⟨24824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11823,.truncation 4⟩, ⟨19488,.truncation 2⟩, ⟨20667,.neighbor⟩, ⟨21467,.truncation 2⟩, ⟨21744,.fallback⟩, ⟨29781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15669,.truncation 3⟩, ⟨16510,.neighbor⟩, ⟨16789,.truncation 3⟩, ⟨24441,.truncation 1⟩, ⟨24824,.neighbor⟩, ⟨25624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19488,.truncation 2⟩, ⟨21467,.neighbor⟩, ⟨21745,.truncation 2⟩, ⟨30581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15605,.truncation 3⟩, ⟨16789,.neighbor⟩, ⟨24441,.truncation 1⟩, ⟨25624,.neighbor⟩, ⟨26424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24441,.truncation 1⟩, ⟨26424,.neighbor⟩, ⟨26698,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20667,21744)]
  | 1, true => [(21467,21744)]
  | _, _ => []

end Stage1751

namespace Stage1752

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31381,31657)]
  | 5 => [(31381,31649)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11806,.truncation 4⟩, ⟨20655,.truncation 2⟩, ⟨21735,.fallback⟩, ⟨28977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16494,.truncation 3⟩, ⟨24816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11805,.truncation 4⟩, ⟨19476,.truncation 2⟩, ⟨20655,.neighbor⟩, ⟨21455,.truncation 2⟩, ⟨21735,.fallback⟩, ⟨29777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15654,.truncation 3⟩, ⟨16494,.neighbor⟩, ⟨16774,.truncation 3⟩, ⟨24433,.truncation 1⟩, ⟨24816,.neighbor⟩, ⟨25616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19476,.truncation 2⟩, ⟨21455,.neighbor⟩, ⟨21735,.truncation 2⟩, ⟨30577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15590,.truncation 3⟩, ⟨15598,.neighbor⟩, ⟨15599,.truncation 3⟩, ⟨16774,.neighbor⟩, ⟨24433,.truncation 1⟩, ⟨25616,.neighbor⟩, ⟨26416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24433,.truncation 1⟩, ⟨26416,.neighbor⟩, ⟨26694,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20655,21735)]
  | 1, true => [(21455,21735)]
  | _, _ => []

end Stage1752

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1751.overrides,Stage1751.pieces⟩,Stage1751.quadraticRuns⟩,Stage1751.fullRuns⟩, ⟨⟨⟨Stage1752.overrides,Stage1752.pieces⟩,Stage1752.quadraticRuns⟩,Stage1752.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1752 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4957 (ordinaryHeadBands% 4957,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1750 Rebate800OrdinaryScanReads1748To1750.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1750<headSlot k) (high : headSlot k≤1752) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1751 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1752 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1751=4957 by decide +kernel] at lower
  rw [show firstHeadScore 1752=4961 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4957≤k := lower.trans starts
  have beforeEnd : k<4969 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1750 1752
    Rebate800OrdinaryScanReads1748To1750.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1750To1752

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1752To1754

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1753

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31377,31656)]
  | 5 => [(31377,31647)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11789,.truncation 4⟩, ⟨20643,.truncation 2⟩, ⟨21724,.fallback⟩, ⟨28973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16478,.truncation 3⟩, ⟨24808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11787,.truncation 4⟩, ⟨19464,.truncation 2⟩, ⟨20643,.neighbor⟩, ⟨21443,.truncation 2⟩, ⟨21723,.fallback⟩, ⟨29773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15638,.truncation 3⟩, ⟨15639,.neighbor⟩, ⟨15640,.truncation 3⟩, ⟨16478,.neighbor⟩, ⟨16761,.truncation 3⟩, ⟨24425,.truncation 1⟩, ⟨24808,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19464,.truncation 2⟩, ⟨21443,.neighbor⟩, ⟨21724,.truncation 2⟩, ⟨30573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15575,.truncation 3⟩, ⟨15583,.neighbor⟩, ⟨15584,.truncation 3⟩, ⟨16761,.neighbor⟩, ⟨24425,.truncation 1⟩, ⟨25608,.neighbor⟩, ⟨26408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24425,.truncation 1⟩, ⟨26408,.neighbor⟩, ⟨26688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20643,21724)]
  | 1, true => [(21443,21723)]
  | _, _ => []

end Stage1753

namespace Stage1754

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31373,31656)]
  | 5 => [(31373,31647)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11773,.truncation 4⟩, ⟨20631,.truncation 2⟩, ⟨21716,.fallback⟩, ⟨28969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16462,.truncation 3⟩, ⟨24800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11771,.truncation 4⟩, ⟨19452,.truncation 2⟩, ⟨20631,.neighbor⟩, ⟨21431,.truncation 2⟩, ⟨21715,.fallback⟩, ⟨29769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15622,.truncation 3⟩, ⟨15623,.neighbor⟩, ⟨15624,.truncation 3⟩, ⟨15625,.neighbor⟩, ⟨15626,.truncation 3⟩, ⟨15628,.neighbor⟩, ⟨15629,.truncation 3⟩, ⟨16462,.neighbor⟩, ⟨16749,.truncation 3⟩, ⟨24417,.truncation 1⟩, ⟨24800,.neighbor⟩, ⟨25600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19452,.truncation 2⟩, ⟨21431,.neighbor⟩, ⟨21716,.truncation 2⟩, ⟨30569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15558,.truncation 3⟩, ⟨15561,.neighbor⟩, ⟨15565,.truncation 3⟩, ⟨15566,.neighbor⟩, ⟨15567,.truncation 3⟩, ⟨16749,.neighbor⟩, ⟨24417,.truncation 1⟩, ⟨25600,.neighbor⟩, ⟨26400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24417,.truncation 1⟩, ⟨26400,.neighbor⟩, ⟨26681,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20631,21716)]
  | 1, true => [(21431,21715)]
  | _, _ => []

end Stage1754

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1753.overrides,Stage1753.pieces⟩,Stage1753.quadraticRuns⟩,Stage1753.fullRuns⟩, ⟨⟨⟨Stage1754.overrides,Stage1754.pieces⟩,Stage1754.quadraticRuns⟩,Stage1754.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1754 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4965 (ordinaryHeadBands% 4965,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1752 Rebate800OrdinaryScanReads1750To1752.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1752<headSlot k) (high : headSlot k≤1754) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1753 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1754 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1753=4965 by decide +kernel] at lower
  rw [show firstHeadScore 1754=4969 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4965≤k := lower.trans starts
  have beforeEnd : k<4977 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1752 1754
    Rebate800OrdinaryScanReads1750To1752.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1752To1754

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1754To1756

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1755

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31369,31653)]
  | 5 => [(31369,31645)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11753,.truncation 4⟩, ⟨20619,.truncation 2⟩, ⟨21707,.fallback⟩, ⟨28965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16446,.truncation 3⟩, ⟨24792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11753,.truncation 4⟩, ⟨19440,.truncation 2⟩, ⟨20619,.neighbor⟩, ⟨21419,.truncation 2⟩, ⟨21707,.fallback⟩, ⟨29765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15620,.truncation 3⟩, ⟨16446,.neighbor⟩, ⟨16734,.truncation 3⟩, ⟨24409,.truncation 1⟩, ⟨24792,.neighbor⟩, ⟨25592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19440,.truncation 2⟩, ⟨21419,.neighbor⟩, ⟨21707,.truncation 2⟩, ⟨30565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15555,.truncation 3⟩, ⟨16734,.neighbor⟩, ⟨24409,.truncation 1⟩, ⟨25592,.neighbor⟩, ⟨26392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24409,.truncation 1⟩, ⟨26392,.neighbor⟩, ⟨26677,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20619,21707)]
  | 1, true => [(21419,21707)]
  | _, _ => []

end Stage1755

namespace Stage1756

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31365,31651)]
  | 5 => [(31365,31642)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11737,.truncation 4⟩, ⟨20607,.truncation 2⟩, ⟨21695,.fallback⟩, ⟨28961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16430,.truncation 3⟩, ⟨24784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11734,.truncation 4⟩, ⟨19428,.truncation 2⟩, ⟨20607,.neighbor⟩, ⟨21407,.truncation 2⟩, ⟨21695,.fallback⟩, ⟨29761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15606,.truncation 3⟩, ⟨16430,.neighbor⟩, ⟨16720,.truncation 3⟩, ⟨24401,.truncation 1⟩, ⟨24784,.neighbor⟩, ⟨25584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19428,.truncation 2⟩, ⟨21407,.neighbor⟩, ⟨21696,.truncation 2⟩, ⟨30561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15542,.truncation 3⟩, ⟨16720,.neighbor⟩, ⟨24401,.truncation 1⟩, ⟨25584,.neighbor⟩, ⟨26384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24401,.truncation 1⟩, ⟨26384,.neighbor⟩, ⟨26672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20607,21695)]
  | 1, true => [(21407,21695)]
  | _, _ => []

end Stage1756

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1755.overrides,Stage1755.pieces⟩,Stage1755.quadraticRuns⟩,Stage1755.fullRuns⟩, ⟨⟨⟨Stage1756.overrides,Stage1756.pieces⟩,Stage1756.quadraticRuns⟩,Stage1756.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1756 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4973 (ordinaryHeadBands% 4973,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1754 Rebate800OrdinaryScanReads1752To1754.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1754<headSlot k) (high : headSlot k≤1756) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1755 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1756 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1755=4973 by decide +kernel] at lower
  rw [show firstHeadScore 1756=4977 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4973≤k := lower.trans starts
  have beforeEnd : k<4985 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1754 1756
    Rebate800OrdinaryScanReads1752To1754.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1754To1756

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1756To1758

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1757

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31361,31651)]
  | 5 => [(31361,31642)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11720,.truncation 4⟩, ⟨20595,.truncation 2⟩, ⟨21687,.fallback⟩, ⟨28957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16414,.truncation 3⟩, ⟨24776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11718,.truncation 4⟩, ⟨19416,.truncation 2⟩, ⟨20595,.neighbor⟩, ⟨21395,.truncation 2⟩, ⟨21687,.fallback⟩, ⟨29757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15590,.truncation 3⟩, ⟨15594,.neighbor⟩, ⟨15595,.truncation 3⟩, ⟨15596,.neighbor⟩, ⟨15597,.truncation 3⟩, ⟨15598,.neighbor⟩, ⟨15599,.truncation 3⟩, ⟨16414,.neighbor⟩, ⟨16708,.truncation 3⟩, ⟨24393,.truncation 1⟩, ⟨24776,.neighbor⟩, ⟨25576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19416,.truncation 2⟩, ⟨21395,.neighbor⟩, ⟨21688,.truncation 2⟩, ⟨30557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15526,.truncation 3⟩, ⟨15529,.neighbor⟩, ⟨15530,.truncation 3⟩, ⟨15531,.neighbor⟩, ⟨15532,.truncation 3⟩, ⟨16708,.neighbor⟩, ⟨24393,.truncation 1⟩, ⟨25576,.neighbor⟩, ⟨26376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24393,.truncation 1⟩, ⟨26376,.neighbor⟩, ⟨26665,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20595,21687)]
  | 1, true => [(21395,21687)]
  | _, _ => []

end Stage1757

namespace Stage1758

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31357,31649)]
  | 5 => [(31357,31641)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11701,.truncation 4⟩, ⟨20583,.truncation 2⟩, ⟨21679,.fallback⟩, ⟨28953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16398,.truncation 3⟩, ⟨24768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11701,.truncation 4⟩, ⟨19404,.truncation 2⟩, ⟨20583,.neighbor⟩, ⟨21383,.truncation 2⟩, ⟨21678,.fallback⟩, ⟨29753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15578,.truncation 3⟩, ⟨15580,.neighbor⟩, ⟨15582,.truncation 3⟩, ⟨15583,.neighbor⟩, ⟨15584,.truncation 3⟩, ⟨15587,.neighbor⟩, ⟨15588,.truncation 3⟩, ⟨16398,.neighbor⟩, ⟨16694,.truncation 3⟩, ⟨24385,.truncation 1⟩, ⟨24768,.neighbor⟩, ⟨25568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19404,.truncation 2⟩, ⟨21383,.neighbor⟩, ⟨21679,.truncation 2⟩, ⟨30553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15511,.truncation 3⟩, ⟨16694,.neighbor⟩, ⟨24385,.truncation 1⟩, ⟨25568,.neighbor⟩, ⟨26368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24385,.truncation 1⟩, ⟨26368,.neighbor⟩, ⟨26661,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20583,21679)]
  | 1, true => [(21383,21678)]
  | _, _ => []

end Stage1758

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1757.overrides,Stage1757.pieces⟩,Stage1757.quadraticRuns⟩,Stage1757.fullRuns⟩, ⟨⟨⟨Stage1758.overrides,Stage1758.pieces⟩,Stage1758.quadraticRuns⟩,Stage1758.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1758 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4981 (ordinaryHeadBands% 4981,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1756 Rebate800OrdinaryScanReads1754To1756.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1756<headSlot k) (high : headSlot k≤1758) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1757 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1758 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1757=4981 by decide +kernel] at lower
  rw [show firstHeadScore 1758=4985 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4981≤k := lower.trans starts
  have beforeEnd : k<4993 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1756 1758
    Rebate800OrdinaryScanReads1754To1756.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1756To1758

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1758To1760

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1759

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31353,31647)]
  | 5 => [(31353,31638)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11684,.truncation 4⟩, ⟨20571,.truncation 2⟩, ⟨21667,.fallback⟩, ⟨28949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16382,.truncation 3⟩, ⟨24760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11682,.truncation 4⟩, ⟨19392,.truncation 2⟩, ⟨20571,.neighbor⟩, ⟨21371,.truncation 2⟩, ⟨21667,.fallback⟩, ⟨29749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15565,.truncation 3⟩, ⟨15566,.neighbor⟩, ⟨15570,.truncation 3⟩, ⟨15572,.neighbor⟩, ⟨15573,.truncation 3⟩, ⟨16382,.neighbor⟩, ⟨16680,.truncation 3⟩, ⟨24377,.truncation 1⟩, ⟨24760,.neighbor⟩, ⟨25560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19392,.truncation 2⟩, ⟨21371,.neighbor⟩, ⟨21668,.truncation 2⟩, ⟨30549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15499,.truncation 3⟩, ⟨15501,.neighbor⟩, ⟨15503,.truncation 3⟩, ⟨15505,.neighbor⟩, ⟨15509,.truncation 3⟩, ⟨16680,.neighbor⟩, ⟨24377,.truncation 1⟩, ⟨25560,.neighbor⟩, ⟨26360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24377,.truncation 1⟩, ⟨26360,.neighbor⟩, ⟨26656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20571,21667)]
  | 1, true => [(21371,21667)]
  | _, _ => []

end Stage1759

namespace Stage1760

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31349,31647)]
  | 5 => [(31349,31638)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11668,.truncation 4⟩, ⟨20559,.truncation 2⟩, ⟨21659,.fallback⟩, ⟨28945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16366,.truncation 3⟩, ⟨24752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11666,.truncation 4⟩, ⟨19381,.truncation 2⟩, ⟨20559,.neighbor⟩, ⟨21359,.truncation 2⟩, ⟨21658,.fallback⟩, ⟨29745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15556,.truncation 3⟩, ⟨16366,.neighbor⟩, ⟨16668,.truncation 3⟩, ⟨24369,.truncation 1⟩, ⟨24752,.neighbor⟩, ⟨25552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19380,.truncation 2⟩, ⟨21359,.neighbor⟩, ⟨21659,.truncation 2⟩, ⟨30545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15493,.truncation 3⟩, ⟨16668,.neighbor⟩, ⟨24369,.truncation 1⟩, ⟨25552,.neighbor⟩, ⟨26352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24369,.truncation 1⟩, ⟨26352,.neighbor⟩, ⟨26648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20559,21659)]
  | 1, true => [(21359,21658)]
  | _, _ => []

end Stage1760

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1759.overrides,Stage1759.pieces⟩,Stage1759.quadraticRuns⟩,Stage1759.fullRuns⟩, ⟨⟨⟨Stage1760.overrides,Stage1760.pieces⟩,Stage1760.quadraticRuns⟩,Stage1760.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1760 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4989 (ordinaryHeadBands% 4989,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1758 Rebate800OrdinaryScanReads1756To1758.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1758<headSlot k) (high : headSlot k≤1760) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1759 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1760 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1759=4989 by decide +kernel] at lower
  rw [show firstHeadScore 1760=4993 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4989≤k := lower.trans starts
  have beforeEnd : k<5001 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1758 1760
    Rebate800OrdinaryScanReads1756To1758.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1758To1760

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1760To1762

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1761

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31345,31645)]
  | 5 => [(31345,31637)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11649,.truncation 4⟩, ⟨20547,.truncation 2⟩, ⟨21651,.fallback⟩, ⟨28941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16350,.truncation 3⟩, ⟨24744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11649,.truncation 4⟩, ⟨19369,.truncation 2⟩, ⟨20547,.neighbor⟩, ⟨21347,.truncation 2⟩, ⟨21650,.fallback⟩, ⟨29741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15543,.truncation 3⟩, ⟨16350,.neighbor⟩, ⟨16654,.truncation 3⟩, ⟨24361,.truncation 1⟩, ⟨24744,.neighbor⟩, ⟨25544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19369,.truncation 2⟩, ⟨21347,.neighbor⟩, ⟨21651,.truncation 2⟩, ⟨30541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15478,.truncation 3⟩, ⟨16654,.neighbor⟩, ⟨24361,.truncation 1⟩, ⟨25544,.neighbor⟩, ⟨26344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24361,.truncation 1⟩, ⟨26344,.neighbor⟩, ⟨26644,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20547,21651)]
  | 1, true => [(21347,21650)]
  | _, _ => []

end Stage1761

namespace Stage1762

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31341,31642)]
  | 5 => [(31341,31633)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11632,.truncation 4⟩, ⟨20535,.truncation 2⟩, ⟨21639,.fallback⟩, ⟨28937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16334,.truncation 3⟩, ⟨24736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11629,.truncation 4⟩, ⟨19357,.truncation 2⟩, ⟨20535,.neighbor⟩, ⟨21335,.truncation 2⟩, ⟨21639,.fallback⟩, ⟨29737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15528,.truncation 3⟩, ⟨15529,.neighbor⟩, ⟨15533,.truncation 3⟩, ⟨15537,.neighbor⟩, ⟨15538,.truncation 3⟩, ⟨16334,.neighbor⟩, ⟨16639,.truncation 3⟩, ⟨24353,.truncation 1⟩, ⟨24736,.neighbor⟩, ⟨25536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19357,.truncation 2⟩, ⟨21335,.neighbor⟩, ⟨21639,.truncation 2⟩, ⟨30537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15463,.truncation 3⟩, ⟨15464,.neighbor⟩, ⟨15469,.truncation 3⟩, ⟨15470,.neighbor⟩, ⟨15471,.truncation 3⟩, ⟨16639,.neighbor⟩, ⟨24353,.truncation 1⟩, ⟨25536,.neighbor⟩, ⟨26336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24353,.truncation 1⟩, ⟨26336,.neighbor⟩, ⟨26640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20535,21639)]
  | 1, true => [(21335,21639)]
  | _, _ => []

end Stage1762

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1761.overrides,Stage1761.pieces⟩,Stage1761.quadraticRuns⟩,Stage1761.fullRuns⟩, ⟨⟨⟨Stage1762.overrides,Stage1762.pieces⟩,Stage1762.quadraticRuns⟩,Stage1762.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1762 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4997 (ordinaryHeadBands% 4997,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1760 Rebate800OrdinaryScanReads1758To1760.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1760<headSlot k) (high : headSlot k≤1762) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1761 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1762 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1761=4997 by decide +kernel] at lower
  rw [show firstHeadScore 1762=5001 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4997≤k := lower.trans starts
  have beforeEnd : k<5009 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1760 1762
    Rebate800OrdinaryScanReads1758To1760.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1760To1762

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1762To1764

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1763

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31337,31642)]
  | 5 => [(31337,31633)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11615,.truncation 4⟩, ⟨20523,.truncation 2⟩, ⟨21630,.fallback⟩, ⟨28933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16318,.truncation 3⟩, ⟨24728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11613,.truncation 4⟩, ⟨19345,.truncation 2⟩, ⟨20523,.neighbor⟩, ⟨21323,.truncation 2⟩, ⟨21630,.fallback⟩, ⟨29733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15512,.truncation 3⟩, ⟨15513,.neighbor⟩, ⟨15514,.truncation 3⟩, ⟨15515,.neighbor⟩, ⟨15522,.truncation 3⟩, ⟨15523,.neighbor⟩, ⟨15524,.truncation 3⟩, ⟨16318,.neighbor⟩, ⟨16627,.truncation 3⟩, ⟨24345,.truncation 1⟩, ⟨24728,.neighbor⟩, ⟨25528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19345,.truncation 2⟩, ⟨21323,.neighbor⟩, ⟨21631,.truncation 2⟩, ⟨30533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15453,.truncation 3⟩, ⟨15454,.neighbor⟩, ⟨15456,.truncation 3⟩, ⟨15457,.neighbor⟩, ⟨15461,.truncation 3⟩, ⟨16627,.neighbor⟩, ⟨24345,.truncation 1⟩, ⟨25528,.neighbor⟩, ⟨26328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24345,.truncation 1⟩, ⟨26328,.neighbor⟩, ⟨26632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20523,21630)]
  | 1, true => [(21323,21630)]
  | _, _ => []

end Stage1763

namespace Stage1764

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31333,31641)]
  | 5 => [(31333,31633)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11597,.truncation 4⟩, ⟨20511,.truncation 2⟩, ⟨21622,.fallback⟩, ⟨28929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16302,.truncation 3⟩, ⟨24720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11597,.truncation 4⟩, ⟨19333,.truncation 2⟩, ⟨20511,.neighbor⟩, ⟨21311,.truncation 2⟩, ⟨21621,.fallback⟩, ⟨29729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15509,.truncation 3⟩, ⟨16302,.neighbor⟩, ⟨16614,.truncation 3⟩, ⟨24337,.truncation 1⟩, ⟨24720,.neighbor⟩, ⟨25520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19333,.truncation 2⟩, ⟨21311,.neighbor⟩, ⟨21623,.truncation 2⟩, ⟨30529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15445,.truncation 3⟩, ⟨16614,.neighbor⟩, ⟨24337,.truncation 1⟩, ⟨25520,.neighbor⟩, ⟨26320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24337,.truncation 1⟩, ⟨26320,.neighbor⟩, ⟨26628,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20511,21622)]
  | 1, true => [(21311,21621)]
  | _, _ => []

end Stage1764

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1763.overrides,Stage1763.pieces⟩,Stage1763.quadraticRuns⟩,Stage1763.fullRuns⟩, ⟨⟨⟨Stage1764.overrides,Stage1764.pieces⟩,Stage1764.quadraticRuns⟩,Stage1764.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1764 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5005 (ordinaryHeadBands% 5005,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1762 Rebate800OrdinaryScanReads1760To1762.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1762<headSlot k) (high : headSlot k≤1764) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1763 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1764 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1763=5005 by decide +kernel] at lower
  rw [show firstHeadScore 1764=5009 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5005≤k := lower.trans starts
  have beforeEnd : k<5017 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1762 1764
    Rebate800OrdinaryScanReads1760To1762.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1762To1764

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1764To1766

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1765

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31329,31638)]
  | 5 => [(31329,31629)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11579,.truncation 4⟩, ⟨20499,.truncation 2⟩, ⟨21611,.fallback⟩, ⟨28925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16286,.truncation 3⟩, ⟨24712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11577,.truncation 4⟩, ⟨19321,.truncation 2⟩, ⟨20499,.neighbor⟩, ⟨21299,.truncation 2⟩, ⟨21611,.fallback⟩, ⟨29725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15494,.truncation 3⟩, ⟨16286,.neighbor⟩, ⟨16599,.truncation 3⟩, ⟨24329,.truncation 1⟩, ⟨24712,.neighbor⟩, ⟨25512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19321,.truncation 2⟩, ⟨21299,.neighbor⟩, ⟨21611,.truncation 2⟩, ⟨30525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15429,.truncation 3⟩, ⟨16599,.neighbor⟩, ⟨24329,.truncation 1⟩, ⟨25512,.neighbor⟩, ⟨26312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24329,.truncation 1⟩, ⟨26312,.neighbor⟩, ⟨26623,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20499,21611)]
  | 1, true => [(21299,21611)]
  | _, _ => []

end Stage1765

namespace Stage1766

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31325,31638)]
  | 5 => [(31325,31628)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11563,.truncation 4⟩, ⟨20487,.truncation 2⟩, ⟨21602,.fallback⟩, ⟨28921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16270,.truncation 3⟩, ⟨24704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11560,.truncation 4⟩, ⟨19309,.truncation 2⟩, ⟨20487,.neighbor⟩, ⟨21287,.truncation 2⟩, ⟨21601,.fallback⟩, ⟨29721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15480,.truncation 3⟩, ⟨15481,.neighbor⟩, ⟨15482,.truncation 3⟩, ⟨15483,.neighbor⟩, ⟨15485,.truncation 3⟩, ⟨16270,.neighbor⟩, ⟨16587,.truncation 3⟩, ⟨24321,.truncation 1⟩, ⟨24704,.neighbor⟩, ⟨25504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19309,.truncation 2⟩, ⟨21287,.neighbor⟩, ⟨21602,.truncation 2⟩, ⟨30521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15415,.truncation 3⟩, ⟨15416,.neighbor⟩, ⟨15417,.truncation 3⟩, ⟨15418,.neighbor⟩, ⟨15419,.truncation 3⟩, ⟨15421,.neighbor⟩, ⟨15422,.truncation 3⟩, ⟨16587,.neighbor⟩, ⟨24321,.truncation 1⟩, ⟨25504,.neighbor⟩, ⟨26304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24321,.truncation 1⟩, ⟨26304,.neighbor⟩, ⟨26616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20487,21602)]
  | 1, true => [(21287,21601)]
  | _, _ => []

end Stage1766

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1765.overrides,Stage1765.pieces⟩,Stage1765.quadraticRuns⟩,Stage1765.fullRuns⟩, ⟨⟨⟨Stage1766.overrides,Stage1766.pieces⟩,Stage1766.quadraticRuns⟩,Stage1766.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1766 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5013 (ordinaryHeadBands% 5013,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1764 Rebate800OrdinaryScanReads1762To1764.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1764<headSlot k) (high : headSlot k≤1766) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1765 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1766 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1765=5013 by decide +kernel] at lower
  rw [show firstHeadScore 1766=5017 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5013≤k := lower.trans starts
  have beforeEnd : k<5025 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1764 1766
    Rebate800OrdinaryScanReads1762To1764.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1764To1766

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1766To1768

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1767

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31321,31637)]
  | 5 => [(31321,31628)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11545,.truncation 4⟩, ⟨20475,.truncation 2⟩, ⟨21594,.fallback⟩, ⟨28917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16254,.truncation 3⟩, ⟨24696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11544,.truncation 4⟩, ⟨19297,.truncation 2⟩, ⟨20475,.neighbor⟩, ⟨21275,.truncation 2⟩, ⟨21593,.fallback⟩, ⟨29717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15476,.truncation 3⟩, ⟨16254,.neighbor⟩, ⟨16574,.truncation 3⟩, ⟨24313,.truncation 1⟩, ⟨24696,.neighbor⟩, ⟨25496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19297,.truncation 2⟩, ⟨21275,.neighbor⟩, ⟨21594,.truncation 2⟩, ⟨30517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15413,.truncation 3⟩, ⟨16574,.neighbor⟩, ⟨24313,.truncation 1⟩, ⟨25496,.neighbor⟩, ⟨26296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24313,.truncation 1⟩, ⟨26296,.neighbor⟩, ⟨26611,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20475,21594)]
  | 1, true => [(21275,21593)]
  | _, _ => []

end Stage1767

namespace Stage1768

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31317,31634)]
  | 5 => [(31317,31625)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11526,.truncation 4⟩, ⟨20463,.truncation 2⟩, ⟨21583,.fallback⟩, ⟨28913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16238,.truncation 3⟩, ⟨24688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11525,.truncation 4⟩, ⟨19285,.truncation 2⟩, ⟨20463,.neighbor⟩, ⟨21263,.truncation 2⟩, ⟨21583,.fallback⟩, ⟨29713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15462,.truncation 3⟩, ⟨16238,.neighbor⟩, ⟨16559,.truncation 3⟩, ⟨24305,.truncation 1⟩, ⟨24688,.neighbor⟩, ⟨25488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19285,.truncation 2⟩, ⟨21263,.neighbor⟩, ⟨21583,.truncation 2⟩, ⟨30513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15397,.truncation 3⟩, ⟨16559,.neighbor⟩, ⟨24305,.truncation 1⟩, ⟨25488,.neighbor⟩, ⟨26288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24305,.truncation 1⟩, ⟨26288,.neighbor⟩, ⟨26607,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20463,21583)]
  | 1, true => [(21263,21583)]
  | _, _ => []

end Stage1768

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1767.overrides,Stage1767.pieces⟩,Stage1767.quadraticRuns⟩,Stage1767.fullRuns⟩, ⟨⟨⟨Stage1768.overrides,Stage1768.pieces⟩,Stage1768.quadraticRuns⟩,Stage1768.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1768.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5021 (ordinaryHeadBands% 5021,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1766 Rebate800OrdinaryScanReads1764To1766.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1766<headSlot k) (high : headSlot k≤1768) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1767 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1768 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1767=5021 by decide +kernel] at lower
  rw [show firstHeadScore 1768=5025 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5021≤k := lower.trans starts
  have beforeEnd : k<5033 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1766 1768
    Rebate800OrdinaryScanReads1764To1766.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1766To1768

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1736To1768

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1736 1768 Rebate800OrdinaryBoundary1736.packed Rebate800OrdinaryBoundary1768.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1736To1738.block).append Rebate800OrdinaryScanReads1738To1740.block).append Rebate800OrdinaryScanReads1740To1742.block).append Rebate800OrdinaryScanReads1742To1744.block).append Rebate800OrdinaryScanReads1744To1746.block).append Rebate800OrdinaryScanReads1746To1748.block).append Rebate800OrdinaryScanReads1748To1750.block).append Rebate800OrdinaryScanReads1750To1752.block).append Rebate800OrdinaryScanReads1752To1754.block).append Rebate800OrdinaryScanReads1754To1756.block).append Rebate800OrdinaryScanReads1756To1758.block).append Rebate800OrdinaryScanReads1758To1760.block).append Rebate800OrdinaryScanReads1760To1762.block).append Rebate800OrdinaryScanReads1762To1764.block).append Rebate800OrdinaryScanReads1764To1766.block).append Rebate800OrdinaryScanReads1766To1768.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1736To1768
