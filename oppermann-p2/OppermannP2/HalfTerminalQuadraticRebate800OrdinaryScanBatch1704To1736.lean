import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1704
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1736

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1704To1706

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1705

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31569,31725)]
  | 5 => [(31569,31719)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12629,.truncation 4⟩, ⟨21219,.truncation 2⟩, ⟨22179,.fallback⟩, ⟨29165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17246,.truncation 3⟩, ⟨25192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12627,.truncation 4⟩, ⟨20040,.truncation 2⟩, ⟨21219,.neighbor⟩, ⟨22019,.truncation 2⟩, ⟨22179,.fallback⟩, ⟨29965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16228,.truncation 3⟩, ⟨17246,.neighbor⟩, ⟨17406,.truncation 3⟩, ⟨24809,.truncation 1⟩, ⟨25192,.neighbor⟩, ⟨25992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20040,.truncation 2⟩, ⟨22019,.neighbor⟩, ⟨22179,.truncation 2⟩, ⟨30765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16167,.truncation 3⟩, ⟨16168,.neighbor⟩, ⟨16174,.truncation 3⟩, ⟨16175,.neighbor⟩, ⟨16176,.truncation 3⟩, ⟨16178,.neighbor⟩, ⟨16179,.truncation 3⟩, ⟨17406,.neighbor⟩, ⟨24809,.truncation 1⟩, ⟨25992,.neighbor⟩, ⟨26792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20040,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24809,.truncation 1⟩, ⟨26792,.neighbor⟩, ⟨26951,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21219,22179)]
  | 1, true => [(22019,22179)]
  | _, _ => []

end Stage1705

namespace Stage1706

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31565,31725)]
  | 5 => [(31565,31718)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12612,.truncation 4⟩, ⟨21207,.truncation 2⟩, ⟨22169,.fallback⟩, ⟨29161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17230,.truncation 3⟩, ⟨25184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12610,.truncation 4⟩, ⟨20028,.truncation 2⟩, ⟨21207,.neighbor⟩, ⟨22007,.truncation 2⟩, ⟨22168,.fallback⟩, ⟨29961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16214,.truncation 3⟩, ⟨17230,.neighbor⟩, ⟨17394,.truncation 3⟩, ⟨24801,.truncation 1⟩, ⟨25184,.neighbor⟩, ⟨25984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20028,.truncation 2⟩, ⟨22007,.neighbor⟩, ⟨22170,.truncation 2⟩, ⟨30761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16165,.truncation 3⟩, ⟨17394,.neighbor⟩, ⟨24801,.truncation 1⟩, ⟨25984,.neighbor⟩, ⟨26784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20028,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24801,.truncation 1⟩, ⟨26784,.neighbor⟩, ⟨26944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21207,22169)]
  | 1, true => [(22007,22168)]
  | _, _ => []

end Stage1706

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1705.overrides,Stage1705.pieces⟩,Stage1705.quadraticRuns⟩,Stage1705.fullRuns⟩, ⟨⟨⟨Stage1706.overrides,Stage1706.pieces⟩,Stage1706.quadraticRuns⟩,Stage1706.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1706 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4773 (ordinaryHeadBands% 4773,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1704 Rebate800OrdinaryBoundary1704.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1704<headSlot k) (high : headSlot k≤1706) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1705 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1706 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1705=4773 by decide +kernel] at lower
  rw [show firstHeadScore 1706=4777 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4773≤k := lower.trans starts
  have beforeEnd : k<4785 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1704 1706
    Rebate800OrdinaryBoundary1704.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1704To1706

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1706To1708

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1707

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31561,31725)]
  | 5 => [(31561,31717)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12593,.truncation 4⟩, ⟨21195,.truncation 2⟩, ⟨22161,.fallback⟩, ⟨29157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17214,.truncation 3⟩, ⟨25176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12593,.truncation 4⟩, ⟨20016,.truncation 2⟩, ⟨21195,.neighbor⟩, ⟨21995,.truncation 2⟩, ⟨22160,.fallback⟩, ⟨29957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16199,.truncation 3⟩, ⟨17214,.neighbor⟩, ⟨17382,.truncation 3⟩, ⟨24793,.truncation 1⟩, ⟨25176,.neighbor⟩, ⟨25976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20016,.truncation 2⟩, ⟨21995,.neighbor⟩, ⟨22161,.truncation 2⟩, ⟨30757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16149,.truncation 3⟩, ⟨17382,.neighbor⟩, ⟨24793,.truncation 1⟩, ⟨25976,.neighbor⟩, ⟨26776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20016,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24793,.truncation 1⟩, ⟨26776,.neighbor⟩, ⟨26938,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21195,22161)]
  | 1, true => [(21995,22160)]
  | _, _ => []

end Stage1707

namespace Stage1708

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31557,31721)]
  | 5 => [(31557,31714)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12576,.truncation 4⟩, ⟨21183,.truncation 2⟩, ⟨22151,.fallback⟩, ⟨29153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17198,.truncation 3⟩, ⟨25168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12574,.truncation 4⟩, ⟨20004,.truncation 2⟩, ⟨21183,.neighbor⟩, ⟨21983,.truncation 2⟩, ⟨22151,.fallback⟩, ⟨29953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16186,.truncation 3⟩, ⟨16188,.neighbor⟩, ⟨16189,.truncation 3⟩, ⟨16195,.neighbor⟩, ⟨16196,.truncation 3⟩, ⟨17198,.neighbor⟩, ⟨17366,.truncation 3⟩, ⟨24785,.truncation 1⟩, ⟨25168,.neighbor⟩, ⟨25968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨20004,.truncation 2⟩, ⟨21983,.neighbor⟩, ⟨22151,.truncation 2⟩, ⟨30753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16134,.truncation 3⟩, ⟨16139,.neighbor⟩, ⟨16140,.truncation 3⟩, ⟨17366,.neighbor⟩, ⟨24785,.truncation 1⟩, ⟨25968,.neighbor⟩, ⟨26768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨20004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24785,.truncation 1⟩, ⟨26768,.neighbor⟩, ⟨26934,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21183,22151)]
  | 1, true => [(21983,22151)]
  | _, _ => []

end Stage1708

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1707.overrides,Stage1707.pieces⟩,Stage1707.quadraticRuns⟩,Stage1707.fullRuns⟩, ⟨⟨⟨Stage1708.overrides,Stage1708.pieces⟩,Stage1708.quadraticRuns⟩,Stage1708.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1708 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4781 (ordinaryHeadBands% 4781,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1706 Rebate800OrdinaryScanReads1704To1706.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1706<headSlot k) (high : headSlot k≤1708) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1707 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1708 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1707=4781 by decide +kernel] at lower
  rw [show firstHeadScore 1708=4785 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4781≤k := lower.trans starts
  have beforeEnd : k<4793 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1706 1708
    Rebate800OrdinaryScanReads1704To1706.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1706To1708

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1708To1710

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1709

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31553,31720)]
  | 5 => [(31553,31713)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12559,.truncation 4⟩, ⟨21171,.truncation 2⟩, ⟨22140,.fallback⟩, ⟨29149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17182,.truncation 3⟩, ⟨25160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12557,.truncation 4⟩, ⟨19992,.truncation 2⟩, ⟨21171,.neighbor⟩, ⟨21971,.truncation 2⟩, ⟨22140,.fallback⟩, ⟨29949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16167,.truncation 3⟩, ⟨16168,.neighbor⟩, ⟨16174,.truncation 3⟩, ⟨16175,.neighbor⟩, ⟨16177,.truncation 3⟩, ⟨16178,.neighbor⟩, ⟨16179,.truncation 3⟩, ⟨17182,.neighbor⟩, ⟨17353,.truncation 3⟩, ⟨24777,.truncation 1⟩, ⟨25160,.neighbor⟩, ⟨25960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19992,.truncation 2⟩, ⟨21971,.neighbor⟩, ⟨22141,.truncation 2⟩, ⟨30749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16121,.truncation 3⟩, ⟨16126,.neighbor⟩, ⟨16127,.truncation 3⟩, ⟨17353,.neighbor⟩, ⟨24777,.truncation 1⟩, ⟨25960,.neighbor⟩, ⟨26760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19992,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24777,.truncation 1⟩, ⟨26760,.neighbor⟩, ⟨26928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21171,22140)]
  | 1, true => [(21971,22140)]
  | _, _ => []

end Stage1709

namespace Stage1710

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31549,31720)]
  | 5 => [(31549,31713)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12541,.truncation 4⟩, ⟨21159,.truncation 2⟩, ⟨22132,.fallback⟩, ⟨29145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17166,.truncation 3⟩, ⟨25152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12541,.truncation 4⟩, ⟨19980,.truncation 2⟩, ⟨21159,.neighbor⟩, ⟨21959,.truncation 2⟩, ⟨22132,.fallback⟩, ⟨29945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16165,.truncation 3⟩, ⟨17166,.neighbor⟩, ⟨17341,.truncation 3⟩, ⟨24769,.truncation 1⟩, ⟨25152,.neighbor⟩, ⟨25952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19980,.truncation 2⟩, ⟨21959,.neighbor⟩, ⟨22133,.truncation 2⟩, ⟨30745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16116,.truncation 3⟩, ⟨17341,.neighbor⟩, ⟨24769,.truncation 1⟩, ⟨25952,.neighbor⟩, ⟨26752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24769,.truncation 1⟩, ⟨26752,.neighbor⟩, ⟨26922,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21159,22132)]
  | 1, true => [(21959,22132)]
  | _, _ => []

end Stage1710

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1709.overrides,Stage1709.pieces⟩,Stage1709.quadraticRuns⟩,Stage1709.fullRuns⟩, ⟨⟨⟨Stage1710.overrides,Stage1710.pieces⟩,Stage1710.quadraticRuns⟩,Stage1710.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1710 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4789 (ordinaryHeadBands% 4789,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1708 Rebate800OrdinaryScanReads1706To1708.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1708<headSlot k) (high : headSlot k≤1710) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1709 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1710 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1709=4789 by decide +kernel] at lower
  rw [show firstHeadScore 1710=4793 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4789≤k := lower.trans starts
  have beforeEnd : k<4801 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1708 1710
    Rebate800OrdinaryScanReads1706To1708.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1708To1710

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1710To1712

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1711

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31545,31717)]
  | 5 => [(31545,31709)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12523,.truncation 4⟩, ⟨21147,.truncation 2⟩, ⟨22123,.fallback⟩, ⟨29141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17150,.truncation 3⟩, ⟨25144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12521,.truncation 4⟩, ⟨19968,.truncation 2⟩, ⟨21147,.neighbor⟩, ⟨21947,.truncation 2⟩, ⟨22123,.fallback⟩, ⟨29941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16150,.truncation 3⟩, ⟨17150,.neighbor⟩, ⟨17326,.truncation 3⟩, ⟨24761,.truncation 1⟩, ⟨25144,.neighbor⟩, ⟨25944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19968,.truncation 2⟩, ⟨21947,.neighbor⟩, ⟨22123,.truncation 2⟩, ⟨30741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16101,.truncation 3⟩, ⟨17326,.neighbor⟩, ⟨24761,.truncation 1⟩, ⟨25944,.neighbor⟩, ⟨26744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19968,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24761,.truncation 1⟩, ⟨26744,.neighbor⟩, ⟨26917,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21147,22123)]
  | 1, true => [(21947,22123)]
  | _, _ => []

end Stage1711

namespace Stage1712

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31541,31716)]
  | 5 => [(31541,31709)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12507,.truncation 4⟩, ⟨21135,.truncation 2⟩, ⟨22112,.fallback⟩, ⟨29137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17134,.truncation 3⟩, ⟨25136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12505,.truncation 4⟩, ⟨19956,.truncation 2⟩, ⟨21135,.neighbor⟩, ⟨21935,.truncation 2⟩, ⟨22111,.fallback⟩, ⟨29937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16134,.truncation 3⟩, ⟨16135,.neighbor⟩, ⟨16136,.truncation 3⟩, ⟨16137,.neighbor⟩, ⟨16140,.truncation 3⟩, ⟨16141,.neighbor⟩, ⟨16142,.truncation 3⟩, ⟨17134,.neighbor⟩, ⟨17313,.truncation 3⟩, ⟨24753,.truncation 1⟩, ⟨25136,.neighbor⟩, ⟨25936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19956,.truncation 2⟩, ⟨21935,.neighbor⟩, ⟨22112,.truncation 2⟩, ⟨30737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16088,.truncation 3⟩, ⟨17313,.neighbor⟩, ⟨24753,.truncation 1⟩, ⟨25936,.neighbor⟩, ⟨26736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19956,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24753,.truncation 1⟩, ⟨26736,.neighbor⟩, ⟨26912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21135,22112)]
  | 1, true => [(21935,22111)]
  | _, _ => []

end Stage1712

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1711.overrides,Stage1711.pieces⟩,Stage1711.quadraticRuns⟩,Stage1711.fullRuns⟩, ⟨⟨⟨Stage1712.overrides,Stage1712.pieces⟩,Stage1712.quadraticRuns⟩,Stage1712.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1712 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4797 (ordinaryHeadBands% 4797,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1710 Rebate800OrdinaryScanReads1708To1710.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1710<headSlot k) (high : headSlot k≤1712) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1711 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1712 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1711=4797 by decide +kernel] at lower
  rw [show firstHeadScore 1712=4801 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4797≤k := lower.trans starts
  have beforeEnd : k<4809 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1710 1712
    Rebate800OrdinaryScanReads1708To1710.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1710To1712

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1712To1714

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1713

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31537,31715)]
  | 5 => [(31537,31708)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12489,.truncation 4⟩, ⟨21123,.truncation 2⟩, ⟨22104,.fallback⟩, ⟨29133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17118,.truncation 3⟩, ⟨25128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12488,.truncation 4⟩, ⟨19944,.truncation 2⟩, ⟨21123,.neighbor⟩, ⟨21923,.truncation 2⟩, ⟨22103,.fallback⟩, ⟨29933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16122,.truncation 3⟩, ⟨16123,.neighbor⟩, ⟨16125,.truncation 3⟩, ⟨16126,.neighbor⟩, ⟨16128,.truncation 3⟩, ⟨17118,.neighbor⟩, ⟨17300,.truncation 3⟩, ⟨24745,.truncation 1⟩, ⟨25128,.neighbor⟩, ⟨25928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19944,.truncation 2⟩, ⟨21923,.neighbor⟩, ⟨22104,.truncation 2⟩, ⟨30733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16071,.truncation 3⟩, ⟨16076,.neighbor⟩, ⟨16079,.truncation 3⟩, ⟨17300,.neighbor⟩, ⟨24745,.truncation 1⟩, ⟨25928,.neighbor⟩, ⟨26728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19944,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24745,.truncation 1⟩, ⟨26728,.neighbor⟩, ⟨26905,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21123,22104)]
  | 1, true => [(21923,22103)]
  | _, _ => []

end Stage1713

namespace Stage1714

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31533,31713)]
  | 5 => [(31533,31705)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12470,.truncation 4⟩, ⟨21111,.truncation 2⟩, ⟨22095,.fallback⟩, ⟨29129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17102,.truncation 3⟩, ⟨25120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12469,.truncation 4⟩, ⟨19932,.truncation 2⟩, ⟨21111,.neighbor⟩, ⟨21911,.truncation 2⟩, ⟨22095,.fallback⟩, ⟨29929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16118,.truncation 3⟩, ⟨17102,.neighbor⟩, ⟨17286,.truncation 3⟩, ⟨24737,.truncation 1⟩, ⟨25120,.neighbor⟩, ⟨25920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19932,.truncation 2⟩, ⟨21911,.neighbor⟩, ⟨22095,.truncation 2⟩, ⟨30729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16056,.truncation 3⟩, ⟨16057,.neighbor⟩, ⟨16063,.truncation 3⟩, ⟨17286,.neighbor⟩, ⟨24737,.truncation 1⟩, ⟨25920,.neighbor⟩, ⟨26720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24737,.truncation 1⟩, ⟨26720,.neighbor⟩, ⟨26901,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21111,22095)]
  | 1, true => [(21911,22095)]
  | _, _ => []

end Stage1714

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1713.overrides,Stage1713.pieces⟩,Stage1713.quadraticRuns⟩,Stage1713.fullRuns⟩, ⟨⟨⟨Stage1714.overrides,Stage1714.pieces⟩,Stage1714.quadraticRuns⟩,Stage1714.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1714 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4805 (ordinaryHeadBands% 4805,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1712 Rebate800OrdinaryScanReads1710To1712.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1712<headSlot k) (high : headSlot k≤1714) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1713 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1714 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1713=4805 by decide +kernel] at lower
  rw [show firstHeadScore 1714=4809 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4805≤k := lower.trans starts
  have beforeEnd : k<4817 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1712 1714
    Rebate800OrdinaryScanReads1710To1712.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1712To1714

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1714To1716

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1715

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31529,31711)]
  | 5 => [(31529,31704)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12454,.truncation 4⟩, ⟨21099,.truncation 2⟩, ⟨22083,.fallback⟩, ⟨29125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17086,.truncation 3⟩, ⟨25112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12452,.truncation 4⟩, ⟨19920,.truncation 2⟩, ⟨21099,.neighbor⟩, ⟨21899,.truncation 2⟩, ⟨22083,.fallback⟩, ⟨29925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16103,.truncation 3⟩, ⟨17086,.neighbor⟩, ⟨17272,.truncation 3⟩, ⟨24729,.truncation 1⟩, ⟨25112,.neighbor⟩, ⟨25912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19920,.truncation 2⟩, ⟨21899,.neighbor⟩, ⟨22084,.truncation 2⟩, ⟨30725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16052,.truncation 3⟩, ⟨17272,.neighbor⟩, ⟨24729,.truncation 1⟩, ⟨25912,.neighbor⟩, ⟨26712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19920,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24729,.truncation 1⟩, ⟨26712,.neighbor⟩, ⟨26896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21099,22083)]
  | 1, true => [(21899,22083)]
  | _, _ => []

end Stage1715

namespace Stage1716

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31525,31711)]
  | 5 => [(31525,31704)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12437,.truncation 4⟩, ⟨21087,.truncation 2⟩, ⟨22075,.fallback⟩, ⟨29121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17070,.truncation 3⟩, ⟨25104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12436,.truncation 4⟩, ⟨19908,.truncation 2⟩, ⟨21087,.neighbor⟩, ⟨21887,.truncation 2⟩, ⟨22074,.fallback⟩, ⟨29921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16089,.truncation 3⟩, ⟨16090,.neighbor⟩, ⟨16092,.truncation 3⟩, ⟨17070,.neighbor⟩, ⟨17260,.truncation 3⟩, ⟨24721,.truncation 1⟩, ⟨25104,.neighbor⟩, ⟨25904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19908,.truncation 2⟩, ⟨21887,.neighbor⟩, ⟨22075,.truncation 2⟩, ⟨30721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16037,.truncation 3⟩, ⟨17260,.neighbor⟩, ⟨24721,.truncation 1⟩, ⟨25904,.neighbor⟩, ⟨26704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19908,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24721,.truncation 1⟩, ⟨26704,.neighbor⟩, ⟨26888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21087,22075)]
  | 1, true => [(21887,22074)]
  | _, _ => []

end Stage1716

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1715.overrides,Stage1715.pieces⟩,Stage1715.quadraticRuns⟩,Stage1715.fullRuns⟩, ⟨⟨⟨Stage1716.overrides,Stage1716.pieces⟩,Stage1716.quadraticRuns⟩,Stage1716.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1716 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4813 (ordinaryHeadBands% 4813,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1714 Rebate800OrdinaryScanReads1712To1714.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1714<headSlot k) (high : headSlot k≤1716) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1715 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1716 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1715=4813 by decide +kernel] at lower
  rw [show firstHeadScore 1716=4817 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4813≤k := lower.trans starts
  have beforeEnd : k<4825 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1714 1716
    Rebate800OrdinaryScanReads1712To1714.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1714To1716

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1716To1718

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1717

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31521,31709)]
  | 5 => [(31521,31701)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12417,.truncation 4⟩, ⟨21075,.truncation 2⟩, ⟨22067,.fallback⟩, ⟨29117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17054,.truncation 3⟩, ⟨25096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12417,.truncation 4⟩, ⟨19896,.truncation 2⟩, ⟨21075,.neighbor⟩, ⟨21875,.truncation 2⟩, ⟨22066,.fallback⟩, ⟨29917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16074,.truncation 3⟩, ⟨16075,.neighbor⟩, ⟨16084,.truncation 3⟩, ⟨17054,.neighbor⟩, ⟨17246,.truncation 3⟩, ⟨24713,.truncation 1⟩, ⟨25096,.neighbor⟩, ⟨25896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19896,.truncation 2⟩, ⟨21875,.neighbor⟩, ⟨22067,.truncation 2⟩, ⟨30717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16025,.truncation 3⟩, ⟨16026,.neighbor⟩, ⟨16028,.truncation 3⟩, ⟨17246,.neighbor⟩, ⟨24713,.truncation 1⟩, ⟨25896,.neighbor⟩, ⟨26696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19896,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24713,.truncation 1⟩, ⟨26696,.neighbor⟩, ⟨26884,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21075,22067)]
  | 1, true => [(21875,22066)]
  | _, _ => []

end Stage1717

namespace Stage1718

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31517,31706)]
  | 5 => [(31517,31699)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12401,.truncation 4⟩, ⟨21063,.truncation 2⟩, ⟨22055,.fallback⟩, ⟨29113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17038,.truncation 3⟩, ⟨25088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12399,.truncation 4⟩, ⟨19884,.truncation 2⟩, ⟨21063,.neighbor⟩, ⟨21863,.truncation 2⟩, ⟨22055,.fallback⟩, ⟨29913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16064,.truncation 3⟩, ⟨16066,.neighbor⟩, ⟨16067,.truncation 3⟩, ⟨17038,.neighbor⟩, ⟨17231,.truncation 3⟩, ⟨24705,.truncation 1⟩, ⟨25088,.neighbor⟩, ⟨25888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19884,.truncation 2⟩, ⟨21863,.neighbor⟩, ⟨22055,.truncation 2⟩, ⟨30713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16008,.truncation 3⟩, ⟨16009,.neighbor⟩, ⟨16010,.truncation 3⟩, ⟨16011,.neighbor⟩, ⟨16012,.truncation 3⟩, ⟨16020,.neighbor⟩, ⟨16021,.truncation 3⟩, ⟨17231,.neighbor⟩, ⟨24705,.truncation 1⟩, ⟨25888,.neighbor⟩, ⟨26688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19884,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24705,.truncation 1⟩, ⟨26688,.neighbor⟩, ⟨26880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21063,22055)]
  | 1, true => [(21863,22055)]
  | _, _ => []

end Stage1718

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1717.overrides,Stage1717.pieces⟩,Stage1717.quadraticRuns⟩,Stage1717.fullRuns⟩, ⟨⟨⟨Stage1718.overrides,Stage1718.pieces⟩,Stage1718.quadraticRuns⟩,Stage1718.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1718 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4821 (ordinaryHeadBands% 4821,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1716 Rebate800OrdinaryScanReads1714To1716.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1716<headSlot k) (high : headSlot k≤1718) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1717 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1718 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1717=4821 by decide +kernel] at lower
  rw [show firstHeadScore 1718=4825 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4821≤k := lower.trans starts
  have beforeEnd : k<4833 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1716 1718
    Rebate800OrdinaryScanReads1714To1716.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1716To1718

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1718To1720

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1719

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31513,31706)]
  | 5 => [(31513,31699)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12385,.truncation 4⟩, ⟨21051,.truncation 2⟩, ⟨22046,.fallback⟩, ⟨29109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17022,.truncation 3⟩, ⟨25080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12383,.truncation 4⟩, ⟨19872,.truncation 2⟩, ⟨21051,.neighbor⟩, ⟨21851,.truncation 2⟩, ⟨22046,.fallback⟩, ⟨29909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16054,.truncation 3⟩, ⟨17022,.neighbor⟩, ⟨17219,.truncation 3⟩, ⟨24697,.truncation 1⟩, ⟨25080,.neighbor⟩, ⟨25880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19872,.truncation 2⟩, ⟨21851,.neighbor⟩, ⟨22047,.truncation 2⟩, ⟨30709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16001,.truncation 3⟩, ⟨16003,.neighbor⟩, ⟨16004,.truncation 3⟩, ⟨17219,.neighbor⟩, ⟨24697,.truncation 1⟩, ⟨25880,.neighbor⟩, ⟨26680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19872,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24697,.truncation 1⟩, ⟨26680,.neighbor⟩, ⟨26872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21051,22046)]
  | 1, true => [(21851,22046)]
  | _, _ => []

end Stage1719

namespace Stage1720

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31509,31705)]
  | 5 => [(31509,31697)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12365,.truncation 4⟩, ⟨21039,.truncation 2⟩, ⟨22038,.fallback⟩, ⟨29105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17006,.truncation 3⟩, ⟨25072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12365,.truncation 4⟩, ⟨19860,.truncation 2⟩, ⟨21039,.neighbor⟩, ⟨21839,.truncation 2⟩, ⟨22037,.fallback⟩, ⟨29905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16037,.truncation 3⟩, ⟨16039,.neighbor⟩, ⟨16040,.truncation 3⟩, ⟨16043,.neighbor⟩, ⟨16045,.truncation 3⟩, ⟨17006,.neighbor⟩, ⟨17206,.truncation 3⟩, ⟨24689,.truncation 1⟩, ⟨25072,.neighbor⟩, ⟨25872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19860,.truncation 2⟩, ⟨21839,.neighbor⟩, ⟨22039,.truncation 2⟩, ⟨30705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15989,.truncation 3⟩, ⟨17206,.neighbor⟩, ⟨24689,.truncation 1⟩, ⟨25872,.neighbor⟩, ⟨26672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19860,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24689,.truncation 1⟩, ⟨26672,.neighbor⟩, ⟨26867,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21039,22038)]
  | 1, true => [(21839,22037)]
  | _, _ => []

end Stage1720

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1719.overrides,Stage1719.pieces⟩,Stage1719.quadraticRuns⟩,Stage1719.fullRuns⟩, ⟨⟨⟨Stage1720.overrides,Stage1720.pieces⟩,Stage1720.quadraticRuns⟩,Stage1720.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1720 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4829 (ordinaryHeadBands% 4829,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1718 Rebate800OrdinaryScanReads1716To1718.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1718<headSlot k) (high : headSlot k≤1720) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1719 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1720 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1719=4829 by decide +kernel] at lower
  rw [show firstHeadScore 1720=4833 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4829≤k := lower.trans starts
  have beforeEnd : k<4841 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1718 1720
    Rebate800OrdinaryScanReads1716To1718.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1718To1720

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1720To1722

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1721

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31505,31702)]
  | 5 => [(31505,31694)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12348,.truncation 4⟩, ⟨21027,.truncation 2⟩, ⟨22027,.fallback⟩, ⟨29101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16990,.truncation 3⟩, ⟨25064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12346,.truncation 4⟩, ⟨19848,.truncation 2⟩, ⟨21027,.neighbor⟩, ⟨21827,.truncation 2⟩, ⟨22027,.fallback⟩, ⟨29901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16030,.truncation 3⟩, ⟨16031,.neighbor⟩, ⟨16032,.truncation 3⟩, ⟨16036,.neighbor⟩, ⟨16037,.truncation 3⟩, ⟨16990,.neighbor⟩, ⟨17191,.truncation 3⟩, ⟨24681,.truncation 1⟩, ⟨25064,.neighbor⟩, ⟨25864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19848,.truncation 2⟩, ⟨21827,.neighbor⟩, ⟨22027,.truncation 2⟩, ⟨30701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15973,.truncation 3⟩, ⟨17191,.neighbor⟩, ⟨24681,.truncation 1⟩, ⟨25864,.neighbor⟩, ⟨26664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19848,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24681,.truncation 1⟩, ⟨26664,.neighbor⟩, ⟨26863,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21027,22027)]
  | 1, true => [(21827,22027)]
  | _, _ => []

end Stage1721

namespace Stage1722

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31501,31701)]
  | 5 => [(31501,31694)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12332,.truncation 4⟩, ⟨21015,.truncation 2⟩, ⟨22018,.fallback⟩, ⟨29097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16974,.truncation 3⟩, ⟨25056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12330,.truncation 4⟩, ⟨19836,.truncation 2⟩, ⟨21015,.neighbor⟩, ⟨21815,.truncation 2⟩, ⟨22017,.fallback⟩, ⟨29897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16021,.truncation 3⟩, ⟨16974,.neighbor⟩, ⟨17178,.truncation 3⟩, ⟨24673,.truncation 1⟩, ⟨25056,.neighbor⟩, ⟨25856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19836,.truncation 2⟩, ⟨21815,.neighbor⟩, ⟨22018,.truncation 2⟩, ⟨30697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15958,.truncation 3⟩, ⟨15959,.neighbor⟩, ⟨15960,.truncation 3⟩, ⟨15965,.neighbor⟩, ⟨15966,.truncation 3⟩, ⟨15967,.neighbor⟩, ⟨15968,.truncation 3⟩, ⟨17178,.neighbor⟩, ⟨24673,.truncation 1⟩, ⟨25856,.neighbor⟩, ⟨26656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19836,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24673,.truncation 1⟩, ⟨26656,.neighbor⟩, ⟨26856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21015,22018)]
  | 1, true => [(21815,22017)]
  | _, _ => []

end Stage1722

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1721.overrides,Stage1721.pieces⟩,Stage1721.quadraticRuns⟩,Stage1721.fullRuns⟩, ⟨⟨⟨Stage1722.overrides,Stage1722.pieces⟩,Stage1722.quadraticRuns⟩,Stage1722.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1722 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4837 (ordinaryHeadBands% 4837,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1720 Rebate800OrdinaryScanReads1718To1720.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1720<headSlot k) (high : headSlot k≤1722) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1721 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1722 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1721=4837 by decide +kernel] at lower
  rw [show firstHeadScore 1722=4841 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4837≤k := lower.trans starts
  have beforeEnd : k<4849 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1720 1722
    Rebate800OrdinaryScanReads1718To1720.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1720To1722

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1722To1724

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1723

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31497,31701)]
  | 5 => [(31497,31693)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12313,.truncation 4⟩, ⟨21003,.truncation 2⟩, ⟨22009,.fallback⟩, ⟨29093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16958,.truncation 3⟩, ⟨25048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12313,.truncation 4⟩, ⟨19824,.truncation 2⟩, ⟨21003,.neighbor⟩, ⟨21803,.truncation 2⟩, ⟨22009,.fallback⟩, ⟨29893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨16005,.truncation 3⟩, ⟨16958,.neighbor⟩, ⟨17166,.truncation 3⟩, ⟨24665,.truncation 1⟩, ⟨25048,.neighbor⟩, ⟨25848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19824,.truncation 2⟩, ⟨21803,.neighbor⟩, ⟨22010,.truncation 2⟩, ⟨30693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15944,.truncation 3⟩, ⟨15945,.neighbor⟩, ⟨15951,.truncation 3⟩, ⟨15955,.neighbor⟩, ⟨15956,.truncation 3⟩, ⟨17166,.neighbor⟩, ⟨24665,.truncation 1⟩, ⟨25848,.neighbor⟩, ⟨26648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19824,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24665,.truncation 1⟩, ⟨26648,.neighbor⟩, ⟨26851,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(21003,22009)]
  | 1, true => [(21803,22009)]
  | _, _ => []

end Stage1723

namespace Stage1724

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31493,31697)]
  | 5 => [(31493,31690)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12296,.truncation 4⟩, ⟨20991,.truncation 2⟩, ⟨21999,.fallback⟩, ⟨29089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16942,.truncation 3⟩, ⟨25040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12294,.truncation 4⟩, ⟨19812,.truncation 2⟩, ⟨20991,.neighbor⟩, ⟨21791,.truncation 2⟩, ⟨21999,.fallback⟩, ⟨29889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15990,.truncation 3⟩, ⟨16942,.neighbor⟩, ⟨17150,.truncation 3⟩, ⟨24657,.truncation 1⟩, ⟨25040,.neighbor⟩, ⟨25840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19812,.truncation 2⟩, ⟨21791,.neighbor⟩, ⟨21999,.truncation 2⟩, ⟨30689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15939,.truncation 3⟩, ⟨15940,.neighbor⟩, ⟨15941,.truncation 3⟩, ⟨17150,.neighbor⟩, ⟨24657,.truncation 1⟩, ⟨25840,.neighbor⟩, ⟨26640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19812,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24657,.truncation 1⟩, ⟨26640,.neighbor⟩, ⟨26847,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20991,21999)]
  | 1, true => [(21791,21999)]
  | _, _ => []

end Stage1724

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1723.overrides,Stage1723.pieces⟩,Stage1723.quadraticRuns⟩,Stage1723.fullRuns⟩, ⟨⟨⟨Stage1724.overrides,Stage1724.pieces⟩,Stage1724.quadraticRuns⟩,Stage1724.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1724 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4845 (ordinaryHeadBands% 4845,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1722 Rebate800OrdinaryScanReads1720To1722.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1722<headSlot k) (high : headSlot k≤1724) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1723 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1724 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1723=4845 by decide +kernel] at lower
  rw [show firstHeadScore 1724=4849 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4845≤k := lower.trans starts
  have beforeEnd : k<4857 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1722 1724
    Rebate800OrdinaryScanReads1720To1722.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1722To1724

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1724To1726

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1725

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31489,31697)]
  | 5 => [(31489,31689)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12280,.truncation 4⟩, ⟨20979,.truncation 2⟩, ⟨21989,.fallback⟩, ⟨29085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16926,.truncation 3⟩, ⟨25032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12277,.truncation 4⟩, ⟨19800,.truncation 2⟩, ⟨20979,.neighbor⟩, ⟨21779,.truncation 2⟩, ⟨21988,.fallback⟩, ⟨29885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15975,.truncation 3⟩, ⟨15976,.neighbor⟩, ⟨15977,.truncation 3⟩, ⟨15980,.neighbor⟩, ⟨15982,.truncation 3⟩, ⟨16926,.neighbor⟩, ⟨17138,.truncation 3⟩, ⟨24649,.truncation 1⟩, ⟨25032,.neighbor⟩, ⟨25832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19800,.truncation 2⟩, ⟨21779,.neighbor⟩, ⟨21990,.truncation 2⟩, ⟨30685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15925,.truncation 3⟩, ⟨17138,.neighbor⟩, ⟨24649,.truncation 1⟩, ⟨25832,.neighbor⟩, ⟨26632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19800,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24649,.truncation 1⟩, ⟨26632,.neighbor⟩, ⟨26840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20979,21989)]
  | 1, true => [(21779,21988)]
  | _, _ => []

end Stage1725

namespace Stage1726

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31485,31697)]
  | 5 => [(31485,31689)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12261,.truncation 4⟩, ⟨20967,.truncation 2⟩, ⟨21981,.fallback⟩, ⟨29081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16910,.truncation 3⟩, ⟨25024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12261,.truncation 4⟩, ⟨19788,.truncation 2⟩, ⟨20967,.neighbor⟩, ⟨21767,.truncation 2⟩, ⟨21980,.fallback⟩, ⟨29881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15972,.truncation 3⟩, ⟨16910,.neighbor⟩, ⟨17126,.truncation 3⟩, ⟨24641,.truncation 1⟩, ⟨25024,.neighbor⟩, ⟨25824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19788,.truncation 2⟩, ⟨21767,.neighbor⟩, ⟨21981,.truncation 2⟩, ⟨30681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15910,.truncation 3⟩, ⟨15914,.neighbor⟩, ⟨15915,.truncation 3⟩, ⟨17126,.neighbor⟩, ⟨24641,.truncation 1⟩, ⟨25824,.neighbor⟩, ⟨26624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19788,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24641,.truncation 1⟩, ⟨26624,.neighbor⟩, ⟨26834,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20967,21981)]
  | 1, true => [(21767,21980)]
  | _, _ => []

end Stage1726

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1725.overrides,Stage1725.pieces⟩,Stage1725.quadraticRuns⟩,Stage1725.fullRuns⟩, ⟨⟨⟨Stage1726.overrides,Stage1726.pieces⟩,Stage1726.quadraticRuns⟩,Stage1726.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1726 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4853 (ordinaryHeadBands% 4853,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1724 Rebate800OrdinaryScanReads1722To1724.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1724<headSlot k) (high : headSlot k≤1726) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1725 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1726 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1725=4853 by decide +kernel] at lower
  rw [show firstHeadScore 1726=4857 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4853≤k := lower.trans starts
  have beforeEnd : k<4865 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1724 1726
    Rebate800OrdinaryScanReads1722To1724.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1724To1726

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1726To1728

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1727

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31481,31693)]
  | 5 => [(31481,31685)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12243,.truncation 4⟩, ⟨20955,.truncation 2⟩, ⟨21971,.fallback⟩, ⟨29077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16894,.truncation 3⟩, ⟨25016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12241,.truncation 4⟩, ⟨19776,.truncation 2⟩, ⟨20955,.neighbor⟩, ⟨21755,.truncation 2⟩, ⟨21971,.fallback⟩, ⟨29877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15957,.truncation 3⟩, ⟨16894,.neighbor⟩, ⟨17110,.truncation 3⟩, ⟨24633,.truncation 1⟩, ⟨25016,.neighbor⟩, ⟨25816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19776,.truncation 2⟩, ⟨21755,.neighbor⟩, ⟨21971,.truncation 2⟩, ⟨30677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15894,.truncation 3⟩, ⟨15895,.neighbor⟩, ⟨15896,.truncation 3⟩, ⟨15901,.neighbor⟩, ⟨15903,.truncation 3⟩, ⟨15906,.neighbor⟩, ⟨15907,.truncation 3⟩, ⟨15908,.neighbor⟩, ⟨15909,.truncation 3⟩, ⟨17110,.neighbor⟩, ⟨24633,.truncation 1⟩, ⟨25816,.neighbor⟩, ⟨26616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24633,.truncation 1⟩, ⟨26616,.neighbor⟩, ⟨26830,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20955,21971)]
  | 1, true => [(21755,21971)]
  | _, _ => []

end Stage1727

namespace Stage1728

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31477,31692)]
  | 5 => [(31477,31685)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12227,.truncation 4⟩, ⟨20943,.truncation 2⟩, ⟨21960,.fallback⟩, ⟨29073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16878,.truncation 3⟩, ⟨25008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12225,.truncation 4⟩, ⟨19764,.truncation 2⟩, ⟨20943,.neighbor⟩, ⟨21743,.truncation 2⟩, ⟨21960,.fallback⟩, ⟨29873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15942,.truncation 3⟩, ⟨16878,.neighbor⟩, ⟨17097,.truncation 3⟩, ⟨24625,.truncation 1⟩, ⟨25008,.neighbor⟩, ⟨25808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19764,.truncation 2⟩, ⟨21743,.neighbor⟩, ⟨21961,.truncation 2⟩, ⟨30673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15879,.truncation 3⟩, ⟨15880,.neighbor⟩, ⟨15889,.truncation 3⟩, ⟨15891,.neighbor⟩, ⟨15892,.truncation 3⟩, ⟨17097,.neighbor⟩, ⟨24625,.truncation 1⟩, ⟨25808,.neighbor⟩, ⟨26608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24625,.truncation 1⟩, ⟨26608,.neighbor⟩, ⟨26824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20943,21960)]
  | 1, true => [(21743,21960)]
  | _, _ => []

end Stage1728

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1727.overrides,Stage1727.pieces⟩,Stage1727.quadraticRuns⟩,Stage1727.fullRuns⟩, ⟨⟨⟨Stage1728.overrides,Stage1728.pieces⟩,Stage1728.quadraticRuns⟩,Stage1728.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1728 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4861 (ordinaryHeadBands% 4861,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1726 Rebate800OrdinaryScanReads1724To1726.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1726<headSlot k) (high : headSlot k≤1728) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1727 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1728 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1727=4861 by decide +kernel] at lower
  rw [show firstHeadScore 1728=4865 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4861≤k := lower.trans starts
  have beforeEnd : k<4873 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1726 1728
    Rebate800OrdinaryScanReads1724To1726.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1726To1728

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1728To1730

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1729

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31473,31692)]
  | 5 => [(31473,31684)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12209,.truncation 4⟩, ⟨20931,.truncation 2⟩, ⟨21952,.fallback⟩, ⟨29069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16862,.truncation 3⟩, ⟨25000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12208,.truncation 4⟩, ⟨19752,.truncation 2⟩, ⟨20931,.neighbor⟩, ⟨21731,.truncation 2⟩, ⟨21952,.fallback⟩, ⟨29869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15928,.truncation 3⟩, ⟨15932,.neighbor⟩, ⟨15934,.truncation 3⟩, ⟨16862,.neighbor⟩, ⟨17085,.truncation 3⟩, ⟨24617,.truncation 1⟩, ⟨25000,.neighbor⟩, ⟨25800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19752,.truncation 2⟩, ⟨21731,.neighbor⟩, ⟨21953,.truncation 2⟩, ⟨30669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15877,.truncation 3⟩, ⟨17085,.neighbor⟩, ⟨24617,.truncation 1⟩, ⟨25800,.neighbor⟩, ⟨26600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24617,.truncation 1⟩, ⟨26600,.neighbor⟩, ⟨26818,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20931,21952)]
  | 1, true => [(21731,21952)]
  | _, _ => []

end Stage1729

namespace Stage1730

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31469,31689)]
  | 5 => [(31469,31681)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12190,.truncation 4⟩, ⟨20919,.truncation 2⟩, ⟨21943,.fallback⟩, ⟨29065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16846,.truncation 3⟩, ⟨24992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12189,.truncation 4⟩, ⟨19740,.truncation 2⟩, ⟨20919,.neighbor⟩, ⟨21719,.truncation 2⟩, ⟨21943,.fallback⟩, ⟨29865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15921,.truncation 3⟩, ⟨15922,.neighbor⟩, ⟨15924,.truncation 3⟩, ⟨16846,.neighbor⟩, ⟨17070,.truncation 3⟩, ⟨24609,.truncation 1⟩, ⟨24992,.neighbor⟩, ⟨25792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19740,.truncation 2⟩, ⟨21719,.neighbor⟩, ⟨21943,.truncation 2⟩, ⟨30665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15861,.truncation 3⟩, ⟨17070,.neighbor⟩, ⟨24609,.truncation 1⟩, ⟨25792,.neighbor⟩, ⟨26592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24609,.truncation 1⟩, ⟨26592,.neighbor⟩, ⟨26813,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20919,21943)]
  | 1, true => [(21719,21943)]
  | _, _ => []

end Stage1730

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1729.overrides,Stage1729.pieces⟩,Stage1729.quadraticRuns⟩,Stage1729.fullRuns⟩, ⟨⟨⟨Stage1730.overrides,Stage1730.pieces⟩,Stage1730.quadraticRuns⟩,Stage1730.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1730 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4869 (ordinaryHeadBands% 4869,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1728 Rebate800OrdinaryScanReads1726To1728.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1728<headSlot k) (high : headSlot k≤1730) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1729 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1730 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1729=4869 by decide +kernel] at lower
  rw [show firstHeadScore 1730=4873 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4869≤k := lower.trans starts
  have beforeEnd : k<4881 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1728 1730
    Rebate800OrdinaryScanReads1726To1728.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1728To1730

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1730To1732

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1731

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31465,31688)]
  | 5 => [(31465,31680)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12174,.truncation 4⟩, ⟨20907,.truncation 2⟩, ⟨21932,.fallback⟩, ⟨29061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16830,.truncation 3⟩, ⟨24984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12172,.truncation 4⟩, ⟨19728,.truncation 2⟩, ⟨20907,.neighbor⟩, ⟨21707,.truncation 2⟩, ⟨21931,.fallback⟩, ⟨29861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15910,.truncation 3⟩, ⟨16830,.neighbor⟩, ⟨17057,.truncation 3⟩, ⟨24601,.truncation 1⟩, ⟨24984,.neighbor⟩, ⟨25784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19728,.truncation 2⟩, ⟨21707,.neighbor⟩, ⟨21932,.truncation 2⟩, ⟨30661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15849,.truncation 3⟩, ⟨15850,.neighbor⟩, ⟨15851,.truncation 3⟩, ⟨15853,.neighbor⟩, ⟨15854,.truncation 3⟩, ⟨17057,.neighbor⟩, ⟨24601,.truncation 1⟩, ⟨25784,.neighbor⟩, ⟨26584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24601,.truncation 1⟩, ⟨26584,.neighbor⟩, ⟨26808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20907,21932)]
  | 1, true => [(21707,21931)]
  | _, _ => []

end Stage1731

namespace Stage1732

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31461,31687)]
  | 5 => [(31461,31680)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12157,.truncation 4⟩, ⟨20895,.truncation 2⟩, ⟨21924,.fallback⟩, ⟨29057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16814,.truncation 3⟩, ⟨24976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12156,.truncation 4⟩, ⟨19716,.truncation 2⟩, ⟨20895,.neighbor⟩, ⟨21695,.truncation 2⟩, ⟨21923,.fallback⟩, ⟨29857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15893,.truncation 3⟩, ⟨16814,.neighbor⟩, ⟨17044,.truncation 3⟩, ⟨24593,.truncation 1⟩, ⟨24976,.neighbor⟩, ⟨25776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19716,.truncation 2⟩, ⟨21695,.neighbor⟩, ⟨21924,.truncation 2⟩, ⟨30657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15834,.truncation 3⟩, ⟨15836,.neighbor⟩, ⟨15837,.truncation 3⟩, ⟨15838,.neighbor⟩, ⟨15845,.truncation 3⟩, ⟨17044,.neighbor⟩, ⟨24593,.truncation 1⟩, ⟨25776,.neighbor⟩, ⟨26576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24593,.truncation 1⟩, ⟨26576,.neighbor⟩, ⟨26801,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20895,21924)]
  | 1, true => [(21695,21923)]
  | _, _ => []

end Stage1732

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1731.overrides,Stage1731.pieces⟩,Stage1731.quadraticRuns⟩,Stage1731.fullRuns⟩, ⟨⟨⟨Stage1732.overrides,Stage1732.pieces⟩,Stage1732.quadraticRuns⟩,Stage1732.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1732 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4877 (ordinaryHeadBands% 4877,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1730 Rebate800OrdinaryScanReads1728To1730.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1730<headSlot k) (high : headSlot k≤1732) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1731 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1732 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1731=4877 by decide +kernel] at lower
  rw [show firstHeadScore 1732=4881 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4877≤k := lower.trans starts
  have beforeEnd : k<4889 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1730 1732
    Rebate800OrdinaryScanReads1728To1730.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1730To1732

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1732To1734

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1733

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31457,31685)]
  | 5 => [(31457,31677)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12138,.truncation 4⟩, ⟨20883,.truncation 2⟩, ⟨21915,.fallback⟩, ⟨29053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16798,.truncation 3⟩, ⟨24968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12137,.truncation 4⟩, ⟨19704,.truncation 2⟩, ⟨20883,.neighbor⟩, ⟨21683,.truncation 2⟩, ⟨21915,.fallback⟩, ⟨29853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15878,.truncation 3⟩, ⟨15881,.neighbor⟩, ⟨15882,.truncation 3⟩, ⟨16798,.neighbor⟩, ⟨17030,.truncation 3⟩, ⟨24585,.truncation 1⟩, ⟨24968,.neighbor⟩, ⟨25768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19704,.truncation 2⟩, ⟨21683,.neighbor⟩, ⟨21915,.truncation 2⟩, ⟨30653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15830,.truncation 3⟩, ⟨17030,.neighbor⟩, ⟨24585,.truncation 1⟩, ⟨25768,.neighbor⟩, ⟨26568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24585,.truncation 1⟩, ⟨26568,.neighbor⟩, ⟨26797,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20883,21915)]
  | 1, true => [(21683,21915)]
  | _, _ => []

end Stage1733

namespace Stage1734

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31453,31683)]
  | 5 => [(31453,31675)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12121,.truncation 4⟩, ⟨20871,.truncation 2⟩, ⟨21903,.fallback⟩, ⟨29049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16782,.truncation 3⟩, ⟨24960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12119,.truncation 4⟩, ⟨19692,.truncation 2⟩, ⟨20871,.neighbor⟩, ⟨21671,.truncation 2⟩, ⟨21903,.fallback⟩, ⟨29849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15873,.truncation 3⟩, ⟨15875,.neighbor⟩, ⟨15876,.truncation 3⟩, ⟨16782,.neighbor⟩, ⟨17016,.truncation 3⟩, ⟨24577,.truncation 1⟩, ⟨24960,.neighbor⟩, ⟨25760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19692,.truncation 2⟩, ⟨21671,.neighbor⟩, ⟨21904,.truncation 2⟩, ⟨30649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15813,.truncation 3⟩, ⟨15817,.neighbor⟩, ⟨15818,.truncation 3⟩, ⟨17016,.neighbor⟩, ⟨24577,.truncation 1⟩, ⟨25760,.neighbor⟩, ⟨26560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24577,.truncation 1⟩, ⟨26560,.neighbor⟩, ⟨26792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20871,21903)]
  | 1, true => [(21671,21903)]
  | _, _ => []

end Stage1734

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1733.overrides,Stage1733.pieces⟩,Stage1733.quadraticRuns⟩,Stage1733.fullRuns⟩, ⟨⟨⟨Stage1734.overrides,Stage1734.pieces⟩,Stage1734.quadraticRuns⟩,Stage1734.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1734 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4885 (ordinaryHeadBands% 4885,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1732 Rebate800OrdinaryScanReads1730To1732.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1732<headSlot k) (high : headSlot k≤1734) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1733 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1734 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1733=4885 by decide +kernel] at lower
  rw [show firstHeadScore 1734=4889 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4885≤k := lower.trans starts
  have beforeEnd : k<4897 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1732 1734
    Rebate800OrdinaryScanReads1730To1732.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1732To1734

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1734To1736

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1735

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31449,31683)]
  | 5 => [(31449,31675)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12105,.truncation 4⟩, ⟨20859,.truncation 2⟩, ⟨21895,.fallback⟩, ⟨29045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16766,.truncation 3⟩, ⟨24952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12103,.truncation 4⟩, ⟨19680,.truncation 2⟩, ⟨20859,.neighbor⟩, ⟨21659,.truncation 2⟩, ⟨21894,.fallback⟩, ⟨29845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15860,.truncation 3⟩, ⟨16766,.neighbor⟩, ⟨17004,.truncation 3⟩, ⟨24569,.truncation 1⟩, ⟨24952,.neighbor⟩, ⟨25752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19680,.truncation 2⟩, ⟨21659,.neighbor⟩, ⟨21896,.truncation 2⟩, ⟨30645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15798,.truncation 3⟩, ⟨15799,.neighbor⟩, ⟨15801,.truncation 3⟩, ⟨15804,.neighbor⟩, ⟨15805,.truncation 3⟩, ⟨17004,.neighbor⟩, ⟨24569,.truncation 1⟩, ⟨25752,.neighbor⟩, ⟨26552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24569,.truncation 1⟩, ⟨26552,.neighbor⟩, ⟨26785,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20859,21895)]
  | 1, true => [(21659,21894)]
  | _, _ => []

end Stage1735

namespace Stage1736

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31445,31681)]
  | 5 => [(31445,31673)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨12085,.truncation 4⟩, ⟨20847,.truncation 2⟩, ⟨21887,.fallback⟩, ⟨29041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16750,.truncation 3⟩, ⟨24944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨12085,.truncation 4⟩, ⟨19668,.truncation 2⟩, ⟨20847,.neighbor⟩, ⟨21647,.truncation 2⟩, ⟨21886,.fallback⟩, ⟨29841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15846,.truncation 3⟩, ⟨15848,.neighbor⟩, ⟨15849,.truncation 3⟩, ⟨16750,.neighbor⟩, ⟨16990,.truncation 3⟩, ⟨24561,.truncation 1⟩, ⟨24944,.neighbor⟩, ⟨25744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19668,.truncation 2⟩, ⟨21647,.neighbor⟩, ⟨21887,.truncation 2⟩, ⟨30641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15792,.truncation 3⟩, ⟨15793,.neighbor⟩, ⟨15796,.truncation 3⟩, ⟨16990,.neighbor⟩, ⟨24561,.truncation 1⟩, ⟨25744,.neighbor⟩, ⟨26544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24561,.truncation 1⟩, ⟨26544,.neighbor⟩, ⟨26780,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20847,21887)]
  | 1, true => [(21647,21886)]
  | _, _ => []

end Stage1736

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1735.overrides,Stage1735.pieces⟩,Stage1735.quadraticRuns⟩,Stage1735.fullRuns⟩, ⟨⟨⟨Stage1736.overrides,Stage1736.pieces⟩,Stage1736.quadraticRuns⟩,Stage1736.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1736.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 4893 (ordinaryHeadBands% 4893,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1734 Rebate800OrdinaryScanReads1732To1734.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1734<headSlot k) (high : headSlot k≤1736) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1735 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1736 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1735=4893 by decide +kernel] at lower
  rw [show firstHeadScore 1736=4897 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 4893≤k := lower.trans starts
  have beforeEnd : k<4905 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1734 1736
    Rebate800OrdinaryScanReads1732To1734.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1734To1736

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1704To1736

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1704 1736 Rebate800OrdinaryBoundary1704.packed Rebate800OrdinaryBoundary1736.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1704To1706.block).append Rebate800OrdinaryScanReads1706To1708.block).append Rebate800OrdinaryScanReads1708To1710.block).append Rebate800OrdinaryScanReads1710To1712.block).append Rebate800OrdinaryScanReads1712To1714.block).append Rebate800OrdinaryScanReads1714To1716.block).append Rebate800OrdinaryScanReads1716To1718.block).append Rebate800OrdinaryScanReads1718To1720.block).append Rebate800OrdinaryScanReads1720To1722.block).append Rebate800OrdinaryScanReads1722To1724.block).append Rebate800OrdinaryScanReads1724To1726.block).append Rebate800OrdinaryScanReads1726To1728.block).append Rebate800OrdinaryScanReads1728To1730.block).append Rebate800OrdinaryScanReads1730To1732.block).append Rebate800OrdinaryScanReads1732To1734.block).append Rebate800OrdinaryScanReads1734To1736.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1704To1736
