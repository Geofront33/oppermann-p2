import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1832
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1864

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1832To1834

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1833

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31057,31543)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10393,.truncation 4⟩, ⟨19683,.truncation 2⟩, ⟨20971,.fallback⟩, ⟨28653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15198,.truncation 3⟩, ⟨24168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18505,.truncation 2⟩, ⟨19683,.neighbor⟩, ⟨20483,.truncation 2⟩, ⟨20971,.fallback⟩, ⟨29453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14695,.truncation 3⟩, ⟨14696,.neighbor⟩, ⟨14698,.truncation 3⟩, ⟨14699,.neighbor⟩, ⟨14703,.truncation 3⟩, ⟨15198,.neighbor⟩, ⟨15688,.truncation 3⟩, ⟨23785,.truncation 1⟩, ⟨24168,.neighbor⟩, ⟨24968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18505,.truncation 2⟩, ⟨20483,.neighbor⟩, ⟨20972,.truncation 2⟩, ⟨30253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23785,.truncation 1⟩, ⟨24968,.neighbor⟩, ⟨25768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23785,.truncation 1⟩, ⟨25768,.neighbor⟩, ⟨26256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19683,20971)]
  | 1, true => [(20483,20971)]
  | _, _ => []

end Stage1833

namespace Stage1834

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31053,31543)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10377,.truncation 4⟩, ⟨19671,.truncation 2⟩, ⟨20963,.fallback⟩, ⟨28649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15182,.truncation 3⟩, ⟨24160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18493,.truncation 2⟩, ⟨19671,.neighbor⟩, ⟨20471,.truncation 2⟩, ⟨20962,.fallback⟩, ⟨29449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14693,.truncation 3⟩, ⟨15182,.neighbor⟩, ⟨15676,.truncation 3⟩, ⟨23777,.truncation 1⟩, ⟨24160,.neighbor⟩, ⟨24960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18493,.truncation 2⟩, ⟨20471,.neighbor⟩, ⟨20964,.truncation 2⟩, ⟨30249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23777,.truncation 1⟩, ⟨24960,.neighbor⟩, ⟨25760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23777,.truncation 1⟩, ⟨25760,.neighbor⟩, ⟨26249,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19671,20963)]
  | 1, true => [(20471,20962)]
  | _, _ => []

end Stage1834

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1833.overrides,Stage1833.pieces⟩,Stage1833.quadraticRuns⟩,Stage1833.fullRuns⟩, ⟨⟨⟨Stage1834.overrides,Stage1834.pieces⟩,Stage1834.quadraticRuns⟩,Stage1834.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1834 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5285 (ordinaryHeadBands% 5285,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1832 Rebate800OrdinaryBoundary1832.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1832<headSlot k) (high : headSlot k≤1834) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1833 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1834 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1833=5285 by decide +kernel] at lower
  rw [show firstHeadScore 1834=5289 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5285≤k := lower.trans starts
  have beforeEnd : k<5297 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1832 1834
    Rebate800OrdinaryBoundary1832.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1832To1834

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1834To1836

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1835

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31049,31541)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10361,.truncation 4⟩, ⟨19659,.truncation 2⟩, ⟨20955,.fallback⟩, ⟨28645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15166,.truncation 3⟩, ⟨24152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18481,.truncation 2⟩, ⟨19659,.neighbor⟩, ⟨20459,.truncation 2⟩, ⟨20954,.fallback⟩, ⟨29445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14679,.truncation 3⟩, ⟨14681,.neighbor⟩, ⟨14682,.truncation 3⟩, ⟨15166,.neighbor⟩, ⟨15662,.truncation 3⟩, ⟨23769,.truncation 1⟩, ⟨24152,.neighbor⟩, ⟨24952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18481,.truncation 2⟩, ⟨20459,.neighbor⟩, ⟨20955,.truncation 2⟩, ⟨30245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23769,.truncation 1⟩, ⟨24952,.neighbor⟩, ⟨25752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23769,.truncation 1⟩, ⟨25752,.neighbor⟩, ⟨26244,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19659,20955)]
  | 1, true => [(20459,20954)]
  | _, _ => []

end Stage1835

namespace Stage1836

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31045,31539)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10341,.truncation 4⟩, ⟨19647,.truncation 2⟩, ⟨20943,.fallback⟩, ⟨28641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15150,.truncation 3⟩, ⟨24144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18469,.truncation 2⟩, ⟨19647,.neighbor⟩, ⟨20447,.truncation 2⟩, ⟨20943,.fallback⟩, ⟨29441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14664,.truncation 3⟩, ⟨14665,.neighbor⟩, ⟨14666,.truncation 3⟩, ⟨14667,.neighbor⟩, ⟨14668,.truncation 3⟩, ⟨14674,.neighbor⟩, ⟨14675,.truncation 3⟩, ⟨15150,.neighbor⟩, ⟨15648,.truncation 3⟩, ⟨23761,.truncation 1⟩, ⟨24144,.neighbor⟩, ⟨24944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18469,.truncation 2⟩, ⟨20447,.neighbor⟩, ⟨20944,.truncation 2⟩, ⟨30241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23761,.truncation 1⟩, ⟨24944,.neighbor⟩, ⟨25744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23761,.truncation 1⟩, ⟨25744,.neighbor⟩, ⟨26240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19647,20943)]
  | 1, true => [(20447,20943)]
  | _, _ => []

end Stage1836

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1835.overrides,Stage1835.pieces⟩,Stage1835.quadraticRuns⟩,Stage1835.fullRuns⟩, ⟨⟨⟨Stage1836.overrides,Stage1836.pieces⟩,Stage1836.quadraticRuns⟩,Stage1836.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1836 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5293 (ordinaryHeadBands% 5293,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1834 Rebate800OrdinaryScanReads1832To1834.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1834<headSlot k) (high : headSlot k≤1836) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1835 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1836 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1835=5293 by decide +kernel] at lower
  rw [show firstHeadScore 1836=5297 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5293≤k := lower.trans starts
  have beforeEnd : k<5305 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1834 1836
    Rebate800OrdinaryScanReads1832To1834.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1834To1836

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1836To1838

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1837

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31041,31539)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10324,.truncation 4⟩, ⟨19635,.truncation 2⟩, ⟨20935,.fallback⟩, ⟨28637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15134,.truncation 3⟩, ⟨24136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18457,.truncation 2⟩, ⟨19635,.neighbor⟩, ⟨20435,.truncation 2⟩, ⟨20934,.fallback⟩, ⟨29437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14659,.truncation 3⟩, ⟨14660,.neighbor⟩, ⟨14661,.truncation 3⟩, ⟨15134,.neighbor⟩, ⟨15636,.truncation 3⟩, ⟨23753,.truncation 1⟩, ⟨24136,.neighbor⟩, ⟨24936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18457,.truncation 2⟩, ⟨20435,.neighbor⟩, ⟨20935,.truncation 2⟩, ⟨30237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23753,.truncation 1⟩, ⟨24936,.neighbor⟩, ⟨25736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23753,.truncation 1⟩, ⟨25736,.neighbor⟩, ⟨26232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19635,20935)]
  | 1, true => [(20435,20934)]
  | _, _ => []

end Stage1837

namespace Stage1838

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31037,31537)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10308,.truncation 4⟩, ⟨19623,.truncation 2⟩, ⟨20926,.fallback⟩, ⟨28633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15118,.truncation 3⟩, ⟨24128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18445,.truncation 2⟩, ⟨19623,.neighbor⟩, ⟨20423,.truncation 2⟩, ⟨20926,.fallback⟩, ⟨29433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14646,.truncation 3⟩, ⟨15118,.neighbor⟩, ⟨15622,.truncation 3⟩, ⟨23745,.truncation 1⟩, ⟨24128,.neighbor⟩, ⟨24928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18445,.truncation 2⟩, ⟨20423,.neighbor⟩, ⟨20927,.truncation 2⟩, ⟨30233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23745,.truncation 1⟩, ⟨24928,.neighbor⟩, ⟨25728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23745,.truncation 1⟩, ⟨25728,.neighbor⟩, ⟨26228,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19623,20926)]
  | 1, true => [(20423,20926)]
  | _, _ => []

end Stage1838

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1837.overrides,Stage1837.pieces⟩,Stage1837.quadraticRuns⟩,Stage1837.fullRuns⟩, ⟨⟨⟨Stage1838.overrides,Stage1838.pieces⟩,Stage1838.quadraticRuns⟩,Stage1838.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1838 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5301 (ordinaryHeadBands% 5301,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1836 Rebate800OrdinaryScanReads1834To1836.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1836<headSlot k) (high : headSlot k≤1838) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1837 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1838 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1837=5301 by decide +kernel] at lower
  rw [show firstHeadScore 1838=5305 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5301≤k := lower.trans starts
  have beforeEnd : k<5313 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1836 1838
    Rebate800OrdinaryScanReads1834To1836.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1836To1838

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1838To1840

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1839

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31033,31535)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10289,.truncation 4⟩, ⟨19611,.truncation 2⟩, ⟨20915,.fallback⟩, ⟨28629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15102,.truncation 3⟩, ⟨24120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18433,.truncation 2⟩, ⟨19611,.neighbor⟩, ⟨20411,.truncation 2⟩, ⟨20915,.fallback⟩, ⟨29429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14631,.truncation 3⟩, ⟨14635,.neighbor⟩, ⟨14636,.truncation 3⟩, ⟨14639,.neighbor⟩, ⟨14640,.truncation 3⟩, ⟨14643,.neighbor⟩, ⟨14644,.truncation 3⟩, ⟨15102,.neighbor⟩, ⟨15608,.truncation 3⟩, ⟨23737,.truncation 1⟩, ⟨24120,.neighbor⟩, ⟨24920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18433,.truncation 2⟩, ⟨20411,.neighbor⟩, ⟨20915,.truncation 2⟩, ⟨30229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23737,.truncation 1⟩, ⟨24920,.neighbor⟩, ⟨25720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23737,.truncation 1⟩, ⟨25720,.neighbor⟩, ⟨26224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19611,20915)]
  | 1, true => [(20411,20915)]
  | _, _ => []

end Stage1839

namespace Stage1840

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31029,31535)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10272,.truncation 4⟩, ⟨19599,.truncation 2⟩, ⟨20906,.fallback⟩, ⟨28625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15086,.truncation 3⟩, ⟨24112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18421,.truncation 2⟩, ⟨19599,.neighbor⟩, ⟨20399,.truncation 2⟩, ⟨20906,.fallback⟩, ⟨29425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14621,.truncation 3⟩, ⟨14625,.neighbor⟩, ⟨14629,.truncation 3⟩, ⟨15086,.neighbor⟩, ⟨15596,.truncation 3⟩, ⟨23729,.truncation 1⟩, ⟨24112,.neighbor⟩, ⟨24912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18421,.truncation 2⟩, ⟨20399,.neighbor⟩, ⟨20907,.truncation 2⟩, ⟨30225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23729,.truncation 1⟩, ⟨24912,.neighbor⟩, ⟨25712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23729,.truncation 1⟩, ⟨25712,.neighbor⟩, ⟨26216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19599,20906)]
  | 1, true => [(20399,20906)]
  | _, _ => []

end Stage1840

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1839.overrides,Stage1839.pieces⟩,Stage1839.quadraticRuns⟩,Stage1839.fullRuns⟩, ⟨⟨⟨Stage1840.overrides,Stage1840.pieces⟩,Stage1840.quadraticRuns⟩,Stage1840.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1840 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5309 (ordinaryHeadBands% 5309,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1838 Rebate800OrdinaryScanReads1836To1838.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1838<headSlot k) (high : headSlot k≤1840) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1839 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1840 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1839=5309 by decide +kernel] at lower
  rw [show firstHeadScore 1840=5313 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5309≤k := lower.trans starts
  have beforeEnd : k<5321 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1838 1840
    Rebate800OrdinaryScanReads1836To1838.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1838To1840

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1840To1842

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1841

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31025,31533)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10256,.truncation 4⟩, ⟨19587,.truncation 2⟩, ⟨20898,.fallback⟩, ⟨28621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15070,.truncation 3⟩, ⟨24104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18409,.truncation 2⟩, ⟨19587,.neighbor⟩, ⟨20387,.truncation 2⟩, ⟨20898,.fallback⟩, ⟨29421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14612,.truncation 3⟩, ⟨15070,.neighbor⟩, ⟨15582,.truncation 3⟩, ⟨23721,.truncation 1⟩, ⟨24104,.neighbor⟩, ⟨24904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18409,.truncation 2⟩, ⟨20387,.neighbor⟩, ⟨20899,.truncation 2⟩, ⟨30221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23721,.truncation 1⟩, ⟨24904,.neighbor⟩, ⟨25704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23721,.truncation 1⟩, ⟨25704,.neighbor⟩, ⟨26212,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19587,20898)]
  | 1, true => [(20387,20898)]
  | _, _ => []

end Stage1841

namespace Stage1842

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31021,31531)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10237,.truncation 4⟩, ⟨19575,.truncation 2⟩, ⟨20887,.fallback⟩, ⟨28617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15054,.truncation 3⟩, ⟨24096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18397,.truncation 2⟩, ⟨19575,.neighbor⟩, ⟨20375,.truncation 2⟩, ⟨20887,.fallback⟩, ⟨29417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14599,.truncation 3⟩, ⟨15054,.neighbor⟩, ⟨15568,.truncation 3⟩, ⟨23713,.truncation 1⟩, ⟨24096,.neighbor⟩, ⟨24896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18396,.truncation 2⟩, ⟨20375,.neighbor⟩, ⟨20887,.truncation 2⟩, ⟨30217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23713,.truncation 1⟩, ⟨24896,.neighbor⟩, ⟨25696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23713,.truncation 1⟩, ⟨25696,.neighbor⟩, ⟨26208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19575,20887)]
  | 1, true => [(20375,20887)]
  | _, _ => []

end Stage1842

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1841.overrides,Stage1841.pieces⟩,Stage1841.quadraticRuns⟩,Stage1841.fullRuns⟩, ⟨⟨⟨Stage1842.overrides,Stage1842.pieces⟩,Stage1842.quadraticRuns⟩,Stage1842.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1842 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5317 (ordinaryHeadBands% 5317,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1840 Rebate800OrdinaryScanReads1838To1840.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1840<headSlot k) (high : headSlot k≤1842) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1841 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1842 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1841=5317 by decide +kernel] at lower
  rw [show firstHeadScore 1842=5321 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5317≤k := lower.trans starts
  have beforeEnd : k<5329 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1840 1842
    Rebate800OrdinaryScanReads1838To1840.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1840To1842

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1842To1844

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1843

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31017,31530)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10220,.truncation 4⟩, ⟨19563,.truncation 2⟩, ⟨20878,.fallback⟩, ⟨28613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15038,.truncation 3⟩, ⟨24088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18384,.truncation 2⟩, ⟨19563,.neighbor⟩, ⟨20363,.truncation 2⟩, ⟨20878,.fallback⟩, ⟨29413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14583,.truncation 3⟩, ⟨14584,.neighbor⟩, ⟨14586,.truncation 3⟩, ⟨14590,.neighbor⟩, ⟨14591,.truncation 3⟩, ⟨14596,.neighbor⟩, ⟨14597,.truncation 3⟩, ⟨15038,.neighbor⟩, ⟨15555,.truncation 3⟩, ⟨23705,.truncation 1⟩, ⟨24088,.neighbor⟩, ⟨24888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18384,.truncation 2⟩, ⟨20363,.neighbor⟩, ⟨20879,.truncation 2⟩, ⟨30213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23705,.truncation 1⟩, ⟨24888,.neighbor⟩, ⟨25688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23705,.truncation 1⟩, ⟨25688,.neighbor⟩, ⟨26200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19563,20878)]
  | 1, true => [(20363,20878)]
  | _, _ => []

end Stage1843

namespace Stage1844

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31013,31529)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10204,.truncation 4⟩, ⟨19551,.truncation 2⟩, ⟨20870,.fallback⟩, ⟨28609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15022,.truncation 3⟩, ⟨24080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18372,.truncation 2⟩, ⟨19551,.neighbor⟩, ⟨20351,.truncation 2⟩, ⟨20870,.fallback⟩, ⟨29409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14581,.truncation 3⟩, ⟨15022,.neighbor⟩, ⟨15542,.truncation 3⟩, ⟨23697,.truncation 1⟩, ⟨24080,.neighbor⟩, ⟨24880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18372,.truncation 2⟩, ⟨20351,.neighbor⟩, ⟨20871,.truncation 2⟩, ⟨30209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23697,.truncation 1⟩, ⟨24880,.neighbor⟩, ⟨25680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23697,.truncation 1⟩, ⟨25680,.neighbor⟩, ⟨26196,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19551,20870)]
  | 1, true => [(20351,20870)]
  | _, _ => []

end Stage1844

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1843.overrides,Stage1843.pieces⟩,Stage1843.quadraticRuns⟩,Stage1843.fullRuns⟩, ⟨⟨⟨Stage1844.overrides,Stage1844.pieces⟩,Stage1844.quadraticRuns⟩,Stage1844.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1844 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5325 (ordinaryHeadBands% 5325,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1842 Rebate800OrdinaryScanReads1840To1842.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1842<headSlot k) (high : headSlot k≤1844) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1843 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1844 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1843=5325 by decide +kernel] at lower
  rw [show firstHeadScore 1844=5329 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5325≤k := lower.trans starts
  have beforeEnd : k<5337 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1842 1844
    Rebate800OrdinaryScanReads1840To1842.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1842To1844

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1844To1846

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1845

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31009,31526)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10185,.truncation 4⟩, ⟨19539,.truncation 2⟩, ⟨20859,.fallback⟩, ⟨28605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15006,.truncation 3⟩, ⟨24072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18360,.truncation 2⟩, ⟨19539,.neighbor⟩, ⟨20339,.truncation 2⟩, ⟨20859,.fallback⟩, ⟨29405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14566,.truncation 3⟩, ⟨15006,.neighbor⟩, ⟨15527,.truncation 3⟩, ⟨23689,.truncation 1⟩, ⟨24072,.neighbor⟩, ⟨24872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18360,.truncation 2⟩, ⟨20339,.neighbor⟩, ⟨20859,.truncation 2⟩, ⟨30205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23689,.truncation 1⟩, ⟨24872,.neighbor⟩, ⟨25672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23689,.truncation 1⟩, ⟨25672,.neighbor⟩, ⟨26192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19539,20859)]
  | 1, true => [(20339,20859)]
  | _, _ => []

end Stage1845

namespace Stage1846

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31005,31526)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10168,.truncation 4⟩, ⟨19527,.truncation 2⟩, ⟨20850,.fallback⟩, ⟨28601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14990,.truncation 3⟩, ⟨24064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18348,.truncation 2⟩, ⟨19527,.neighbor⟩, ⟨20327,.truncation 2⟩, ⟨20850,.fallback⟩, ⟨29401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14551,.truncation 3⟩, ⟨14562,.neighbor⟩, ⟨14563,.truncation 3⟩, ⟨14990,.neighbor⟩, ⟨15515,.truncation 3⟩, ⟨23681,.truncation 1⟩, ⟨24064,.neighbor⟩, ⟨24864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18348,.truncation 2⟩, ⟨20327,.neighbor⟩, ⟨20851,.truncation 2⟩, ⟨30201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23681,.truncation 1⟩, ⟨24864,.neighbor⟩, ⟨25664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨31001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23681,.truncation 1⟩, ⟨25664,.neighbor⟩, ⟨26184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19527,20850)]
  | 1, true => [(20327,20850)]
  | _, _ => []

end Stage1846

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1845.overrides,Stage1845.pieces⟩,Stage1845.quadraticRuns⟩,Stage1845.fullRuns⟩, ⟨⟨⟨Stage1846.overrides,Stage1846.pieces⟩,Stage1846.quadraticRuns⟩,Stage1846.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1846 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5333 (ordinaryHeadBands% 5333,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1844 Rebate800OrdinaryScanReads1842To1844.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1844<headSlot k) (high : headSlot k≤1846) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1845 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1846 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1845=5333 by decide +kernel] at lower
  rw [show firstHeadScore 1846=5337 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5333≤k := lower.trans starts
  have beforeEnd : k<5345 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1844 1846
    Rebate800OrdinaryScanReads1842To1844.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1844To1846

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1846To1848

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1847

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31001,31525)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10151,.truncation 4⟩, ⟨19515,.truncation 2⟩, ⟨20842,.fallback⟩, ⟨28597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14974,.truncation 3⟩, ⟨24056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18336,.truncation 2⟩, ⟨19515,.neighbor⟩, ⟨20315,.truncation 2⟩, ⟨20841,.fallback⟩, ⟨29397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14540,.truncation 3⟩, ⟨14542,.neighbor⟩, ⟨14543,.truncation 3⟩, ⟨14545,.neighbor⟩, ⟨14546,.truncation 3⟩, ⟨14974,.neighbor⟩, ⟨15502,.truncation 3⟩, ⟨23673,.truncation 1⟩, ⟨24056,.neighbor⟩, ⟨24856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18336,.truncation 2⟩, ⟨20315,.neighbor⟩, ⟨20843,.truncation 2⟩, ⟨30197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23673,.truncation 1⟩, ⟨24856,.neighbor⟩, ⟨25656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23673,.truncation 1⟩, ⟨25656,.neighbor⟩, ⟨26180,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19515,20842)]
  | 1, true => [(20315,20841)]
  | _, _ => []

end Stage1847

namespace Stage1848

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30997,31522)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10133,.truncation 4⟩, ⟨19503,.truncation 2⟩, ⟨20831,.fallback⟩, ⟨28593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14958,.truncation 3⟩, ⟨24048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18324,.truncation 2⟩, ⟨19503,.neighbor⟩, ⟨20303,.truncation 2⟩, ⟨20831,.fallback⟩, ⟨29393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14533,.truncation 3⟩, ⟨14958,.neighbor⟩, ⟨15487,.truncation 3⟩, ⟨23665,.truncation 1⟩, ⟨24048,.neighbor⟩, ⟨24848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18324,.truncation 2⟩, ⟨20303,.neighbor⟩, ⟨20831,.truncation 2⟩, ⟨30193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23665,.truncation 1⟩, ⟨24848,.neighbor⟩, ⟨25648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23665,.truncation 1⟩, ⟨25648,.neighbor⟩, ⟨26176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19503,20831)]
  | 1, true => [(20303,20831)]
  | _, _ => []

end Stage1848

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1847.overrides,Stage1847.pieces⟩,Stage1847.quadraticRuns⟩,Stage1847.fullRuns⟩, ⟨⟨⟨Stage1848.overrides,Stage1848.pieces⟩,Stage1848.quadraticRuns⟩,Stage1848.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1848 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5341 (ordinaryHeadBands% 5341,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1846 Rebate800OrdinaryScanReads1844To1846.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1846<headSlot k) (high : headSlot k≤1848) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1847 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1848 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1847=5341 by decide +kernel] at lower
  rw [show firstHeadScore 1848=5345 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5341≤k := lower.trans starts
  have beforeEnd : k<5353 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1846 1848
    Rebate800OrdinaryScanReads1844To1846.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1846To1848

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1848To1850

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1849

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30993,31522)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10115,.truncation 4⟩, ⟨19491,.truncation 2⟩, ⟨20822,.fallback⟩, ⟨28589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14942,.truncation 3⟩, ⟨24040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18312,.truncation 2⟩, ⟨19491,.neighbor⟩, ⟨20291,.truncation 2⟩, ⟨20821,.fallback⟩, ⟨29389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14518,.truncation 3⟩, ⟨14942,.neighbor⟩, ⟨15475,.truncation 3⟩, ⟨23657,.truncation 1⟩, ⟨24040,.neighbor⟩, ⟨24840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18312,.truncation 2⟩, ⟨20291,.neighbor⟩, ⟨20823,.truncation 2⟩, ⟨30189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23657,.truncation 1⟩, ⟨24840,.neighbor⟩, ⟨25640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23657,.truncation 1⟩, ⟨25640,.neighbor⟩, ⟨26168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19491,20822)]
  | 1, true => [(20291,20821)]
  | _, _ => []

end Stage1849

namespace Stage1850

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30989,31521)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10099,.truncation 4⟩, ⟨19479,.truncation 2⟩, ⟨20814,.fallback⟩, ⟨28585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14926,.truncation 3⟩, ⟨24032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18300,.truncation 2⟩, ⟨19479,.neighbor⟩, ⟨20279,.truncation 2⟩, ⟨20813,.fallback⟩, ⟨29385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14502,.truncation 3⟩, ⟨14511,.neighbor⟩, ⟨14512,.truncation 3⟩, ⟨14926,.neighbor⟩, ⟨15462,.truncation 3⟩, ⟨23649,.truncation 1⟩, ⟨24032,.neighbor⟩, ⟨24832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18300,.truncation 2⟩, ⟨20279,.neighbor⟩, ⟨20815,.truncation 2⟩, ⟨30185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23649,.truncation 1⟩, ⟨24832,.neighbor⟩, ⟨25632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23649,.truncation 1⟩, ⟨25632,.neighbor⟩, ⟨26164,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19479,20814)]
  | 1, true => [(20279,20813)]
  | _, _ => []

end Stage1850

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1849.overrides,Stage1849.pieces⟩,Stage1849.quadraticRuns⟩,Stage1849.fullRuns⟩, ⟨⟨⟨Stage1850.overrides,Stage1850.pieces⟩,Stage1850.quadraticRuns⟩,Stage1850.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1850 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5349 (ordinaryHeadBands% 5349,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1848 Rebate800OrdinaryScanReads1846To1848.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1848<headSlot k) (high : headSlot k≤1850) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1849 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1850 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1849=5349 by decide +kernel] at lower
  rw [show firstHeadScore 1850=5353 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5349≤k := lower.trans starts
  have beforeEnd : k<5361 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1848 1850
    Rebate800OrdinaryScanReads1846To1848.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1848To1850

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1850To1852

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1851

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30985,31518)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10081,.truncation 4⟩, ⟨19467,.truncation 2⟩, ⟨20803,.fallback⟩, ⟨28581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14910,.truncation 3⟩, ⟨24024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18288,.truncation 2⟩, ⟨19467,.neighbor⟩, ⟨20267,.truncation 2⟩, ⟨20803,.fallback⟩, ⟨29381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14502,.truncation 3⟩, ⟨14910,.neighbor⟩, ⟨15447,.truncation 3⟩, ⟨23641,.truncation 1⟩, ⟨24024,.neighbor⟩, ⟨24824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18288,.truncation 2⟩, ⟨20267,.neighbor⟩, ⟨20803,.truncation 2⟩, ⟨30181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23641,.truncation 1⟩, ⟨24824,.neighbor⟩, ⟨25624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23641,.truncation 1⟩, ⟨25624,.neighbor⟩, ⟨26160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19467,20803)]
  | 1, true => [(20267,20803)]
  | _, _ => []

end Stage1851

namespace Stage1852

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30981,31518)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10063,.truncation 4⟩, ⟨19455,.truncation 2⟩, ⟨20794,.fallback⟩, ⟨28577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14894,.truncation 3⟩, ⟨24016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18276,.truncation 2⟩, ⟨19455,.neighbor⟩, ⟨20255,.truncation 2⟩, ⟨20793,.fallback⟩, ⟨29377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14487,.truncation 3⟩, ⟨14492,.neighbor⟩, ⟨14493,.truncation 3⟩, ⟨14894,.neighbor⟩, ⟨15435,.truncation 3⟩, ⟨23633,.truncation 1⟩, ⟨24016,.neighbor⟩, ⟨24816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18276,.truncation 2⟩, ⟨20255,.neighbor⟩, ⟨20795,.truncation 2⟩, ⟨30177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23633,.truncation 1⟩, ⟨24816,.neighbor⟩, ⟨25616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23633,.truncation 1⟩, ⟨25616,.neighbor⟩, ⟨26152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19455,20794)]
  | 1, true => [(20255,20793)]
  | _, _ => []

end Stage1852

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1851.overrides,Stage1851.pieces⟩,Stage1851.quadraticRuns⟩,Stage1851.fullRuns⟩, ⟨⟨⟨Stage1852.overrides,Stage1852.pieces⟩,Stage1852.quadraticRuns⟩,Stage1852.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1852 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5357 (ordinaryHeadBands% 5357,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1850 Rebate800OrdinaryScanReads1848To1850.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1850<headSlot k) (high : headSlot k≤1852) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1851 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1852 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1851=5357 by decide +kernel] at lower
  rw [show firstHeadScore 1852=5361 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5357≤k := lower.trans starts
  have beforeEnd : k<5369 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1850 1852
    Rebate800OrdinaryScanReads1848To1850.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1850To1852

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1852To1854

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1853

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30977,31517)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10047,.truncation 4⟩, ⟨19443,.truncation 2⟩, ⟨20786,.fallback⟩, ⟨28573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14878,.truncation 3⟩, ⟨24008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18264,.truncation 2⟩, ⟨19443,.neighbor⟩, ⟨20243,.truncation 2⟩, ⟨20785,.fallback⟩, ⟨29373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14472,.truncation 3⟩, ⟨14474,.neighbor⟩, ⟨14475,.truncation 3⟩, ⟨14476,.neighbor⟩, ⟨14477,.truncation 3⟩, ⟨14479,.neighbor⟩, ⟨14481,.truncation 3⟩, ⟨14482,.neighbor⟩, ⟨14483,.truncation 3⟩, ⟨14878,.neighbor⟩, ⟨15422,.truncation 3⟩, ⟨23625,.truncation 1⟩, ⟨24008,.neighbor⟩, ⟨24808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18264,.truncation 2⟩, ⟨20243,.neighbor⟩, ⟨20787,.truncation 2⟩, ⟨30173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23625,.truncation 1⟩, ⟨24808,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23625,.truncation 1⟩, ⟨25608,.neighbor⟩, ⟨26148,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19443,20786)]
  | 1, true => [(20243,20785)]
  | _, _ => []

end Stage1853

namespace Stage1854

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30973,31514)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10029,.truncation 4⟩, ⟨19431,.truncation 2⟩, ⟨20775,.fallback⟩, ⟨28569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14862,.truncation 3⟩, ⟨24000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18252,.truncation 2⟩, ⟨19431,.neighbor⟩, ⟨20231,.truncation 2⟩, ⟨20775,.fallback⟩, ⟨29369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14470,.truncation 3⟩, ⟨14862,.neighbor⟩, ⟨15407,.truncation 3⟩, ⟨23617,.truncation 1⟩, ⟨24000,.neighbor⟩, ⟨24800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18252,.truncation 2⟩, ⟨20231,.neighbor⟩, ⟨20775,.truncation 2⟩, ⟨30169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23617,.truncation 1⟩, ⟨24800,.neighbor⟩, ⟨25600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23617,.truncation 1⟩, ⟨25600,.neighbor⟩, ⟨26143,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19431,20775)]
  | 1, true => [(20231,20775)]
  | _, _ => []

end Stage1854

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1853.overrides,Stage1853.pieces⟩,Stage1853.quadraticRuns⟩,Stage1853.fullRuns⟩, ⟨⟨⟨Stage1854.overrides,Stage1854.pieces⟩,Stage1854.quadraticRuns⟩,Stage1854.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1854 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5365 (ordinaryHeadBands% 5365,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1852 Rebate800OrdinaryScanReads1850To1852.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1852<headSlot k) (high : headSlot k≤1854) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1853 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1854 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1853=5365 by decide +kernel] at lower
  rw [show firstHeadScore 1854=5369 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5365≤k := lower.trans starts
  have beforeEnd : k<5377 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1852 1854
    Rebate800OrdinaryScanReads1850To1852.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1852To1854

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1854To1856

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1855

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30969,31514)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10011,.truncation 4⟩, ⟨19419,.truncation 2⟩, ⟨20766,.fallback⟩, ⟨28565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14846,.truncation 3⟩, ⟨23992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18240,.truncation 2⟩, ⟨19419,.neighbor⟩, ⟨20219,.truncation 2⟩, ⟨20765,.fallback⟩, ⟨29365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14454,.truncation 3⟩, ⟨14846,.neighbor⟩, ⟨15395,.truncation 3⟩, ⟨23609,.truncation 1⟩, ⟨23992,.neighbor⟩, ⟨24792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18240,.truncation 2⟩, ⟨20219,.neighbor⟩, ⟨20767,.truncation 2⟩, ⟨30165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23609,.truncation 1⟩, ⟨24792,.neighbor⟩, ⟨25592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23609,.truncation 1⟩, ⟨25592,.neighbor⟩, ⟨26136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19419,20766)]
  | 1, true => [(20219,20765)]
  | _, _ => []

end Stage1855

namespace Stage1856

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30965,31513)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9995,.truncation 4⟩, ⟨19407,.truncation 2⟩, ⟨20758,.fallback⟩, ⟨28561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14830,.truncation 3⟩, ⟨23984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18228,.truncation 2⟩, ⟨19407,.neighbor⟩, ⟨20207,.truncation 2⟩, ⟨20757,.fallback⟩, ⟨29361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14438,.truncation 3⟩, ⟨14830,.neighbor⟩, ⟨15382,.truncation 3⟩, ⟨23601,.truncation 1⟩, ⟨23984,.neighbor⟩, ⟨24784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18228,.truncation 2⟩, ⟨20207,.neighbor⟩, ⟨20758,.truncation 2⟩, ⟨30161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23601,.truncation 1⟩, ⟨24784,.neighbor⟩, ⟨25584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23601,.truncation 1⟩, ⟨25584,.neighbor⟩, ⟨26132,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19407,20758)]
  | 1, true => [(20207,20757)]
  | _, _ => []

end Stage1856

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1855.overrides,Stage1855.pieces⟩,Stage1855.quadraticRuns⟩,Stage1855.fullRuns⟩, ⟨⟨⟨Stage1856.overrides,Stage1856.pieces⟩,Stage1856.quadraticRuns⟩,Stage1856.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1856 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5373 (ordinaryHeadBands% 5373,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1854 Rebate800OrdinaryScanReads1852To1854.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1854<headSlot k) (high : headSlot k≤1856) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1855 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1856 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1855=5373 by decide +kernel] at lower
  rw [show firstHeadScore 1856=5377 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5373≤k := lower.trans starts
  have beforeEnd : k<5385 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1854 1856
    Rebate800OrdinaryScanReads1852To1854.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1854To1856

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1856To1858

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1857

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30961,31510)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9977,.truncation 4⟩, ⟨19395,.truncation 2⟩, ⟨20747,.fallback⟩, ⟨28557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14814,.truncation 3⟩, ⟨23976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18216,.truncation 2⟩, ⟨19395,.neighbor⟩, ⟨20195,.truncation 2⟩, ⟨20747,.fallback⟩, ⟨29357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14423,.truncation 3⟩, ⟨14427,.neighbor⟩, ⟨14430,.truncation 3⟩, ⟨14433,.neighbor⟩, ⟨14434,.truncation 3⟩, ⟨14814,.neighbor⟩, ⟨15367,.truncation 3⟩, ⟨23593,.truncation 1⟩, ⟨23976,.neighbor⟩, ⟨24776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18216,.truncation 2⟩, ⟨20195,.neighbor⟩, ⟨20747,.truncation 2⟩, ⟨30157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23593,.truncation 1⟩, ⟨24776,.neighbor⟩, ⟨25576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23593,.truncation 1⟩, ⟨25576,.neighbor⟩, ⟨26127,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19395,20747)]
  | 1, true => [(20195,20747)]
  | _, _ => []

end Stage1857

namespace Stage1858

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30957,31510)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9959,.truncation 4⟩, ⟨19383,.truncation 2⟩, ⟨20738,.fallback⟩, ⟨28553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14798,.truncation 3⟩, ⟨23968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18204,.truncation 2⟩, ⟨19383,.neighbor⟩, ⟨20183,.truncation 2⟩, ⟨20737,.fallback⟩, ⟨29353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14419,.truncation 3⟩, ⟨14420,.neighbor⟩, ⟨14422,.truncation 3⟩, ⟨14798,.neighbor⟩, ⟨15355,.truncation 3⟩, ⟨23585,.truncation 1⟩, ⟨23968,.neighbor⟩, ⟨24768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18204,.truncation 2⟩, ⟨20183,.neighbor⟩, ⟨20739,.truncation 2⟩, ⟨30153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23585,.truncation 1⟩, ⟨24768,.neighbor⟩, ⟨25568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23585,.truncation 1⟩, ⟨25568,.neighbor⟩, ⟨26120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19383,20738)]
  | 1, true => [(20183,20737)]
  | _, _ => []

end Stage1858

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1857.overrides,Stage1857.pieces⟩,Stage1857.quadraticRuns⟩,Stage1857.fullRuns⟩, ⟨⟨⟨Stage1858.overrides,Stage1858.pieces⟩,Stage1858.quadraticRuns⟩,Stage1858.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1858 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5381 (ordinaryHeadBands% 5381,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1856 Rebate800OrdinaryScanReads1854To1856.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1856<headSlot k) (high : headSlot k≤1858) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1857 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1858 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1857=5381 by decide +kernel] at lower
  rw [show firstHeadScore 1858=5385 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5381≤k := lower.trans starts
  have beforeEnd : k<5393 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1856 1858
    Rebate800OrdinaryScanReads1854To1856.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1856To1858

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1858To1860

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1859

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30953,31509)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9942,.truncation 4⟩, ⟨19371,.truncation 2⟩, ⟨20730,.fallback⟩, ⟨28549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14782,.truncation 3⟩, ⟨23960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18192,.truncation 2⟩, ⟨19371,.neighbor⟩, ⟨20171,.truncation 2⟩, ⟨20729,.fallback⟩, ⟨29349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14406,.truncation 3⟩, ⟨14782,.neighbor⟩, ⟨15342,.truncation 3⟩, ⟨23577,.truncation 1⟩, ⟨23960,.neighbor⟩, ⟨24760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18192,.truncation 2⟩, ⟨20171,.neighbor⟩, ⟨20730,.truncation 2⟩, ⟨30149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23577,.truncation 1⟩, ⟨24760,.neighbor⟩, ⟨25560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23577,.truncation 1⟩, ⟨25560,.neighbor⟩, ⟨26115,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19371,20730)]
  | 1, true => [(20171,20729)]
  | _, _ => []

end Stage1859

namespace Stage1860

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30949,31506)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9925,.truncation 4⟩, ⟨19359,.truncation 2⟩, ⟨20719,.fallback⟩, ⟨28545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14766,.truncation 3⟩, ⟨23952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18180,.truncation 2⟩, ⟨19359,.neighbor⟩, ⟨20159,.truncation 2⟩, ⟨20719,.fallback⟩, ⟨29345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14401,.truncation 3⟩, ⟨14402,.neighbor⟩, ⟨14403,.truncation 3⟩, ⟨14404,.neighbor⟩, ⟨14405,.truncation 3⟩, ⟨14766,.neighbor⟩, ⟨15327,.truncation 3⟩, ⟨23569,.truncation 1⟩, ⟨23952,.neighbor⟩, ⟨24752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18180,.truncation 2⟩, ⟨20159,.neighbor⟩, ⟨20719,.truncation 2⟩, ⟨30145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23569,.truncation 1⟩, ⟨24752,.neighbor⟩, ⟨25552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23569,.truncation 1⟩, ⟨25552,.neighbor⟩, ⟨26111,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19359,20719)]
  | 1, true => [(20159,20719)]
  | _, _ => []

end Stage1860

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1859.overrides,Stage1859.pieces⟩,Stage1859.quadraticRuns⟩,Stage1859.fullRuns⟩, ⟨⟨⟨Stage1860.overrides,Stage1860.pieces⟩,Stage1860.quadraticRuns⟩,Stage1860.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1860 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5389 (ordinaryHeadBands% 5389,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1858 Rebate800OrdinaryScanReads1856To1858.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1858<headSlot k) (high : headSlot k≤1860) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1859 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1860 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1859=5389 by decide +kernel] at lower
  rw [show firstHeadScore 1860=5393 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5389≤k := lower.trans starts
  have beforeEnd : k<5401 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1858 1860
    Rebate800OrdinaryScanReads1856To1858.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1858To1860

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1860To1862

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1861

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30945,31506)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9906,.truncation 4⟩, ⟨19347,.truncation 2⟩, ⟨20710,.fallback⟩, ⟨28541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14750,.truncation 3⟩, ⟨23944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18168,.truncation 2⟩, ⟨19347,.neighbor⟩, ⟨20147,.truncation 2⟩, ⟨20709,.fallback⟩, ⟨29341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14389,.truncation 3⟩, ⟨14750,.neighbor⟩, ⟨15315,.truncation 3⟩, ⟨23561,.truncation 1⟩, ⟨23944,.neighbor⟩, ⟨24744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18168,.truncation 2⟩, ⟨20147,.neighbor⟩, ⟨20710,.truncation 2⟩, ⟨30141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23561,.truncation 1⟩, ⟨24744,.neighbor⟩, ⟨25544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23561,.truncation 1⟩, ⟨25544,.neighbor⟩, ⟨26104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19347,20710)]
  | 1, true => [(20147,20709)]
  | _, _ => []

end Stage1861

namespace Stage1862

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30941,31505)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9890,.truncation 4⟩, ⟨19335,.truncation 2⟩, ⟨20701,.fallback⟩, ⟨28537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14734,.truncation 3⟩, ⟨23936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18156,.truncation 2⟩, ⟨19335,.neighbor⟩, ⟨20135,.truncation 2⟩, ⟨20701,.fallback⟩, ⟨29337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14374,.truncation 3⟩, ⟨14734,.neighbor⟩, ⟨15302,.truncation 3⟩, ⟨23553,.truncation 1⟩, ⟨23936,.neighbor⟩, ⟨24736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18156,.truncation 2⟩, ⟨20135,.neighbor⟩, ⟨20702,.truncation 2⟩, ⟨30137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23553,.truncation 1⟩, ⟨24736,.neighbor⟩, ⟨25536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23553,.truncation 1⟩, ⟨25536,.neighbor⟩, ⟨26099,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19335,20701)]
  | 1, true => [(20135,20701)]
  | _, _ => []

end Stage1862

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1861.overrides,Stage1861.pieces⟩,Stage1861.quadraticRuns⟩,Stage1861.fullRuns⟩, ⟨⟨⟨Stage1862.overrides,Stage1862.pieces⟩,Stage1862.quadraticRuns⟩,Stage1862.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1862 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5397 (ordinaryHeadBands% 5397,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1860 Rebate800OrdinaryScanReads1858To1860.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1860<headSlot k) (high : headSlot k≤1862) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1861 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1862 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1861=5397 by decide +kernel] at lower
  rw [show firstHeadScore 1862=5401 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5397≤k := lower.trans starts
  have beforeEnd : k<5409 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1860 1862
    Rebate800OrdinaryScanReads1858To1860.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1860To1862

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1862To1864

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1863

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30937,31502)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9873,.truncation 4⟩, ⟨19323,.truncation 2⟩, ⟨20691,.fallback⟩, ⟨28533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14718,.truncation 3⟩, ⟨23928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18144,.truncation 2⟩, ⟨19323,.neighbor⟩, ⟨20123,.truncation 2⟩, ⟨20691,.fallback⟩, ⟨29333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14358,.truncation 3⟩, ⟨14362,.neighbor⟩, ⟨14363,.truncation 3⟩, ⟨14718,.neighbor⟩, ⟨15287,.truncation 3⟩, ⟨23545,.truncation 1⟩, ⟨23928,.neighbor⟩, ⟨24728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18144,.truncation 2⟩, ⟨20123,.neighbor⟩, ⟨20691,.truncation 2⟩, ⟨30133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23545,.truncation 1⟩, ⟨24728,.neighbor⟩, ⟨25528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23545,.truncation 1⟩, ⟨25528,.neighbor⟩, ⟨26095,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19323,20691)]
  | 1, true => [(20123,20691)]
  | _, _ => []

end Stage1863

namespace Stage1864

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30933,31502)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9854,.truncation 4⟩, ⟨19311,.truncation 2⟩, ⟨20682,.fallback⟩, ⟨28529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14702,.truncation 3⟩, ⟨23920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18132,.truncation 2⟩, ⟨19311,.neighbor⟩, ⟨20111,.truncation 2⟩, ⟨20681,.fallback⟩, ⟨29329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14345,.truncation 3⟩, ⟨14346,.neighbor⟩, ⟨14348,.truncation 3⟩, ⟨14349,.neighbor⟩, ⟨14350,.truncation 3⟩, ⟨14351,.neighbor⟩, ⟨14352,.truncation 3⟩, ⟨14353,.neighbor⟩, ⟨14354,.truncation 3⟩, ⟨14702,.neighbor⟩, ⟨15275,.truncation 3⟩, ⟨23537,.truncation 1⟩, ⟨23920,.neighbor⟩, ⟨24720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18132,.truncation 2⟩, ⟨20111,.neighbor⟩, ⟨20682,.truncation 2⟩, ⟨30129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23537,.truncation 1⟩, ⟨24720,.neighbor⟩, ⟨25520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23537,.truncation 1⟩, ⟨25520,.neighbor⟩, ⟨26088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(19311,20682)]
  | 1, true => [(20111,20681)]
  | _, _ => []

end Stage1864

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1863.overrides,Stage1863.pieces⟩,Stage1863.quadraticRuns⟩,Stage1863.fullRuns⟩, ⟨⟨⟨Stage1864.overrides,Stage1864.pieces⟩,Stage1864.quadraticRuns⟩,Stage1864.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1864.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5405 (ordinaryHeadBands% 5405,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1862 Rebate800OrdinaryScanReads1860To1862.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1862<headSlot k) (high : headSlot k≤1864) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1863 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1864 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1863=5405 by decide +kernel] at lower
  rw [show firstHeadScore 1864=5409 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5405≤k := lower.trans starts
  have beforeEnd : k<5417 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1862 1864
    Rebate800OrdinaryScanReads1860To1862.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1862To1864

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1832To1864

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1832 1864 Rebate800OrdinaryBoundary1832.packed Rebate800OrdinaryBoundary1864.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1832To1834.block).append Rebate800OrdinaryScanReads1834To1836.block).append Rebate800OrdinaryScanReads1836To1838.block).append Rebate800OrdinaryScanReads1838To1840.block).append Rebate800OrdinaryScanReads1840To1842.block).append Rebate800OrdinaryScanReads1842To1844.block).append Rebate800OrdinaryScanReads1844To1846.block).append Rebate800OrdinaryScanReads1846To1848.block).append Rebate800OrdinaryScanReads1848To1850.block).append Rebate800OrdinaryScanReads1850To1852.block).append Rebate800OrdinaryScanReads1852To1854.block).append Rebate800OrdinaryScanReads1854To1856.block).append Rebate800OrdinaryScanReads1856To1858.block).append Rebate800OrdinaryScanReads1858To1860.block).append Rebate800OrdinaryScanReads1860To1862.block).append Rebate800OrdinaryScanReads1862To1864.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1832To1864
