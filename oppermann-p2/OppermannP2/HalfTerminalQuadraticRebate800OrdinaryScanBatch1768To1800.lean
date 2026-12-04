import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1768
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1800

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1768To1770

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1769

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31313,31633)]
  | 5 => [(31313,31624)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11510,.truncation 4⟩, ⟨20451,.truncation 2⟩, ⟨21573,.fallback⟩, ⟨28909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16222,.truncation 3⟩, ⟨24680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11508,.truncation 4⟩, ⟨19273,.truncation 2⟩, ⟨20451,.neighbor⟩, ⟨21251,.truncation 2⟩, ⟨21573,.fallback⟩, ⟨29709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15447,.truncation 3⟩, ⟨15449,.neighbor⟩, ⟨15450,.truncation 3⟩, ⟨16222,.neighbor⟩, ⟨16546,.truncation 3⟩, ⟨24297,.truncation 1⟩, ⟨24680,.neighbor⟩, ⟨25480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19273,.truncation 2⟩, ⟨21251,.neighbor⟩, ⟨21574,.truncation 2⟩, ⟨30509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15382,.truncation 3⟩, ⟨16546,.neighbor⟩, ⟨24297,.truncation 1⟩, ⟨25480,.neighbor⟩, ⟨26280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24297,.truncation 1⟩, ⟨26280,.neighbor⟩, ⟨26600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20451,21573)]
  | 1, true => [(21251,21573)]
  | _, _ => []

end Stage1769

namespace Stage1770

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31309,31633)]
  | 5 => [(31309,31624)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11493,.truncation 4⟩, ⟨20439,.truncation 2⟩, ⟨21565,.fallback⟩, ⟨28905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16206,.truncation 3⟩, ⟨24672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11492,.truncation 4⟩, ⟨19261,.truncation 2⟩, ⟨20439,.neighbor⟩, ⟨21239,.truncation 2⟩, ⟨21565,.fallback⟩, ⟨29705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15432,.truncation 3⟩, ⟨15433,.neighbor⟩, ⟨15444,.truncation 3⟩, ⟨16206,.neighbor⟩, ⟨16534,.truncation 3⟩, ⟨24289,.truncation 1⟩, ⟨24672,.neighbor⟩, ⟨25472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19261,.truncation 2⟩, ⟨21239,.neighbor⟩, ⟨21566,.truncation 2⟩, ⟨30505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15368,.truncation 3⟩, ⟨15371,.neighbor⟩, ⟨15372,.truncation 3⟩, ⟨16534,.neighbor⟩, ⟨24289,.truncation 1⟩, ⟨25472,.neighbor⟩, ⟨26272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24289,.truncation 1⟩, ⟨26272,.neighbor⟩, ⟨26595,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20439,21565)]
  | 1, true => [(21239,21565)]
  | _, _ => []

end Stage1770

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1769.overrides,Stage1769.pieces⟩,Stage1769.quadraticRuns⟩,Stage1769.fullRuns⟩, ⟨⟨⟨Stage1770.overrides,Stage1770.pieces⟩,Stage1770.quadraticRuns⟩,Stage1770.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1770 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5029 (ordinaryHeadBands% 5029,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1768 Rebate800OrdinaryBoundary1768.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1768<headSlot k) (high : headSlot k≤1770) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1769 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1770 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1769=5029 by decide +kernel] at lower
  rw [show firstHeadScore 1770=5033 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5029≤k := lower.trans starts
  have beforeEnd : k<5041 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1768 1770
    Rebate800OrdinaryBoundary1768.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1768To1770

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1770To1772

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1771

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31305,31629)]
  | 5 => [(31305,31621)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11474,.truncation 4⟩, ⟨20427,.truncation 2⟩, ⟨21555,.fallback⟩, ⟨28901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16190,.truncation 3⟩, ⟨24664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11473,.truncation 4⟩, ⟨19249,.truncation 2⟩, ⟨20427,.neighbor⟩, ⟨21227,.truncation 2⟩, ⟨21555,.fallback⟩, ⟨29701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15427,.truncation 3⟩, ⟨15428,.neighbor⟩, ⟨15429,.truncation 3⟩, ⟨16190,.neighbor⟩, ⟨16518,.truncation 3⟩, ⟨24281,.truncation 1⟩, ⟨24664,.neighbor⟩, ⟨25464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19249,.truncation 2⟩, ⟨21227,.neighbor⟩, ⟨21555,.truncation 2⟩, ⟨30501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15358,.truncation 3⟩, ⟨15360,.neighbor⟩, ⟨15361,.truncation 3⟩, ⟨16518,.neighbor⟩, ⟨24281,.truncation 1⟩, ⟨25464,.neighbor⟩, ⟨26264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24281,.truncation 1⟩, ⟨26264,.neighbor⟩, ⟨26591,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20427,21555)]
  | 1, true => [(21227,21555)]
  | _, _ => []

end Stage1771

namespace Stage1772

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31301,31629)]
  | 5 => [(31301,31619)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11458,.truncation 4⟩, ⟨20415,.truncation 2⟩, ⟨21545,.fallback⟩, ⟨28897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16174,.truncation 3⟩, ⟨24656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11455,.truncation 4⟩, ⟨19237,.truncation 2⟩, ⟨20415,.neighbor⟩, ⟨21215,.truncation 2⟩, ⟨21544,.fallback⟩, ⟨29697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15414,.truncation 3⟩, ⟨16174,.neighbor⟩, ⟨16506,.truncation 3⟩, ⟨24273,.truncation 1⟩, ⟨24656,.neighbor⟩, ⟨25456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19237,.truncation 2⟩, ⟨21215,.neighbor⟩, ⟨21546,.truncation 2⟩, ⟨30497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15349,.truncation 3⟩, ⟨16506,.neighbor⟩, ⟨24273,.truncation 1⟩, ⟨25456,.neighbor⟩, ⟨26256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24273,.truncation 1⟩, ⟨26256,.neighbor⟩, ⟨26584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20415,21545)]
  | 1, true => [(21215,21544)]
  | _, _ => []

end Stage1772

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1771.overrides,Stage1771.pieces⟩,Stage1771.quadraticRuns⟩,Stage1771.fullRuns⟩, ⟨⟨⟨Stage1772.overrides,Stage1772.pieces⟩,Stage1772.quadraticRuns⟩,Stage1772.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1772 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5037 (ordinaryHeadBands% 5037,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1770 Rebate800OrdinaryScanReads1768To1770.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1770<headSlot k) (high : headSlot k≤1772) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1771 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1772 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1771=5037 by decide +kernel] at lower
  rw [show firstHeadScore 1772=5041 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5037≤k := lower.trans starts
  have beforeEnd : k<5049 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1770 1772
    Rebate800OrdinaryScanReads1768To1770.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1770To1772

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1772To1774

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1773

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31297,31629)]
  | 5 => [(31297,31619)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11441,.truncation 4⟩, ⟨20403,.truncation 2⟩, ⟨21537,.fallback⟩, ⟨28893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16158,.truncation 3⟩, ⟨24648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11439,.truncation 4⟩, ⟨19225,.truncation 2⟩, ⟨20403,.neighbor⟩, ⟨21203,.truncation 2⟩, ⟨21536,.fallback⟩, ⟨29693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15400,.truncation 3⟩, ⟨15403,.neighbor⟩, ⟨15404,.truncation 3⟩, ⟨15407,.neighbor⟩, ⟨15408,.truncation 3⟩, ⟨16158,.neighbor⟩, ⟨16494,.truncation 3⟩, ⟨24265,.truncation 1⟩, ⟨24648,.neighbor⟩, ⟨25448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19225,.truncation 2⟩, ⟨21203,.neighbor⟩, ⟨21537,.truncation 2⟩, ⟨30493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15335,.truncation 3⟩, ⟨16494,.neighbor⟩, ⟨24265,.truncation 1⟩, ⟨25448,.neighbor⟩, ⟨26248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24265,.truncation 1⟩, ⟨26248,.neighbor⟩, ⟨26578,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20403,21537)]
  | 1, true => [(21203,21536)]
  | _, _ => []

end Stage1773

namespace Stage1774

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31293,31625)]
  | 5 => [(31293,31617)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11421,.truncation 4⟩, ⟨20391,.truncation 2⟩, ⟨21527,.fallback⟩, ⟨28889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16142,.truncation 3⟩, ⟨24640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11421,.truncation 4⟩, ⟨19213,.truncation 2⟩, ⟨20391,.neighbor⟩, ⟨21191,.truncation 2⟩, ⟨21527,.fallback⟩, ⟨29689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15390,.truncation 3⟩, ⟨15391,.neighbor⟩, ⟨15393,.truncation 3⟩, ⟨15394,.neighbor⟩, ⟨15397,.truncation 3⟩, ⟨16142,.neighbor⟩, ⟨16478,.truncation 3⟩, ⟨24257,.truncation 1⟩, ⟨24640,.neighbor⟩, ⟨25440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19213,.truncation 2⟩, ⟨21191,.neighbor⟩, ⟨21527,.truncation 2⟩, ⟨30489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15319,.truncation 3⟩, ⟨15320,.neighbor⟩, ⟨15329,.truncation 3⟩, ⟨15330,.neighbor⟩, ⟨15332,.truncation 3⟩, ⟨16478,.neighbor⟩, ⟨24257,.truncation 1⟩, ⟨25440,.neighbor⟩, ⟨26240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24257,.truncation 1⟩, ⟨26240,.neighbor⟩, ⟨26574,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20391,21527)]
  | 1, true => [(21191,21527)]
  | _, _ => []

end Stage1774

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1773.overrides,Stage1773.pieces⟩,Stage1773.quadraticRuns⟩,Stage1773.fullRuns⟩, ⟨⟨⟨Stage1774.overrides,Stage1774.pieces⟩,Stage1774.quadraticRuns⟩,Stage1774.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1774 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5045 (ordinaryHeadBands% 5045,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1772 Rebate800OrdinaryScanReads1770To1772.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1772<headSlot k) (high : headSlot k≤1774) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1773 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1774 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1773=5045 by decide +kernel] at lower
  rw [show firstHeadScore 1774=5049 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5045≤k := lower.trans starts
  have beforeEnd : k<5057 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1772 1774
    Rebate800OrdinaryScanReads1770To1772.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1772To1774

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1774To1776

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1775

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31289,31625)]
  | 5 => [(31289,31615)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11405,.truncation 4⟩, ⟨20379,.truncation 2⟩, ⟨21517,.fallback⟩, ⟨28885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16126,.truncation 3⟩, ⟨24632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11403,.truncation 4⟩, ⟨19201,.truncation 2⟩, ⟨20379,.neighbor⟩, ⟨21179,.truncation 2⟩, ⟨21516,.fallback⟩, ⟨29685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15380,.truncation 3⟩, ⟨16126,.neighbor⟩, ⟨16466,.truncation 3⟩, ⟨24249,.truncation 1⟩, ⟨24632,.neighbor⟩, ⟨25432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19201,.truncation 2⟩, ⟨21179,.neighbor⟩, ⟨21517,.truncation 2⟩, ⟨30485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15304,.truncation 3⟩, ⟨15305,.neighbor⟩, ⟨15308,.truncation 3⟩, ⟨15309,.neighbor⟩, ⟨15314,.truncation 3⟩, ⟨15315,.neighbor⟩, ⟨15316,.truncation 3⟩, ⟨16466,.neighbor⟩, ⟨24249,.truncation 1⟩, ⟨25432,.neighbor⟩, ⟨26232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24249,.truncation 1⟩, ⟨26232,.neighbor⟩, ⟨26568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20379,21517)]
  | 1, true => [(21179,21516)]
  | _, _ => []

end Stage1775

namespace Stage1776

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31285,31624)]
  | 5 => [(31285,31615)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11389,.truncation 4⟩, ⟨20367,.truncation 2⟩, ⟨21508,.fallback⟩, ⟨28881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16110,.truncation 3⟩, ⟨24624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11387,.truncation 4⟩, ⟨19189,.truncation 2⟩, ⟨20367,.neighbor⟩, ⟨21167,.truncation 2⟩, ⟨21508,.fallback⟩, ⟨29681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15366,.truncation 3⟩, ⟨16110,.neighbor⟩, ⟨16453,.truncation 3⟩, ⟨24241,.truncation 1⟩, ⟨24624,.neighbor⟩, ⟨25424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19189,.truncation 2⟩, ⟨21167,.neighbor⟩, ⟨21509,.truncation 2⟩, ⟨30481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15293,.truncation 3⟩, ⟨15295,.neighbor⟩, ⟨15301,.truncation 3⟩, ⟨16453,.neighbor⟩, ⟨24241,.truncation 1⟩, ⟨25424,.neighbor⟩, ⟨26224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24241,.truncation 1⟩, ⟨26224,.neighbor⟩, ⟨26562,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20367,21508)]
  | 1, true => [(21167,21508)]
  | _, _ => []

end Stage1776

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1775.overrides,Stage1775.pieces⟩,Stage1775.quadraticRuns⟩,Stage1775.fullRuns⟩, ⟨⟨⟨Stage1776.overrides,Stage1776.pieces⟩,Stage1776.quadraticRuns⟩,Stage1776.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1776 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5053 (ordinaryHeadBands% 5053,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1774 Rebate800OrdinaryScanReads1772To1774.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1774<headSlot k) (high : headSlot k≤1776) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1775 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1776 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1775=5053 by decide +kernel] at lower
  rw [show firstHeadScore 1776=5057 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5053≤k := lower.trans starts
  have beforeEnd : k<5065 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1774 1776
    Rebate800OrdinaryScanReads1772To1774.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1774To1776

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1776To1778

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1777

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31281,31621)]
  | 5 => [(31281,31613)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11369,.truncation 4⟩, ⟨20355,.truncation 2⟩, ⟨21499,.fallback⟩, ⟨28877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16094,.truncation 3⟩, ⟨24616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11369,.truncation 4⟩, ⟨19177,.truncation 2⟩, ⟨20355,.neighbor⟩, ⟨21155,.truncation 2⟩, ⟨21499,.fallback⟩, ⟨29677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15351,.truncation 3⟩, ⟨15352,.neighbor⟩, ⟨15353,.truncation 3⟩, ⟨15357,.neighbor⟩, ⟨15358,.truncation 3⟩, ⟨16094,.neighbor⟩, ⟨16438,.truncation 3⟩, ⟨24233,.truncation 1⟩, ⟨24616,.neighbor⟩, ⟨25416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19177,.truncation 2⟩, ⟨21155,.neighbor⟩, ⟨21499,.truncation 2⟩, ⟨30477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15285,.truncation 3⟩, ⟨16438,.neighbor⟩, ⟨24233,.truncation 1⟩, ⟨25416,.neighbor⟩, ⟨26216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24233,.truncation 1⟩, ⟨26216,.neighbor⟩, ⟨26558,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20355,21499)]
  | 1, true => [(21155,21499)]
  | _, _ => []

end Stage1777

namespace Stage1778

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31277,31620)]
  | 5 => [(31277,31610)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11353,.truncation 4⟩, ⟨20343,.truncation 2⟩, ⟨21488,.fallback⟩, ⟨28873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16078,.truncation 3⟩, ⟨24608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11350,.truncation 4⟩, ⟨19165,.truncation 2⟩, ⟨20343,.neighbor⟩, ⟨21143,.truncation 2⟩, ⟨21488,.fallback⟩, ⟨29673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15346,.truncation 3⟩, ⟨15347,.neighbor⟩, ⟨15349,.truncation 3⟩, ⟨16078,.neighbor⟩, ⟨16425,.truncation 3⟩, ⟨24225,.truncation 1⟩, ⟨24608,.neighbor⟩, ⟨25408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19165,.truncation 2⟩, ⟨21143,.neighbor⟩, ⟨21489,.truncation 2⟩, ⟨30473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15272,.truncation 3⟩, ⟨16425,.neighbor⟩, ⟨24225,.truncation 1⟩, ⟨25408,.neighbor⟩, ⟨26208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24225,.truncation 1⟩, ⟨26208,.neighbor⟩, ⟨26552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20343,21488)]
  | 1, true => [(21143,21488)]
  | _, _ => []

end Stage1778

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1777.overrides,Stage1777.pieces⟩,Stage1777.quadraticRuns⟩,Stage1777.fullRuns⟩, ⟨⟨⟨Stage1778.overrides,Stage1778.pieces⟩,Stage1778.quadraticRuns⟩,Stage1778.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1778 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5061 (ordinaryHeadBands% 5061,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1776 Rebate800OrdinaryScanReads1774To1776.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1776<headSlot k) (high : headSlot k≤1778) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1777 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1778 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1777=5061 by decide +kernel] at lower
  rw [show firstHeadScore 1778=5065 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5061≤k := lower.trans starts
  have beforeEnd : k<5073 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1776 1778
    Rebate800OrdinaryScanReads1774To1776.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1776To1778

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1778To1780

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1779

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31273,31620)]
  | 5 => [(31273,31610)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11336,.truncation 4⟩, ⟨20331,.truncation 2⟩, ⟨21480,.fallback⟩, ⟨28869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16062,.truncation 3⟩, ⟨24600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11334,.truncation 4⟩, ⟨19153,.truncation 2⟩, ⟨20331,.neighbor⟩, ⟨21131,.truncation 2⟩, ⟨21479,.fallback⟩, ⟨29669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15333,.truncation 3⟩, ⟨15334,.neighbor⟩, ⟨15335,.truncation 3⟩, ⟨16062,.neighbor⟩, ⟨16413,.truncation 3⟩, ⟨24217,.truncation 1⟩, ⟨24600,.neighbor⟩, ⟨25400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19153,.truncation 2⟩, ⟨21131,.neighbor⟩, ⟨21481,.truncation 2⟩, ⟨30469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15262,.truncation 3⟩, ⟨15263,.neighbor⟩, ⟨15265,.truncation 3⟩, ⟨15266,.neighbor⟩, ⟨15267,.truncation 3⟩, ⟨16413,.neighbor⟩, ⟨24217,.truncation 1⟩, ⟨25400,.neighbor⟩, ⟨26200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24217,.truncation 1⟩, ⟨26200,.neighbor⟩, ⟨26546,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20331,21480)]
  | 1, true => [(21131,21479)]
  | _, _ => []

end Stage1779

namespace Stage1780

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31269,31617)]
  | 5 => [(31269,31609)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11317,.truncation 4⟩, ⟨20319,.truncation 2⟩, ⟨21471,.fallback⟩, ⟨28865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16046,.truncation 3⟩, ⟨24592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11317,.truncation 4⟩, ⟨19141,.truncation 2⟩, ⟨20319,.neighbor⟩, ⟨21119,.truncation 2⟩, ⟨21471,.fallback⟩, ⟨29665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15318,.truncation 3⟩, ⟨15321,.neighbor⟩, ⟨15322,.truncation 3⟩, ⟨15323,.neighbor⟩, ⟨15324,.truncation 3⟩, ⟨15325,.neighbor⟩, ⟨15326,.truncation 3⟩, ⟨16046,.neighbor⟩, ⟨16398,.truncation 3⟩, ⟨24209,.truncation 1⟩, ⟨24592,.neighbor⟩, ⟨25392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19141,.truncation 2⟩, ⟨21119,.neighbor⟩, ⟨21471,.truncation 2⟩, ⟨30465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15253,.truncation 3⟩, ⟨16398,.neighbor⟩, ⟨24209,.truncation 1⟩, ⟨25392,.neighbor⟩, ⟨26192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24209,.truncation 1⟩, ⟨26192,.neighbor⟩, ⟨26541,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20319,21471)]
  | 1, true => [(21119,21471)]
  | _, _ => []

end Stage1780

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1779.overrides,Stage1779.pieces⟩,Stage1779.quadraticRuns⟩,Stage1779.fullRuns⟩, ⟨⟨⟨Stage1780.overrides,Stage1780.pieces⟩,Stage1780.quadraticRuns⟩,Stage1780.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1780 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5069 (ordinaryHeadBands% 5069,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1778 Rebate800OrdinaryScanReads1776To1778.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1778<headSlot k) (high : headSlot k≤1780) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1779 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1780 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1779=5069 by decide +kernel] at lower
  rw [show firstHeadScore 1780=5073 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5069≤k := lower.trans starts
  have beforeEnd : k<5081 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1778 1780
    Rebate800OrdinaryScanReads1776To1778.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1778To1780

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1780To1782

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1781

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31265,31616)]
  | 5 => [(31265,31606)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11300,.truncation 4⟩, ⟨20307,.truncation 2⟩, ⟨21460,.fallback⟩, ⟨28861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16030,.truncation 3⟩, ⟨24584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11298,.truncation 4⟩, ⟨19129,.truncation 2⟩, ⟨20307,.neighbor⟩, ⟨21107,.truncation 2⟩, ⟨21459,.fallback⟩, ⟨29661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15302,.truncation 3⟩, ⟨15303,.neighbor⟩, ⟨15304,.truncation 3⟩, ⟨15306,.neighbor⟩, ⟨15308,.truncation 3⟩, ⟨15310,.neighbor⟩, ⟨15311,.truncation 3⟩, ⟨15313,.neighbor⟩, ⟨15314,.truncation 3⟩, ⟨15315,.neighbor⟩, ⟨15316,.truncation 3⟩, ⟨16030,.neighbor⟩, ⟨16385,.truncation 3⟩, ⟨24201,.truncation 1⟩, ⟨24584,.neighbor⟩, ⟨25384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19129,.truncation 2⟩, ⟨21107,.neighbor⟩, ⟨21460,.truncation 2⟩, ⟨30461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨15237,.truncation 3⟩, ⟨16385,.neighbor⟩, ⟨24201,.truncation 1⟩, ⟨25384,.neighbor⟩, ⟨26184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24201,.truncation 1⟩, ⟨26184,.neighbor⟩, ⟨26536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20307,21460)]
  | 1, true => [(21107,21459)]
  | _, _ => []

end Stage1781

namespace Stage1782

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31261,31616)]
  | 5 => [(31261,31605)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11284,.truncation 4⟩, ⟨20295,.truncation 2⟩, ⟨21452,.fallback⟩, ⟨28857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨16014,.truncation 3⟩, ⟨24576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11281,.truncation 4⟩, ⟨19117,.truncation 2⟩, ⟨20295,.neighbor⟩, ⟨21095,.truncation 2⟩, ⟨21451,.fallback⟩, ⟨29657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15293,.truncation 3⟩, ⟨15295,.neighbor⟩, ⟨15301,.truncation 3⟩, ⟨16014,.neighbor⟩, ⟨16373,.truncation 3⟩, ⟨24193,.truncation 1⟩, ⟨24576,.neighbor⟩, ⟨25376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19117,.truncation 2⟩, ⟨21095,.neighbor⟩, ⟨21452,.truncation 2⟩, ⟨30457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16373,.neighbor⟩, ⟨24193,.truncation 1⟩, ⟨25376,.neighbor⟩, ⟨26176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24193,.truncation 1⟩, ⟨26176,.neighbor⟩, ⟨26529,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20295,21452)]
  | 1, true => [(21095,21451)]
  | _, _ => []

end Stage1782

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1781.overrides,Stage1781.pieces⟩,Stage1781.quadraticRuns⟩,Stage1781.fullRuns⟩, ⟨⟨⟨Stage1782.overrides,Stage1782.pieces⟩,Stage1782.quadraticRuns⟩,Stage1782.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1782 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5077 (ordinaryHeadBands% 5077,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1780 Rebate800OrdinaryScanReads1778To1780.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1780<headSlot k) (high : headSlot k≤1782) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1781 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1782 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1781=5077 by decide +kernel] at lower
  rw [show firstHeadScore 1782=5081 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5077≤k := lower.trans starts
  have beforeEnd : k<5089 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1780 1782
    Rebate800OrdinaryScanReads1778To1780.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1780To1782

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1782To1784

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1783

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31257,31613)]
  | 5 => [(31257,31605)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11265,.truncation 4⟩, ⟨20283,.truncation 2⟩, ⟨21443,.fallback⟩, ⟨28853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15998,.truncation 3⟩, ⟨24568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11265,.truncation 4⟩, ⟨19105,.truncation 2⟩, ⟨20283,.neighbor⟩, ⟨21083,.truncation 2⟩, ⟨21443,.fallback⟩, ⟨29653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15285,.truncation 3⟩, ⟨15998,.neighbor⟩, ⟨16358,.truncation 3⟩, ⟨24185,.truncation 1⟩, ⟨24568,.neighbor⟩, ⟨25368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19105,.truncation 2⟩, ⟨21083,.neighbor⟩, ⟨21443,.truncation 2⟩, ⟨30453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16358,.neighbor⟩, ⟨24185,.truncation 1⟩, ⟨25368,.neighbor⟩, ⟨26168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24185,.truncation 1⟩, ⟨26168,.neighbor⟩, ⟨26525,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20283,21443)]
  | 1, true => [(21083,21443)]
  | _, _ => []

end Stage1783

namespace Stage1784

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31253,31611)]
  | 5 => [(31253,31601)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11248,.truncation 4⟩, ⟨20271,.truncation 2⟩, ⟨21431,.fallback⟩, ⟨28849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15982,.truncation 3⟩, ⟨24560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11245,.truncation 4⟩, ⟨19093,.truncation 2⟩, ⟨20271,.neighbor⟩, ⟨21071,.truncation 2⟩, ⟨21431,.fallback⟩, ⟨29649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15270,.truncation 3⟩, ⟨15982,.neighbor⟩, ⟨16344,.truncation 3⟩, ⟨24177,.truncation 1⟩, ⟨24560,.neighbor⟩, ⟨25360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19093,.truncation 2⟩, ⟨21071,.neighbor⟩, ⟨21432,.truncation 2⟩, ⟨30449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16344,.neighbor⟩, ⟨24177,.truncation 1⟩, ⟨25360,.neighbor⟩, ⟨26160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24177,.truncation 1⟩, ⟨26160,.neighbor⟩, ⟨26520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20271,21431)]
  | 1, true => [(21071,21431)]
  | _, _ => []

end Stage1784

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1783.overrides,Stage1783.pieces⟩,Stage1783.quadraticRuns⟩,Stage1783.fullRuns⟩, ⟨⟨⟨Stage1784.overrides,Stage1784.pieces⟩,Stage1784.quadraticRuns⟩,Stage1784.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1784 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5085 (ordinaryHeadBands% 5085,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1782 Rebate800OrdinaryScanReads1780To1782.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1782<headSlot k) (high : headSlot k≤1784) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1783 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1784 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1783=5085 by decide +kernel] at lower
  rw [show firstHeadScore 1784=5089 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5085≤k := lower.trans starts
  have beforeEnd : k<5097 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1782 1784
    Rebate800OrdinaryScanReads1780To1782.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1782To1784

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1784To1786

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1785

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31249,31611)]
  | 5 => [(31249,31601)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11231,.truncation 4⟩, ⟨20259,.truncation 2⟩, ⟨21423,.fallback⟩, ⟨28845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15966,.truncation 3⟩, ⟨24552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11229,.truncation 4⟩, ⟨19081,.truncation 2⟩, ⟨20259,.neighbor⟩, ⟨21059,.truncation 2⟩, ⟨21423,.fallback⟩, ⟨29645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15262,.truncation 3⟩, ⟨15263,.neighbor⟩, ⟨15265,.truncation 3⟩, ⟨15966,.neighbor⟩, ⟨16332,.truncation 3⟩, ⟨24169,.truncation 1⟩, ⟨24552,.neighbor⟩, ⟨25352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19081,.truncation 2⟩, ⟨21059,.neighbor⟩, ⟨21424,.truncation 2⟩, ⟨30445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16332,.neighbor⟩, ⟨24169,.truncation 1⟩, ⟨25352,.neighbor⟩, ⟨26152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24169,.truncation 1⟩, ⟨26152,.neighbor⟩, ⟨26513,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20259,21423)]
  | 1, true => [(21059,21423)]
  | _, _ => []

end Stage1785

namespace Stage1786

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31245,31609)]
  | 5 => [(31245,31601)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11213,.truncation 4⟩, ⟨20247,.truncation 2⟩, ⟨21415,.fallback⟩, ⟨28841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15950,.truncation 3⟩, ⟨24544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11213,.truncation 4⟩, ⟨19069,.truncation 2⟩, ⟨20247,.neighbor⟩, ⟨21047,.truncation 2⟩, ⟨21414,.fallback⟩, ⟨29641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15253,.truncation 3⟩, ⟨15950,.neighbor⟩, ⟨16318,.truncation 3⟩, ⟨24161,.truncation 1⟩, ⟨24544,.neighbor⟩, ⟨25344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19069,.truncation 2⟩, ⟨21047,.neighbor⟩, ⟨21415,.truncation 2⟩, ⟨30441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16318,.neighbor⟩, ⟨24161,.truncation 1⟩, ⟨25344,.neighbor⟩, ⟨26144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24161,.truncation 1⟩, ⟨26144,.neighbor⟩, ⟨26509,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20247,21415)]
  | 1, true => [(21047,21414)]
  | _, _ => []

end Stage1786

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1785.overrides,Stage1785.pieces⟩,Stage1785.quadraticRuns⟩,Stage1785.fullRuns⟩, ⟨⟨⟨Stage1786.overrides,Stage1786.pieces⟩,Stage1786.quadraticRuns⟩,Stage1786.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1786 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5093 (ordinaryHeadBands% 5093,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1784 Rebate800OrdinaryScanReads1782To1784.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1784<headSlot k) (high : headSlot k≤1786) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1785 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1786 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1785=5093 by decide +kernel] at lower
  rw [show firstHeadScore 1786=5097 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5093≤k := lower.trans starts
  have beforeEnd : k<5105 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1784 1786
    Rebate800OrdinaryScanReads1782To1784.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1784To1786

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1786To1788

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1787

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31241,31607)]
  | 5 => [(31241,31597)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11195,.truncation 4⟩, ⟨20235,.truncation 2⟩, ⟨21403,.fallback⟩, ⟨28837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15934,.truncation 3⟩, ⟨24536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11193,.truncation 4⟩, ⟨19057,.truncation 2⟩, ⟨20235,.neighbor⟩, ⟨21035,.truncation 2⟩, ⟨21403,.fallback⟩, ⟨29637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15237,.truncation 3⟩, ⟨15934,.neighbor⟩, ⟨16304,.truncation 3⟩, ⟨24153,.truncation 1⟩, ⟨24536,.neighbor⟩, ⟨25336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19057,.truncation 2⟩, ⟨21035,.neighbor⟩, ⟨21404,.truncation 2⟩, ⟨30437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16304,.neighbor⟩, ⟨24153,.truncation 1⟩, ⟨25336,.neighbor⟩, ⟨26136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24153,.truncation 1⟩, ⟨26136,.neighbor⟩, ⟨26504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20235,21403)]
  | 1, true => [(21035,21403)]
  | _, _ => []

end Stage1787

namespace Stage1788

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31237,31607)]
  | 5 => [(31237,31597)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11179,.truncation 4⟩, ⟨20223,.truncation 2⟩, ⟨21395,.fallback⟩, ⟨28833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15918,.truncation 3⟩, ⟨24528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11177,.truncation 4⟩, ⟨19045,.truncation 2⟩, ⟨20223,.neighbor⟩, ⟨21023,.truncation 2⟩, ⟨21394,.fallback⟩, ⟨29633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15223,.truncation 3⟩, ⟨15224,.neighbor⟩, ⟨15225,.truncation 3⟩, ⟨15226,.neighbor⟩, ⟨15227,.truncation 3⟩, ⟨15229,.neighbor⟩, ⟨15230,.truncation 3⟩, ⟨15918,.neighbor⟩, ⟨16292,.truncation 3⟩, ⟨24145,.truncation 1⟩, ⟨24528,.neighbor⟩, ⟨25328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19045,.truncation 2⟩, ⟨21023,.neighbor⟩, ⟨21396,.truncation 2⟩, ⟨30433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16292,.neighbor⟩, ⟨24145,.truncation 1⟩, ⟨25328,.neighbor⟩, ⟨26128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24145,.truncation 1⟩, ⟨26128,.neighbor⟩, ⟨26497,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20223,21395)]
  | 1, true => [(21023,21394)]
  | _, _ => []

end Stage1788

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1787.overrides,Stage1787.pieces⟩,Stage1787.quadraticRuns⟩,Stage1787.fullRuns⟩, ⟨⟨⟨Stage1788.overrides,Stage1788.pieces⟩,Stage1788.quadraticRuns⟩,Stage1788.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1788 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5101 (ordinaryHeadBands% 5101,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1786 Rebate800OrdinaryScanReads1784To1786.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1786<headSlot k) (high : headSlot k≤1788) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1787 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1788 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1787=5101 by decide +kernel] at lower
  rw [show firstHeadScore 1788=5105 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5101≤k := lower.trans starts
  have beforeEnd : k<5113 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1786 1788
    Rebate800OrdinaryScanReads1784To1786.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1786To1788

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1788To1790

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1789

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31233,31605)]
  | 5 => [(31233,31596)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11161,.truncation 4⟩, ⟨20211,.truncation 2⟩, ⟨21387,.fallback⟩, ⟨28829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15902,.truncation 3⟩, ⟨24520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11160,.truncation 4⟩, ⟨19033,.truncation 2⟩, ⟨20211,.neighbor⟩, ⟨21011,.truncation 2⟩, ⟨21386,.fallback⟩, ⟨29629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15213,.truncation 3⟩, ⟨15216,.neighbor⟩, ⟨15217,.truncation 3⟩, ⟨15218,.neighbor⟩, ⟨15220,.truncation 3⟩, ⟨15902,.neighbor⟩, ⟨16278,.truncation 3⟩, ⟨24137,.truncation 1⟩, ⟨24520,.neighbor⟩, ⟨25320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19033,.truncation 2⟩, ⟨21011,.neighbor⟩, ⟨21387,.truncation 2⟩, ⟨30429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16278,.neighbor⟩, ⟨24137,.truncation 1⟩, ⟨25320,.neighbor⟩, ⟨26120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24137,.truncation 1⟩, ⟨26120,.neighbor⟩, ⟨26492,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20211,21387)]
  | 1, true => [(21011,21386)]
  | _, _ => []

end Stage1789

namespace Stage1790

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31229,31603)]
  | 5 => [(31229,31593)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11143,.truncation 4⟩, ⟨20199,.truncation 2⟩, ⟨21375,.fallback⟩, ⟨28825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15886,.truncation 3⟩, ⟨24512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11141,.truncation 4⟩, ⟨19021,.truncation 2⟩, ⟨20199,.neighbor⟩, ⟨20999,.truncation 2⟩, ⟨21375,.fallback⟩, ⟨29625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15206,.truncation 3⟩, ⟨15886,.neighbor⟩, ⟨16264,.truncation 3⟩, ⟨24129,.truncation 1⟩, ⟨24512,.neighbor⟩, ⟨25312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19021,.truncation 2⟩, ⟨20999,.neighbor⟩, ⟨21375,.truncation 2⟩, ⟨30425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16264,.neighbor⟩, ⟨24129,.truncation 1⟩, ⟨25312,.neighbor⟩, ⟨26112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24129,.truncation 1⟩, ⟨26112,.neighbor⟩, ⟨26488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20199,21375)]
  | 1, true => [(20999,21375)]
  | _, _ => []

end Stage1790

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1789.overrides,Stage1789.pieces⟩,Stage1789.quadraticRuns⟩,Stage1789.fullRuns⟩, ⟨⟨⟨Stage1790.overrides,Stage1790.pieces⟩,Stage1790.quadraticRuns⟩,Stage1790.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1790 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5109 (ordinaryHeadBands% 5109,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1788 Rebate800OrdinaryScanReads1786To1788.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1788<headSlot k) (high : headSlot k≤1790) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1789 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1790 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1789=5109 by decide +kernel] at lower
  rw [show firstHeadScore 1790=5113 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5109≤k := lower.trans starts
  have beforeEnd : k<5121 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1788 1790
    Rebate800OrdinaryScanReads1786To1788.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1788To1790

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1790To1792

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1791

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31225,31603)]
  | 5 => [(31225,31592)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11126,.truncation 4⟩, ⟨20187,.truncation 2⟩, ⟨21367,.fallback⟩, ⟨28821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15870,.truncation 3⟩, ⟨24504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11124,.truncation 4⟩, ⟨19009,.truncation 2⟩, ⟨20187,.neighbor⟩, ⟨20987,.truncation 2⟩, ⟨21366,.fallback⟩, ⟨29621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15191,.truncation 3⟩, ⟨15870,.neighbor⟩, ⟨16252,.truncation 3⟩, ⟨24121,.truncation 1⟩, ⟨24504,.neighbor⟩, ⟨25304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19009,.truncation 2⟩, ⟨20987,.neighbor⟩, ⟨21367,.truncation 2⟩, ⟨30421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16252,.neighbor⟩, ⟨24121,.truncation 1⟩, ⟨25304,.neighbor⟩, ⟨26104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24121,.truncation 1⟩, ⟨26104,.neighbor⟩, ⟨26480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20187,21367)]
  | 1, true => [(20987,21366)]
  | _, _ => []

end Stage1791

namespace Stage1792

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31221,31601)]
  | 5 => [(31221,31592)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11109,.truncation 4⟩, ⟨20175,.truncation 2⟩, ⟨21358,.fallback⟩, ⟨28817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15854,.truncation 3⟩, ⟨24496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11108,.truncation 4⟩, ⟨18997,.truncation 2⟩, ⟨20175,.neighbor⟩, ⟨20975,.truncation 2⟩, ⟨21358,.fallback⟩, ⟨29617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15174,.truncation 3⟩, ⟨15182,.neighbor⟩, ⟨15183,.truncation 3⟩, ⟨15854,.neighbor⟩, ⟨16238,.truncation 3⟩, ⟨24113,.truncation 1⟩, ⟨24496,.neighbor⟩, ⟨25296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18997,.truncation 2⟩, ⟨20975,.neighbor⟩, ⟨21359,.truncation 2⟩, ⟨30417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16238,.neighbor⟩, ⟨24113,.truncation 1⟩, ⟨25296,.neighbor⟩, ⟨26096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24113,.truncation 1⟩, ⟨26096,.neighbor⟩, ⟨26476,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20175,21358)]
  | 1, true => [(20975,21358)]
  | _, _ => []

end Stage1792

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1791.overrides,Stage1791.pieces⟩,Stage1791.quadraticRuns⟩,Stage1791.fullRuns⟩, ⟨⟨⟨Stage1792.overrides,Stage1792.pieces⟩,Stage1792.quadraticRuns⟩,Stage1792.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1792 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5117 (ordinaryHeadBands% 5117,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1790 Rebate800OrdinaryScanReads1788To1790.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1790<headSlot k) (high : headSlot k≤1792) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1791 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1792 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1791=5117 by decide +kernel] at lower
  rw [show firstHeadScore 1792=5121 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5117≤k := lower.trans starts
  have beforeEnd : k<5129 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1790 1792
    Rebate800OrdinaryScanReads1788To1790.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1790To1792

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1792To1794

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1793

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31217,31598)]
  | 5 => [(31217,31589)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11090,.truncation 4⟩, ⟨20163,.truncation 2⟩, ⟨21347,.fallback⟩, ⟨28813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15838,.truncation 3⟩, ⟨24488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11089,.truncation 4⟩, ⟨18985,.truncation 2⟩, ⟨20163,.neighbor⟩, ⟨20963,.truncation 2⟩, ⟨21347,.fallback⟩, ⟨29613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15165,.truncation 3⟩, ⟨15167,.neighbor⟩, ⟨15169,.truncation 3⟩, ⟨15170,.neighbor⟩, ⟨15171,.truncation 3⟩, ⟨15838,.neighbor⟩, ⟨16223,.truncation 3⟩, ⟨24105,.truncation 1⟩, ⟨24488,.neighbor⟩, ⟨25288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18985,.truncation 2⟩, ⟨20963,.neighbor⟩, ⟨21347,.truncation 2⟩, ⟨30413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16223,.neighbor⟩, ⟨24105,.truncation 1⟩, ⟨25288,.neighbor⟩, ⟨26088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24105,.truncation 1⟩, ⟨26088,.neighbor⟩, ⟨26472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20163,21347)]
  | 1, true => [(20963,21347)]
  | _, _ => []

end Stage1793

namespace Stage1794

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31213,31598)]
  | 5 => [(31213,31588)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11074,.truncation 4⟩, ⟨20151,.truncation 2⟩, ⟨21338,.fallback⟩, ⟨28809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15822,.truncation 3⟩, ⟨24480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11072,.truncation 4⟩, ⟨18973,.truncation 2⟩, ⟨20151,.neighbor⟩, ⟨20951,.truncation 2⟩, ⟨21338,.fallback⟩, ⟨29609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15157,.truncation 3⟩, ⟨15822,.neighbor⟩, ⟨16211,.truncation 3⟩, ⟨24097,.truncation 1⟩, ⟨24480,.neighbor⟩, ⟨25280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18973,.truncation 2⟩, ⟨20951,.neighbor⟩, ⟨21339,.truncation 2⟩, ⟨30409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16211,.neighbor⟩, ⟨24097,.truncation 1⟩, ⟨25280,.neighbor⟩, ⟨26080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24097,.truncation 1⟩, ⟨26080,.neighbor⟩, ⟨26464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20151,21338)]
  | 1, true => [(20951,21338)]
  | _, _ => []

end Stage1794

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1793.overrides,Stage1793.pieces⟩,Stage1793.quadraticRuns⟩,Stage1793.fullRuns⟩, ⟨⟨⟨Stage1794.overrides,Stage1794.pieces⟩,Stage1794.quadraticRuns⟩,Stage1794.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1794 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5125 (ordinaryHeadBands% 5125,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1792 Rebate800OrdinaryScanReads1790To1792.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1792<headSlot k) (high : headSlot k≤1794) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1793 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1794 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1793=5125 by decide +kernel] at lower
  rw [show firstHeadScore 1794=5129 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5125≤k := lower.trans starts
  have beforeEnd : k<5137 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1792 1794
    Rebate800OrdinaryScanReads1790To1792.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1792To1794

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1794To1796

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1795

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31209,31597)]
  | 5 => [(31209,31587)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11057,.truncation 4⟩, ⟨20139,.truncation 2⟩, ⟨21330,.fallback⟩, ⟨28805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15806,.truncation 3⟩, ⟨24472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11055,.truncation 4⟩, ⟨18961,.truncation 2⟩, ⟨20139,.neighbor⟩, ⟨20939,.truncation 2⟩, ⟨21329,.fallback⟩, ⟨29605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15142,.truncation 3⟩, ⟨15806,.neighbor⟩, ⟨16198,.truncation 3⟩, ⟨24089,.truncation 1⟩, ⟨24472,.neighbor⟩, ⟨25272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18961,.truncation 2⟩, ⟨20939,.neighbor⟩, ⟨21331,.truncation 2⟩, ⟨30405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16198,.neighbor⟩, ⟨24089,.truncation 1⟩, ⟨25272,.neighbor⟩, ⟨26072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24089,.truncation 1⟩, ⟨26072,.neighbor⟩, ⟨26460,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20139,21330)]
  | 1, true => [(20939,21329)]
  | _, _ => []

end Stage1795

namespace Stage1796

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31205,31594)]
  | 5 => [(31205,31585)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11038,.truncation 4⟩, ⟨20127,.truncation 2⟩, ⟨21319,.fallback⟩, ⟨28801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15790,.truncation 3⟩, ⟨24464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11037,.truncation 4⟩, ⟨18949,.truncation 2⟩, ⟨20127,.neighbor⟩, ⟨20927,.truncation 2⟩, ⟨21319,.fallback⟩, ⟨29601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15128,.truncation 3⟩, ⟨15129,.neighbor⟩, ⟨15131,.truncation 3⟩, ⟨15132,.neighbor⟩, ⟨15137,.truncation 3⟩, ⟨15138,.neighbor⟩, ⟨15139,.truncation 3⟩, ⟨15790,.neighbor⟩, ⟨16183,.truncation 3⟩, ⟨24081,.truncation 1⟩, ⟨24464,.neighbor⟩, ⟨25264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18949,.truncation 2⟩, ⟨20927,.neighbor⟩, ⟨21319,.truncation 2⟩, ⟨30401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16183,.neighbor⟩, ⟨24081,.truncation 1⟩, ⟨25264,.neighbor⟩, ⟨26064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24081,.truncation 1⟩, ⟨26064,.neighbor⟩, ⟨26456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20127,21319)]
  | 1, true => [(20927,21319)]
  | _, _ => []

end Stage1796

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1795.overrides,Stage1795.pieces⟩,Stage1795.quadraticRuns⟩,Stage1795.fullRuns⟩, ⟨⟨⟨Stage1796.overrides,Stage1796.pieces⟩,Stage1796.quadraticRuns⟩,Stage1796.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1796 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5133 (ordinaryHeadBands% 5133,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1794 Rebate800OrdinaryScanReads1792To1794.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1794<headSlot k) (high : headSlot k≤1796) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1795 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1796 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1795=5133 by decide +kernel] at lower
  rw [show firstHeadScore 1796=5137 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5133≤k := lower.trans starts
  have beforeEnd : k<5145 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1794 1796
    Rebate800OrdinaryScanReads1792To1794.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1794To1796

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1796To1798

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1797

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31201,31594)]
  | 5 => [(31201,31583)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11022,.truncation 4⟩, ⟨20115,.truncation 2⟩, ⟨21310,.fallback⟩, ⟨28797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15774,.truncation 3⟩, ⟨24456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11019,.truncation 4⟩, ⟨18937,.truncation 2⟩, ⟨20115,.neighbor⟩, ⟨20915,.truncation 2⟩, ⟨21309,.fallback⟩, ⟨29597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15117,.truncation 3⟩, ⟨15118,.neighbor⟩, ⟨15125,.truncation 3⟩, ⟨15774,.neighbor⟩, ⟨16171,.truncation 3⟩, ⟨24073,.truncation 1⟩, ⟨24456,.neighbor⟩, ⟨25256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18937,.truncation 2⟩, ⟨20915,.neighbor⟩, ⟨21311,.truncation 2⟩, ⟨30397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16171,.neighbor⟩, ⟨24073,.truncation 1⟩, ⟨25256,.neighbor⟩, ⟨26056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24073,.truncation 1⟩, ⟨26056,.neighbor⟩, ⟨26448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20115,21310)]
  | 1, true => [(20915,21309)]
  | _, _ => []

end Stage1797

namespace Stage1798

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31197,31593)]
  | 5 => [(31197,31583)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨11005,.truncation 4⟩, ⟨20103,.truncation 2⟩, ⟨21302,.fallback⟩, ⟨28793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15758,.truncation 3⟩, ⟨24448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨11003,.truncation 4⟩, ⟨18925,.truncation 2⟩, ⟨20103,.neighbor⟩, ⟨20903,.truncation 2⟩, ⟨21301,.fallback⟩, ⟨29593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15110,.truncation 3⟩, ⟨15758,.neighbor⟩, ⟨16158,.truncation 3⟩, ⟨24065,.truncation 1⟩, ⟨24448,.neighbor⟩, ⟨25248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18925,.truncation 2⟩, ⟨20903,.neighbor⟩, ⟨21302,.truncation 2⟩, ⟨30393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16158,.neighbor⟩, ⟨24065,.truncation 1⟩, ⟨25248,.neighbor⟩, ⟨26048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24065,.truncation 1⟩, ⟨26048,.neighbor⟩, ⟨26443,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20103,21302)]
  | 1, true => [(20903,21301)]
  | _, _ => []

end Stage1798

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1797.overrides,Stage1797.pieces⟩,Stage1797.quadraticRuns⟩,Stage1797.fullRuns⟩, ⟨⟨⟨Stage1798.overrides,Stage1798.pieces⟩,Stage1798.quadraticRuns⟩,Stage1798.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1798 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5141 (ordinaryHeadBands% 5141,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1796 Rebate800OrdinaryScanReads1794To1796.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1796<headSlot k) (high : headSlot k≤1798) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1797 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1798 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1797=5141 by decide +kernel] at lower
  rw [show firstHeadScore 1798=5145 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5141≤k := lower.trans starts
  have beforeEnd : k<5153 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1796 1798
    Rebate800OrdinaryScanReads1794To1796.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1796To1798

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1798To1800

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1799

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31193,31590)]
  | 5 => [(31193,31581)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10985,.truncation 4⟩, ⟨20091,.truncation 2⟩, ⟨21291,.fallback⟩, ⟨28789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15742,.truncation 3⟩, ⟨24440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10985,.truncation 4⟩, ⟨18913,.truncation 2⟩, ⟨20091,.neighbor⟩, ⟨20891,.truncation 2⟩, ⟨21291,.fallback⟩, ⟨29589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15095,.truncation 3⟩, ⟨15742,.neighbor⟩, ⟨16143,.truncation 3⟩, ⟨24057,.truncation 1⟩, ⟨24440,.neighbor⟩, ⟨25240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18913,.truncation 2⟩, ⟨20891,.neighbor⟩, ⟨21291,.truncation 2⟩, ⟨30389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16143,.neighbor⟩, ⟨24057,.truncation 1⟩, ⟨25240,.neighbor⟩, ⟨26040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24057,.truncation 1⟩, ⟨26040,.neighbor⟩, ⟨26439,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20091,21291)]
  | 1, true => [(20891,21291)]
  | _, _ => []

end Stage1799

namespace Stage1800

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(31189,31590)]
  | 5 => [(31189,31579)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨10969,.truncation 4⟩, ⟨20079,.truncation 2⟩, ⟨21282,.fallback⟩, ⟨28785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨15726,.truncation 3⟩, ⟨24432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨10967,.truncation 4⟩, ⟨18901,.truncation 2⟩, ⟨20079,.neighbor⟩, ⟨20879,.truncation 2⟩, ⟨21281,.fallback⟩, ⟨29585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨15079,.truncation 3⟩, ⟨15080,.neighbor⟩, ⟨15081,.truncation 3⟩, ⟨15085,.neighbor⟩, ⟨15087,.truncation 3⟩, ⟨15726,.neighbor⟩, ⟨16131,.truncation 3⟩, ⟨24049,.truncation 1⟩, ⟨24432,.neighbor⟩, ⟨25232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18901,.truncation 2⟩, ⟨20879,.neighbor⟩, ⟨21282,.truncation 2⟩, ⟨30385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨16131,.neighbor⟩, ⟨24049,.truncation 1⟩, ⟨25232,.neighbor⟩, ⟨26032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29492,.neighbor⟩, ⟨31185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24049,.truncation 1⟩, ⟨26032,.neighbor⟩, ⟨26432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(20079,21282)]
  | 1, true => [(20879,21281)]
  | _, _ => []

end Stage1800

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1799.overrides,Stage1799.pieces⟩,Stage1799.quadraticRuns⟩,Stage1799.fullRuns⟩, ⟨⟨⟨Stage1800.overrides,Stage1800.pieces⟩,Stage1800.quadraticRuns⟩,Stage1800.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1800.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5149 (ordinaryHeadBands% 5149,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1798 Rebate800OrdinaryScanReads1796To1798.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1798<headSlot k) (high : headSlot k≤1800) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1799 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1800 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1799=5149 by decide +kernel] at lower
  rw [show firstHeadScore 1800=5153 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5149≤k := lower.trans starts
  have beforeEnd : k<5161 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1798 1800
    Rebate800OrdinaryScanReads1796To1798.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1798To1800

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1768To1800

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1768 1800 Rebate800OrdinaryBoundary1768.packed Rebate800OrdinaryBoundary1800.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1768To1770.block).append Rebate800OrdinaryScanReads1770To1772.block).append Rebate800OrdinaryScanReads1772To1774.block).append Rebate800OrdinaryScanReads1774To1776.block).append Rebate800OrdinaryScanReads1776To1778.block).append Rebate800OrdinaryScanReads1778To1780.block).append Rebate800OrdinaryScanReads1780To1782.block).append Rebate800OrdinaryScanReads1782To1784.block).append Rebate800OrdinaryScanReads1784To1786.block).append Rebate800OrdinaryScanReads1786To1788.block).append Rebate800OrdinaryScanReads1788To1790.block).append Rebate800OrdinaryScanReads1790To1792.block).append Rebate800OrdinaryScanReads1792To1794.block).append Rebate800OrdinaryScanReads1794To1796.block).append Rebate800OrdinaryScanReads1796To1798.block).append Rebate800OrdinaryScanReads1798To1800.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1768To1800
