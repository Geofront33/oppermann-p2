import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1896
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1928

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1896To1898

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1897

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30801,31457)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9281,.truncation 4⟩, ⟨18915,.truncation 2⟩, ⟨20373,.fallback⟩, ⟨28397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14174,.truncation 3⟩, ⟨23656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17736,.truncation 2⟩, ⟨18915,.neighbor⟩, ⟨19715,.truncation 2⟩, ⟨20373,.fallback⟩, ⟨29197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13990,.truncation 3⟩, ⟨14174,.neighbor⟩, ⟨14834,.truncation 3⟩, ⟨23273,.truncation 1⟩, ⟨23656,.neighbor⟩, ⟨24456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17736,.truncation 2⟩, ⟨19715,.neighbor⟩, ⟨20374,.truncation 2⟩, ⟨29997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23273,.truncation 1⟩, ⟨24456,.neighbor⟩, ⟨25256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23273,.truncation 1⟩, ⟨25256,.neighbor⟩, ⟨25912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18915,20373)]
  | 1, true => [(19715,20373)]
  | _, _ => []

end Stage1897

namespace Stage1898

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30797,31457)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9264,.truncation 4⟩, ⟨18903,.truncation 2⟩, ⟨20365,.fallback⟩, ⟨28393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14158,.truncation 3⟩, ⟨23648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17724,.truncation 2⟩, ⟨18903,.neighbor⟩, ⟨19703,.truncation 2⟩, ⟨20365,.fallback⟩, ⟨29193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13973,.truncation 3⟩, ⟨14158,.neighbor⟩, ⟨14822,.truncation 3⟩, ⟨23265,.truncation 1⟩, ⟨23648,.neighbor⟩, ⟨24448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17724,.truncation 2⟩, ⟨19703,.neighbor⟩, ⟨20366,.truncation 2⟩, ⟨29993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23265,.truncation 1⟩, ⟨24448,.neighbor⟩, ⟨25248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23265,.truncation 1⟩, ⟨25248,.neighbor⟩, ⟨25907,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18903,20365)]
  | 1, true => [(19703,20365)]
  | _, _ => []

end Stage1898

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1897.overrides,Stage1897.pieces⟩,Stage1897.quadraticRuns⟩,Stage1897.fullRuns⟩, ⟨⟨⟨Stage1898.overrides,Stage1898.pieces⟩,Stage1898.quadraticRuns⟩,Stage1898.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1898 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5541 (ordinaryHeadBands% 5541,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1896 Rebate800OrdinaryBoundary1896.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1896<headSlot k) (high : headSlot k≤1898) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1897 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1898 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1897=5541 by decide +kernel] at lower
  rw [show firstHeadScore 1898=5545 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5541≤k := lower.trans starts
  have beforeEnd : k<5553 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1896 1898
    Rebate800OrdinaryBoundary1896.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1896To1898

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1898To1900

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1899

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30793,31454)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9248,.truncation 4⟩, ⟨18891,.truncation 2⟩, ⟨20355,.fallback⟩, ⟨28389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14142,.truncation 3⟩, ⟨23640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17712,.truncation 2⟩, ⟨18891,.neighbor⟩, ⟨19691,.truncation 2⟩, ⟨20355,.fallback⟩, ⟨29189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13958,.truncation 3⟩, ⟨13959,.neighbor⟩, ⟨13960,.truncation 3⟩, ⟨14142,.neighbor⟩, ⟨14807,.truncation 3⟩, ⟨23257,.truncation 1⟩, ⟨23640,.neighbor⟩, ⟨24440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17712,.truncation 2⟩, ⟨19691,.neighbor⟩, ⟨20355,.truncation 2⟩, ⟨29989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23257,.truncation 1⟩, ⟨24440,.neighbor⟩, ⟨25240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23257,.truncation 1⟩, ⟨25240,.neighbor⟩, ⟨25903,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18891,20355)]
  | 1, true => [(19691,20355)]
  | _, _ => []

end Stage1899

namespace Stage1900

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30789,31454)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9229,.truncation 4⟩, ⟨18879,.truncation 2⟩, ⟨20345,.fallback⟩, ⟨28385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14126,.truncation 3⟩, ⟨23632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17700,.truncation 2⟩, ⟨18879,.neighbor⟩, ⟨19679,.truncation 2⟩, ⟨20345,.fallback⟩, ⟨29185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13947,.truncation 3⟩, ⟨13948,.neighbor⟩, ⟨13951,.truncation 3⟩, ⟨13952,.neighbor⟩, ⟨13953,.truncation 3⟩, ⟨13954,.neighbor⟩, ⟨13956,.truncation 3⟩, ⟨14126,.neighbor⟩, ⟨14795,.truncation 3⟩, ⟨23249,.truncation 1⟩, ⟨23632,.neighbor⟩, ⟨24432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17700,.truncation 2⟩, ⟨19679,.neighbor⟩, ⟨20346,.truncation 2⟩, ⟨29985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23249,.truncation 1⟩, ⟨24432,.neighbor⟩, ⟨25232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23249,.truncation 1⟩, ⟨25232,.neighbor⟩, ⟨25896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18879,20345)]
  | 1, true => [(19679,20345)]
  | _, _ => []

end Stage1900

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1899.overrides,Stage1899.pieces⟩,Stage1899.quadraticRuns⟩,Stage1899.fullRuns⟩, ⟨⟨⟨Stage1900.overrides,Stage1900.pieces⟩,Stage1900.quadraticRuns⟩,Stage1900.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1900 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5549 (ordinaryHeadBands% 5549,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1898 Rebate800OrdinaryScanReads1896To1898.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1898<headSlot k) (high : headSlot k≤1900) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1899 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1900 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1899=5549 by decide +kernel] at lower
  rw [show firstHeadScore 1900=5553 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5549≤k := lower.trans starts
  have beforeEnd : k<5561 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1898 1900
    Rebate800OrdinaryScanReads1896To1898.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1898To1900

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1900To1902

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1901

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30785,31453)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9212,.truncation 4⟩, ⟨18867,.truncation 2⟩, ⟨20337,.fallback⟩, ⟨28381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14110,.truncation 3⟩, ⟨23624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17688,.truncation 2⟩, ⟨18867,.neighbor⟩, ⟨19667,.truncation 2⟩, ⟨20337,.fallback⟩, ⟨29181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13942,.truncation 3⟩, ⟨14110,.neighbor⟩, ⟨14782,.truncation 3⟩, ⟨23241,.truncation 1⟩, ⟨23624,.neighbor⟩, ⟨24424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17688,.truncation 2⟩, ⟨19667,.neighbor⟩, ⟨20338,.truncation 2⟩, ⟨29981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23241,.truncation 1⟩, ⟨24424,.neighbor⟩, ⟨25224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23241,.truncation 1⟩, ⟨25224,.neighbor⟩, ⟨25891,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18867,20337)]
  | 1, true => [(19667,20337)]
  | _, _ => []

end Stage1901

namespace Stage1902

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30781,31450)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9196,.truncation 4⟩, ⟨18855,.truncation 2⟩, ⟨20327,.fallback⟩, ⟨28377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14094,.truncation 3⟩, ⟨23616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17676,.truncation 2⟩, ⟨18855,.neighbor⟩, ⟨19655,.truncation 2⟩, ⟨20327,.fallback⟩, ⟨29177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13927,.truncation 3⟩, ⟨13930,.neighbor⟩, ⟨13932,.truncation 3⟩, ⟨14094,.neighbor⟩, ⟨14767,.truncation 3⟩, ⟨23233,.truncation 1⟩, ⟨23616,.neighbor⟩, ⟨24416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17676,.truncation 2⟩, ⟨19655,.neighbor⟩, ⟨20327,.truncation 2⟩, ⟨29977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23233,.truncation 1⟩, ⟨24416,.neighbor⟩, ⟨25216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23233,.truncation 1⟩, ⟨25216,.neighbor⟩, ⟨25887,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18855,20327)]
  | 1, true => [(19655,20327)]
  | _, _ => []

end Stage1902

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1901.overrides,Stage1901.pieces⟩,Stage1901.quadraticRuns⟩,Stage1901.fullRuns⟩, ⟨⟨⟨Stage1902.overrides,Stage1902.pieces⟩,Stage1902.quadraticRuns⟩,Stage1902.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1902 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5557 (ordinaryHeadBands% 5557,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1900 Rebate800OrdinaryScanReads1898To1900.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1900<headSlot k) (high : headSlot k≤1902) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1901 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1902 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1901=5557 by decide +kernel] at lower
  rw [show firstHeadScore 1902=5561 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5557≤k := lower.trans starts
  have beforeEnd : k<5569 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1900 1902
    Rebate800OrdinaryScanReads1898To1900.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1900To1902

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1902To1904

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1903

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30777,31450)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9177,.truncation 4⟩, ⟨18843,.truncation 2⟩, ⟨20317,.fallback⟩, ⟨28373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14078,.truncation 3⟩, ⟨23608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17664,.truncation 2⟩, ⟨18843,.neighbor⟩, ⟨19643,.truncation 2⟩, ⟨20317,.fallback⟩, ⟨29173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13921,.truncation 3⟩, ⟨13922,.neighbor⟩, ⟨13925,.truncation 3⟩, ⟨14078,.neighbor⟩, ⟨14755,.truncation 3⟩, ⟨23225,.truncation 1⟩, ⟨23608,.neighbor⟩, ⟨24408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17664,.truncation 2⟩, ⟨19643,.neighbor⟩, ⟨20318,.truncation 2⟩, ⟨29973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23225,.truncation 1⟩, ⟨24408,.neighbor⟩, ⟨25208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23225,.truncation 1⟩, ⟨25208,.neighbor⟩, ⟨25880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18843,20317)]
  | 1, true => [(19643,20317)]
  | _, _ => []

end Stage1903

namespace Stage1904

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30773,31449)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9160,.truncation 4⟩, ⟨18831,.truncation 2⟩, ⟨20309,.fallback⟩, ⟨28369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14062,.truncation 3⟩, ⟨23600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17652,.truncation 2⟩, ⟨18831,.neighbor⟩, ⟨19631,.truncation 2⟩, ⟨20309,.fallback⟩, ⟨29169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13911,.truncation 3⟩, ⟨14062,.neighbor⟩, ⟨14742,.truncation 3⟩, ⟨23217,.truncation 1⟩, ⟨23600,.neighbor⟩, ⟨24400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17652,.truncation 2⟩, ⟨19631,.neighbor⟩, ⟨20310,.truncation 2⟩, ⟨29969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23217,.truncation 1⟩, ⟨24400,.neighbor⟩, ⟨25200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23217,.truncation 1⟩, ⟨25200,.neighbor⟩, ⟨25875,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18831,20309)]
  | 1, true => [(19631,20309)]
  | _, _ => []

end Stage1904

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1903.overrides,Stage1903.pieces⟩,Stage1903.quadraticRuns⟩,Stage1903.fullRuns⟩, ⟨⟨⟨Stage1904.overrides,Stage1904.pieces⟩,Stage1904.quadraticRuns⟩,Stage1904.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1904 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5565 (ordinaryHeadBands% 5565,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1902 Rebate800OrdinaryScanReads1900To1902.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1902<headSlot k) (high : headSlot k≤1904) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1903 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1904 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1903=5565 by decide +kernel] at lower
  rw [show firstHeadScore 1904=5569 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5565≤k := lower.trans starts
  have beforeEnd : k<5577 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1902 1904
    Rebate800OrdinaryScanReads1900To1902.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1902To1904

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1904To1906

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1905

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30769,31446)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9144,.truncation 4⟩, ⟨18819,.truncation 2⟩, ⟨20299,.fallback⟩, ⟨28365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14046,.truncation 3⟩, ⟨23592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17640,.truncation 2⟩, ⟨18819,.neighbor⟩, ⟨19619,.truncation 2⟩, ⟨20299,.fallback⟩, ⟨29165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13895,.truncation 3⟩, ⟨14046,.neighbor⟩, ⟨14727,.truncation 3⟩, ⟨23209,.truncation 1⟩, ⟨23592,.neighbor⟩, ⟨24392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17640,.truncation 2⟩, ⟨19619,.neighbor⟩, ⟨20299,.truncation 2⟩, ⟨29965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23209,.truncation 1⟩, ⟨24392,.neighbor⟩, ⟨25192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23209,.truncation 1⟩, ⟨25192,.neighbor⟩, ⟨25871,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18819,20299)]
  | 1, true => [(19619,20299)]
  | _, _ => []

end Stage1905

namespace Stage1906

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30765,31446)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9125,.truncation 4⟩, ⟨18807,.truncation 2⟩, ⟨20289,.fallback⟩, ⟨28361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14030,.truncation 3⟩, ⟨23584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17628,.truncation 2⟩, ⟨18807,.neighbor⟩, ⟨19607,.truncation 2⟩, ⟨20289,.fallback⟩, ⟨29161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13879,.truncation 3⟩, ⟨13886,.neighbor⟩, ⟨13887,.truncation 3⟩, ⟨13891,.neighbor⟩, ⟨13892,.truncation 3⟩, ⟨14030,.neighbor⟩, ⟨14715,.truncation 3⟩, ⟨23201,.truncation 1⟩, ⟨23584,.neighbor⟩, ⟨24384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17628,.truncation 2⟩, ⟨19607,.neighbor⟩, ⟨20290,.truncation 2⟩, ⟨29961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23201,.truncation 1⟩, ⟨24384,.neighbor⟩, ⟨25184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23201,.truncation 1⟩, ⟨25184,.neighbor⟩, ⟨25864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18807,20289)]
  | 1, true => [(19607,20289)]
  | _, _ => []

end Stage1906

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1905.overrides,Stage1905.pieces⟩,Stage1905.quadraticRuns⟩,Stage1905.fullRuns⟩, ⟨⟨⟨Stage1906.overrides,Stage1906.pieces⟩,Stage1906.quadraticRuns⟩,Stage1906.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1906 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5573 (ordinaryHeadBands% 5573,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1904 Rebate800OrdinaryScanReads1902To1904.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1904<headSlot k) (high : headSlot k≤1906) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1905 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1906 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1905=5573 by decide +kernel] at lower
  rw [show firstHeadScore 1906=5577 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5573≤k := lower.trans starts
  have beforeEnd : k<5585 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1904 1906
    Rebate800OrdinaryScanReads1902To1904.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1904To1906

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1906To1908

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1907

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30761,31445)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9108,.truncation 4⟩, ⟨18795,.truncation 2⟩, ⟨20281,.fallback⟩, ⟨28357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨14014,.truncation 3⟩, ⟨23576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17616,.truncation 2⟩, ⟨18795,.neighbor⟩, ⟨19595,.truncation 2⟩, ⟨20281,.fallback⟩, ⟨29157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13874,.truncation 3⟩, ⟨13875,.neighbor⟩, ⟨13876,.truncation 3⟩, ⟨14014,.neighbor⟩, ⟨14702,.truncation 3⟩, ⟨23193,.truncation 1⟩, ⟨23576,.neighbor⟩, ⟨24376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17616,.truncation 2⟩, ⟨19595,.neighbor⟩, ⟨20282,.truncation 2⟩, ⟨29957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23193,.truncation 1⟩, ⟨24376,.neighbor⟩, ⟨25176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23193,.truncation 1⟩, ⟨25176,.neighbor⟩, ⟨25859,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18795,20281)]
  | 1, true => [(19595,20281)]
  | _, _ => []

end Stage1907

namespace Stage1908

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30757,31442)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9092,.truncation 4⟩, ⟨18783,.truncation 2⟩, ⟨20271,.fallback⟩, ⟨28353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13998,.truncation 3⟩, ⟨23568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17604,.truncation 2⟩, ⟨18783,.neighbor⟩, ⟨19583,.truncation 2⟩, ⟨20271,.fallback⟩, ⟨29153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13863,.truncation 3⟩, ⟨13998,.neighbor⟩, ⟨14687,.truncation 3⟩, ⟨23185,.truncation 1⟩, ⟨23568,.neighbor⟩, ⟨24368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17604,.truncation 2⟩, ⟨19583,.neighbor⟩, ⟨20271,.truncation 2⟩, ⟨29953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23185,.truncation 1⟩, ⟨24368,.neighbor⟩, ⟨25168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23185,.truncation 1⟩, ⟨25168,.neighbor⟩, ⟨25855,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18783,20271)]
  | 1, true => [(19583,20271)]
  | _, _ => []

end Stage1908

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1907.overrides,Stage1907.pieces⟩,Stage1907.quadraticRuns⟩,Stage1907.fullRuns⟩, ⟨⟨⟨Stage1908.overrides,Stage1908.pieces⟩,Stage1908.quadraticRuns⟩,Stage1908.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1908 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5581 (ordinaryHeadBands% 5581,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1906 Rebate800OrdinaryScanReads1904To1906.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1906<headSlot k) (high : headSlot k≤1908) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1907 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1908 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1907=5581 by decide +kernel] at lower
  rw [show firstHeadScore 1908=5585 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5581≤k := lower.trans starts
  have beforeEnd : k<5593 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1906 1908
    Rebate800OrdinaryScanReads1904To1906.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1906To1908

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1908To1910

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1909

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30753,31442)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9073,.truncation 4⟩, ⟨18771,.truncation 2⟩, ⟨20262,.fallback⟩, ⟨28349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13982,.truncation 3⟩, ⟨23560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17592,.truncation 2⟩, ⟨18771,.neighbor⟩, ⟨19571,.truncation 2⟩, ⟨20261,.fallback⟩, ⟨29149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13846,.truncation 3⟩, ⟨13847,.neighbor⟩, ⟨13848,.truncation 3⟩, ⟨13849,.neighbor⟩, ⟨13858,.truncation 3⟩, ⟨13859,.neighbor⟩, ⟨13860,.truncation 3⟩, ⟨13982,.neighbor⟩, ⟨14675,.truncation 3⟩, ⟨23177,.truncation 1⟩, ⟨23560,.neighbor⟩, ⟨24360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17592,.truncation 2⟩, ⟨19571,.neighbor⟩, ⟨20262,.truncation 2⟩, ⟨29949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23177,.truncation 1⟩, ⟨24360,.neighbor⟩, ⟨25160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23177,.truncation 1⟩, ⟨25160,.neighbor⟩, ⟨25848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18771,20262)]
  | 1, true => [(19571,20261)]
  | _, _ => []

end Stage1909

namespace Stage1910

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30749,31441)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9056,.truncation 4⟩, ⟨18759,.truncation 2⟩, ⟨20253,.fallback⟩, ⟨28345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13966,.truncation 3⟩, ⟨23552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17580,.truncation 2⟩, ⟨18759,.neighbor⟩, ⟨19559,.truncation 2⟩, ⟨20253,.fallback⟩, ⟨29145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13846,.truncation 3⟩, ⟨13966,.neighbor⟩, ⟨14662,.truncation 3⟩, ⟨23169,.truncation 1⟩, ⟨23552,.neighbor⟩, ⟨24352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17580,.truncation 2⟩, ⟨19559,.neighbor⟩, ⟨20254,.truncation 2⟩, ⟨29945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23169,.truncation 1⟩, ⟨24352,.neighbor⟩, ⟨25152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23169,.truncation 1⟩, ⟨25152,.neighbor⟩, ⟨25843,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18759,20253)]
  | 1, true => [(19559,20253)]
  | _, _ => []

end Stage1910

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1909.overrides,Stage1909.pieces⟩,Stage1909.quadraticRuns⟩,Stage1909.fullRuns⟩, ⟨⟨⟨Stage1910.overrides,Stage1910.pieces⟩,Stage1910.quadraticRuns⟩,Stage1910.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1910 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5589 (ordinaryHeadBands% 5589,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1908 Rebate800OrdinaryScanReads1906To1908.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1908<headSlot k) (high : headSlot k≤1910) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1909 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1910 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1909=5589 by decide +kernel] at lower
  rw [show firstHeadScore 1910=5593 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5589≤k := lower.trans starts
  have beforeEnd : k<5601 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1908 1910
    Rebate800OrdinaryScanReads1906To1908.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1908To1910

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1910To1912

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1911

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30745,31438)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9039,.truncation 4⟩, ⟨18747,.truncation 2⟩, ⟨20243,.fallback⟩, ⟨28341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13950,.truncation 3⟩, ⟨23544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17568,.truncation 2⟩, ⟨18747,.neighbor⟩, ⟨19547,.truncation 2⟩, ⟨20243,.fallback⟩, ⟨29141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13831,.truncation 3⟩, ⟨13833,.neighbor⟩, ⟨13834,.truncation 3⟩, ⟨13836,.neighbor⟩, ⟨13837,.truncation 3⟩, ⟨13950,.neighbor⟩, ⟨14647,.truncation 3⟩, ⟨23161,.truncation 1⟩, ⟨23544,.neighbor⟩, ⟨24344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17568,.truncation 2⟩, ⟨19547,.neighbor⟩, ⟨20243,.truncation 2⟩, ⟨29941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23161,.truncation 1⟩, ⟨24344,.neighbor⟩, ⟨25144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23161,.truncation 1⟩, ⟨25144,.neighbor⟩, ⟨25839,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18747,20243)]
  | 1, true => [(19547,20243)]
  | _, _ => []

end Stage1911

namespace Stage1912

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30741,31438)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9021,.truncation 4⟩, ⟨18735,.truncation 2⟩, ⟨20234,.fallback⟩, ⟨28337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13934,.truncation 3⟩, ⟨23536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17556,.truncation 2⟩, ⟨18735,.neighbor⟩, ⟨19535,.truncation 2⟩, ⟨20233,.fallback⟩, ⟨29137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13829,.truncation 3⟩, ⟨13934,.neighbor⟩, ⟨14635,.truncation 3⟩, ⟨23153,.truncation 1⟩, ⟨23536,.neighbor⟩, ⟨24336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17556,.truncation 2⟩, ⟨19535,.neighbor⟩, ⟨20235,.truncation 2⟩, ⟨29937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23153,.truncation 1⟩, ⟨24336,.neighbor⟩, ⟨25136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23153,.truncation 1⟩, ⟨25136,.neighbor⟩, ⟨25832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18735,20234)]
  | 1, true => [(19535,20233)]
  | _, _ => []

end Stage1912

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1911.overrides,Stage1911.pieces⟩,Stage1911.quadraticRuns⟩,Stage1911.fullRuns⟩, ⟨⟨⟨Stage1912.overrides,Stage1912.pieces⟩,Stage1912.quadraticRuns⟩,Stage1912.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1912 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5597 (ordinaryHeadBands% 5597,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1910 Rebate800OrdinaryScanReads1908To1910.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1910<headSlot k) (high : headSlot k≤1912) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1911 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1912 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1911=5597 by decide +kernel] at lower
  rw [show firstHeadScore 1912=5601 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5597≤k := lower.trans starts
  have beforeEnd : k<5609 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1910 1912
    Rebate800OrdinaryScanReads1908To1910.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1910To1912

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1912To1914

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1913

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30737,31437)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨9004,.truncation 4⟩, ⟨18723,.truncation 2⟩, ⟨20225,.fallback⟩, ⟨28333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13918,.truncation 3⟩, ⟨23528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17544,.truncation 2⟩, ⟨18723,.neighbor⟩, ⟨19523,.truncation 2⟩, ⟨20225,.fallback⟩, ⟨29133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13814,.truncation 3⟩, ⟨13918,.neighbor⟩, ⟨14622,.truncation 3⟩, ⟨23145,.truncation 1⟩, ⟨23528,.neighbor⟩, ⟨24328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17544,.truncation 2⟩, ⟨19523,.neighbor⟩, ⟨20226,.truncation 2⟩, ⟨29933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23145,.truncation 1⟩, ⟨24328,.neighbor⟩, ⟨25128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23145,.truncation 1⟩, ⟨25128,.neighbor⟩, ⟨25828,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18723,20225)]
  | 1, true => [(19523,20225)]
  | _, _ => []

end Stage1913

namespace Stage1914

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30733,31434)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8987,.truncation 4⟩, ⟨18711,.truncation 2⟩, ⟨20215,.fallback⟩, ⟨28329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13902,.truncation 3⟩, ⟨23520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17532,.truncation 2⟩, ⟨18711,.neighbor⟩, ⟨19511,.truncation 2⟩, ⟨20215,.fallback⟩, ⟨29129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13798,.truncation 3⟩, ⟨13902,.neighbor⟩, ⟨14607,.truncation 3⟩, ⟨23137,.truncation 1⟩, ⟨23520,.neighbor⟩, ⟨24320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17532,.truncation 2⟩, ⟨19511,.neighbor⟩, ⟨20215,.truncation 2⟩, ⟨29929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23137,.truncation 1⟩, ⟨24320,.neighbor⟩, ⟨25120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23137,.truncation 1⟩, ⟨25120,.neighbor⟩, ⟨25823,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18711,20215)]
  | 1, true => [(19511,20215)]
  | _, _ => []

end Stage1914

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1913.overrides,Stage1913.pieces⟩,Stage1913.quadraticRuns⟩,Stage1913.fullRuns⟩, ⟨⟨⟨Stage1914.overrides,Stage1914.pieces⟩,Stage1914.quadraticRuns⟩,Stage1914.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1914 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5605 (ordinaryHeadBands% 5605,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1912 Rebate800OrdinaryScanReads1910To1912.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1912<headSlot k) (high : headSlot k≤1914) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1913 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1914 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1913=5605 by decide +kernel] at lower
  rw [show firstHeadScore 1914=5609 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5605≤k := lower.trans starts
  have beforeEnd : k<5617 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1912 1914
    Rebate800OrdinaryScanReads1910To1912.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1912To1914

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1914To1916

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1915

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30729,31434)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8969,.truncation 4⟩, ⟨18699,.truncation 2⟩, ⟨20206,.fallback⟩, ⟨28325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13886,.truncation 3⟩, ⟨23512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17520,.truncation 2⟩, ⟨18699,.neighbor⟩, ⟨19499,.truncation 2⟩, ⟨20205,.fallback⟩, ⟨29125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13783,.truncation 3⟩, ⟨13785,.neighbor⟩, ⟨13786,.truncation 3⟩, ⟨13787,.neighbor⟩, ⟨13788,.truncation 3⟩, ⟨13886,.neighbor⟩, ⟨14595,.truncation 3⟩, ⟨23129,.truncation 1⟩, ⟨23512,.neighbor⟩, ⟨24312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17520,.truncation 2⟩, ⟨19499,.neighbor⟩, ⟨20207,.truncation 2⟩, ⟨29925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23129,.truncation 1⟩, ⟨24312,.neighbor⟩, ⟨25112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23129,.truncation 1⟩, ⟨25112,.neighbor⟩, ⟨25816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18699,20206)]
  | 1, true => [(19499,20205)]
  | _, _ => []

end Stage1915

namespace Stage1916

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30725,31433)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8952,.truncation 4⟩, ⟨18687,.truncation 2⟩, ⟨20198,.fallback⟩, ⟨28321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13870,.truncation 3⟩, ⟨23504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17508,.truncation 2⟩, ⟨18687,.neighbor⟩, ⟨19487,.truncation 2⟩, ⟨20197,.fallback⟩, ⟨29121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13775,.truncation 3⟩, ⟨13870,.neighbor⟩, ⟨14582,.truncation 3⟩, ⟨23121,.truncation 1⟩, ⟨23504,.neighbor⟩, ⟨24304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17508,.truncation 2⟩, ⟨19487,.neighbor⟩, ⟨20198,.truncation 2⟩, ⟨29921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23121,.truncation 1⟩, ⟨24304,.neighbor⟩, ⟨25104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23121,.truncation 1⟩, ⟨25104,.neighbor⟩, ⟨25812,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18687,20198)]
  | 1, true => [(19487,20197)]
  | _, _ => []

end Stage1916

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1915.overrides,Stage1915.pieces⟩,Stage1915.quadraticRuns⟩,Stage1915.fullRuns⟩, ⟨⟨⟨Stage1916.overrides,Stage1916.pieces⟩,Stage1916.quadraticRuns⟩,Stage1916.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1916 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5613 (ordinaryHeadBands% 5613,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1914 Rebate800OrdinaryScanReads1912To1914.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1914<headSlot k) (high : headSlot k≤1916) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1915 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1916 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1915=5613 by decide +kernel] at lower
  rw [show firstHeadScore 1916=5617 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5613≤k := lower.trans starts
  have beforeEnd : k<5625 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1914 1916
    Rebate800OrdinaryScanReads1912To1914.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1914To1916

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1916To1918

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1917

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30721,31430)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8935,.truncation 4⟩, ⟨18675,.truncation 2⟩, ⟨20187,.fallback⟩, ⟨28317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13854,.truncation 3⟩, ⟨23496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17496,.truncation 2⟩, ⟨18675,.neighbor⟩, ⟨19475,.truncation 2⟩, ⟨20187,.fallback⟩, ⟨29117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13766,.truncation 3⟩, ⟨13854,.neighbor⟩, ⟨14567,.truncation 3⟩, ⟨23113,.truncation 1⟩, ⟨23496,.neighbor⟩, ⟨24296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17496,.truncation 2⟩, ⟨19475,.neighbor⟩, ⟨20187,.truncation 2⟩, ⟨29917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23113,.truncation 1⟩, ⟨24296,.neighbor⟩, ⟨25096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23113,.truncation 1⟩, ⟨25096,.neighbor⟩, ⟨25807,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18675,20187)]
  | 1, true => [(19475,20187)]
  | _, _ => []

end Stage1917

namespace Stage1918

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30717,31430)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8917,.truncation 4⟩, ⟨18663,.truncation 2⟩, ⟨20178,.fallback⟩, ⟨28313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13838,.truncation 3⟩, ⟨23488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17484,.truncation 2⟩, ⟨18663,.neighbor⟩, ⟨19463,.truncation 2⟩, ⟨20177,.fallback⟩, ⟨29113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13751,.truncation 3⟩, ⟨13756,.neighbor⟩, ⟨13757,.truncation 3⟩, ⟨13758,.neighbor⟩, ⟨13759,.truncation 3⟩, ⟨13838,.neighbor⟩, ⟨14555,.truncation 3⟩, ⟨23105,.truncation 1⟩, ⟨23488,.neighbor⟩, ⟨24288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17484,.truncation 2⟩, ⟨19463,.neighbor⟩, ⟨20179,.truncation 2⟩, ⟨29913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23105,.truncation 1⟩, ⟨24288,.neighbor⟩, ⟨25088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23105,.truncation 1⟩, ⟨25088,.neighbor⟩, ⟨25800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18663,20178)]
  | 1, true => [(19463,20177)]
  | _, _ => []

end Stage1918

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1917.overrides,Stage1917.pieces⟩,Stage1917.quadraticRuns⟩,Stage1917.fullRuns⟩, ⟨⟨⟨Stage1918.overrides,Stage1918.pieces⟩,Stage1918.quadraticRuns⟩,Stage1918.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1918 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5621 (ordinaryHeadBands% 5621,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1916 Rebate800OrdinaryScanReads1914To1916.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1916<headSlot k) (high : headSlot k≤1918) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1917 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1918 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1917=5621 by decide +kernel] at lower
  rw [show firstHeadScore 1918=5625 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5621≤k := lower.trans starts
  have beforeEnd : k<5633 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1916 1918
    Rebate800OrdinaryScanReads1914To1916.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1916To1918

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1918To1920

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1919

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30713,31429)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8899,.truncation 4⟩, ⟨18651,.truncation 2⟩, ⟨20170,.fallback⟩, ⟨28309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13822,.truncation 3⟩, ⟨23480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17472,.truncation 2⟩, ⟨18651,.neighbor⟩, ⟨19451,.truncation 2⟩, ⟨20169,.fallback⟩, ⟨29109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13737,.truncation 3⟩, ⟨13738,.neighbor⟩, ⟨13743,.truncation 3⟩, ⟨13744,.neighbor⟩, ⟨13747,.truncation 3⟩, ⟨13748,.neighbor⟩, ⟨13749,.truncation 3⟩, ⟨13822,.neighbor⟩, ⟨14542,.truncation 3⟩, ⟨23097,.truncation 1⟩, ⟨23480,.neighbor⟩, ⟨24280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17472,.truncation 2⟩, ⟨19451,.neighbor⟩, ⟨20171,.truncation 2⟩, ⟨29909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23097,.truncation 1⟩, ⟨24280,.neighbor⟩, ⟨25080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23097,.truncation 1⟩, ⟨25080,.neighbor⟩, ⟨25796,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18651,20170)]
  | 1, true => [(19451,20169)]
  | _, _ => []

end Stage1919

namespace Stage1920

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30709,31426)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8883,.truncation 4⟩, ⟨18639,.truncation 2⟩, ⟨20159,.fallback⟩, ⟨28305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13806,.truncation 3⟩, ⟨23472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17460,.truncation 2⟩, ⟨18639,.neighbor⟩, ⟨19439,.truncation 2⟩, ⟨20159,.fallback⟩, ⟨29105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13733,.truncation 3⟩, ⟨13806,.neighbor⟩, ⟨14527,.truncation 3⟩, ⟨23089,.truncation 1⟩, ⟨23472,.neighbor⟩, ⟨24272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17460,.truncation 2⟩, ⟨19439,.neighbor⟩, ⟨20159,.truncation 2⟩, ⟨29905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23089,.truncation 1⟩, ⟨24272,.neighbor⟩, ⟨25072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23089,.truncation 1⟩, ⟨25072,.neighbor⟩, ⟨25792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18639,20159)]
  | 1, true => [(19439,20159)]
  | _, _ => []

end Stage1920

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1919.overrides,Stage1919.pieces⟩,Stage1919.quadraticRuns⟩,Stage1919.fullRuns⟩, ⟨⟨⟨Stage1920.overrides,Stage1920.pieces⟩,Stage1920.quadraticRuns⟩,Stage1920.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1920 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5629 (ordinaryHeadBands% 5629,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1918 Rebate800OrdinaryScanReads1916To1918.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1918<headSlot k) (high : headSlot k≤1920) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1919 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1920 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1919=5629 by decide +kernel] at lower
  rw [show firstHeadScore 1920=5633 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5629≤k := lower.trans starts
  have beforeEnd : k<5641 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1918 1920
    Rebate800OrdinaryScanReads1916To1918.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1918To1920

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1920To1922

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1921

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30705,31426)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8865,.truncation 4⟩, ⟨18627,.truncation 2⟩, ⟨20150,.fallback⟩, ⟨28301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13790,.truncation 3⟩, ⟨23464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17448,.truncation 2⟩, ⟨18627,.neighbor⟩, ⟨19427,.truncation 2⟩, ⟨20149,.fallback⟩, ⟨29101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13722,.truncation 3⟩, ⟨13723,.neighbor⟩, ⟨13728,.truncation 3⟩, ⟨13790,.neighbor⟩, ⟨14515,.truncation 3⟩, ⟨23081,.truncation 1⟩, ⟨23464,.neighbor⟩, ⟨24264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17448,.truncation 2⟩, ⟨19427,.neighbor⟩, ⟨20151,.truncation 2⟩, ⟨29901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23081,.truncation 1⟩, ⟨24264,.neighbor⟩, ⟨25064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23081,.truncation 1⟩, ⟨25064,.neighbor⟩, ⟨25784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18627,20150)]
  | 1, true => [(19427,20149)]
  | _, _ => []

end Stage1921

namespace Stage1922

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30701,31425)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8847,.truncation 4⟩, ⟨18615,.truncation 2⟩, ⟨20142,.fallback⟩, ⟨28297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13774,.truncation 3⟩, ⟨23456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17436,.truncation 2⟩, ⟨18615,.neighbor⟩, ⟨19415,.truncation 2⟩, ⟨20141,.fallback⟩, ⟨29097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13718,.truncation 3⟩, ⟨13774,.neighbor⟩, ⟨14502,.truncation 3⟩, ⟨23073,.truncation 1⟩, ⟨23456,.neighbor⟩, ⟨24256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17436,.truncation 2⟩, ⟨19415,.neighbor⟩, ⟨20143,.truncation 2⟩, ⟨29897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23073,.truncation 1⟩, ⟨24256,.neighbor⟩, ⟨25056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23073,.truncation 1⟩, ⟨25056,.neighbor⟩, ⟨25780,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18615,20142)]
  | 1, true => [(19415,20141)]
  | _, _ => []

end Stage1922

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1921.overrides,Stage1921.pieces⟩,Stage1921.quadraticRuns⟩,Stage1921.fullRuns⟩, ⟨⟨⟨Stage1922.overrides,Stage1922.pieces⟩,Stage1922.quadraticRuns⟩,Stage1922.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1922 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5637 (ordinaryHeadBands% 5637,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1920 Rebate800OrdinaryScanReads1918To1920.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1920<headSlot k) (high : headSlot k≤1922) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1921 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1922 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1921=5637 by decide +kernel] at lower
  rw [show firstHeadScore 1922=5641 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5637≤k := lower.trans starts
  have beforeEnd : k<5649 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1920 1922
    Rebate800OrdinaryScanReads1918To1920.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1920To1922

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1922To1924

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1923

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30697,31422)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8831,.truncation 4⟩, ⟨18603,.truncation 2⟩, ⟨20131,.fallback⟩, ⟨28293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13758,.truncation 3⟩, ⟨23448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17424,.truncation 2⟩, ⟨18603,.neighbor⟩, ⟨19403,.truncation 2⟩, ⟨20131,.fallback⟩, ⟨29093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13703,.truncation 3⟩, ⟨13708,.neighbor⟩, ⟨13709,.truncation 3⟩, ⟨13711,.neighbor⟩, ⟨13712,.truncation 3⟩, ⟨13758,.neighbor⟩, ⟨14487,.truncation 3⟩, ⟨23065,.truncation 1⟩, ⟨23448,.neighbor⟩, ⟨24248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17424,.truncation 2⟩, ⟨19403,.neighbor⟩, ⟨20131,.truncation 2⟩, ⟨29893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23065,.truncation 1⟩, ⟨24248,.neighbor⟩, ⟨25048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23065,.truncation 1⟩, ⟨25048,.neighbor⟩, ⟨25776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18603,20131)]
  | 1, true => [(19403,20131)]
  | _, _ => []

end Stage1923

namespace Stage1924

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30693,31422)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8813,.truncation 4⟩, ⟨18591,.truncation 2⟩, ⟨20122,.fallback⟩, ⟨28289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13742,.truncation 3⟩, ⟨23440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17412,.truncation 2⟩, ⟨18591,.neighbor⟩, ⟨19391,.truncation 2⟩, ⟨20121,.fallback⟩, ⟨29089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13686,.truncation 3⟩, ⟨13742,.neighbor⟩, ⟨14475,.truncation 3⟩, ⟨23057,.truncation 1⟩, ⟨23440,.neighbor⟩, ⟨24240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17412,.truncation 2⟩, ⟨19391,.neighbor⟩, ⟨20123,.truncation 2⟩, ⟨29889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23057,.truncation 1⟩, ⟨24240,.neighbor⟩, ⟨25040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23057,.truncation 1⟩, ⟨25040,.neighbor⟩, ⟨25768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18591,20122)]
  | 1, true => [(19391,20121)]
  | _, _ => []

end Stage1924

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1923.overrides,Stage1923.pieces⟩,Stage1923.quadraticRuns⟩,Stage1923.fullRuns⟩, ⟨⟨⟨Stage1924.overrides,Stage1924.pieces⟩,Stage1924.quadraticRuns⟩,Stage1924.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1924 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5645 (ordinaryHeadBands% 5645,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1922 Rebate800OrdinaryScanReads1920To1922.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1922<headSlot k) (high : headSlot k≤1924) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1923 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1924 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1923=5645 by decide +kernel] at lower
  rw [show firstHeadScore 1924=5649 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5645≤k := lower.trans starts
  have beforeEnd : k<5657 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1922 1924
    Rebate800OrdinaryScanReads1920To1922.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1922To1924

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1924To1926

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1925

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30689,31421)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8795,.truncation 4⟩, ⟨18579,.truncation 2⟩, ⟨20114,.fallback⟩, ⟨28285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13726,.truncation 3⟩, ⟨23432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17400,.truncation 2⟩, ⟨18579,.neighbor⟩, ⟨19379,.truncation 2⟩, ⟨20113,.fallback⟩, ⟨29085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13675,.truncation 3⟩, ⟨13676,.neighbor⟩, ⟨13685,.truncation 3⟩, ⟨13726,.neighbor⟩, ⟨14462,.truncation 3⟩, ⟨23049,.truncation 1⟩, ⟨23432,.neighbor⟩, ⟨24232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17400,.truncation 2⟩, ⟨19379,.neighbor⟩, ⟨20115,.truncation 2⟩, ⟨29885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23049,.truncation 1⟩, ⟨24232,.neighbor⟩, ⟨25032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23049,.truncation 1⟩, ⟨25032,.neighbor⟩, ⟨25764,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18579,20114)]
  | 1, true => [(19379,20113)]
  | _, _ => []

end Stage1925

namespace Stage1926

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30685,31418)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8779,.truncation 4⟩, ⟨18567,.truncation 2⟩, ⟨20103,.fallback⟩, ⟨28281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13710,.truncation 3⟩, ⟨23424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17388,.truncation 2⟩, ⟨18567,.neighbor⟩, ⟨19367,.truncation 2⟩, ⟨20103,.fallback⟩, ⟨29081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13671,.truncation 3⟩, ⟨13673,.neighbor⟩, ⟨13674,.truncation 3⟩, ⟨13710,.neighbor⟩, ⟨14447,.truncation 3⟩, ⟨23041,.truncation 1⟩, ⟨23424,.neighbor⟩, ⟨24224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17388,.truncation 2⟩, ⟨19367,.neighbor⟩, ⟨20103,.truncation 2⟩, ⟨29881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23041,.truncation 1⟩, ⟨24224,.neighbor⟩, ⟨25024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23041,.truncation 1⟩, ⟨25024,.neighbor⟩, ⟨25760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18567,20103)]
  | 1, true => [(19367,20103)]
  | _, _ => []

end Stage1926

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1925.overrides,Stage1925.pieces⟩,Stage1925.quadraticRuns⟩,Stage1925.fullRuns⟩, ⟨⟨⟨Stage1926.overrides,Stage1926.pieces⟩,Stage1926.quadraticRuns⟩,Stage1926.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1926 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5653 (ordinaryHeadBands% 5653,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1924 Rebate800OrdinaryScanReads1922To1924.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1924<headSlot k) (high : headSlot k≤1926) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1925 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1926 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1925=5653 by decide +kernel] at lower
  rw [show firstHeadScore 1926=5657 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5653≤k := lower.trans starts
  have beforeEnd : k<5665 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1924 1926
    Rebate800OrdinaryScanReads1922To1924.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1924To1926

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1926To1928

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1927

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30681,31418)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8761,.truncation 4⟩, ⟨18555,.truncation 2⟩, ⟨20094,.fallback⟩, ⟨28277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13694,.truncation 3⟩, ⟨23416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17376,.truncation 2⟩, ⟨18555,.neighbor⟩, ⟨19355,.truncation 2⟩, ⟨20094,.fallback⟩, ⟨29077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13655,.truncation 3⟩, ⟨13668,.neighbor⟩, ⟨13669,.truncation 3⟩, ⟨13694,.neighbor⟩, ⟨14435,.truncation 3⟩, ⟨23033,.truncation 1⟩, ⟨23416,.neighbor⟩, ⟨24216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17376,.truncation 2⟩, ⟨19355,.neighbor⟩, ⟨20095,.truncation 2⟩, ⟨29877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23033,.truncation 1⟩, ⟨24216,.neighbor⟩, ⟨25016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23033,.truncation 1⟩, ⟨25016,.neighbor⟩, ⟨25752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18555,20094)]
  | 1, true => [(19355,20094)]
  | _, _ => []

end Stage1927

namespace Stage1928

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30677,31417)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8743,.truncation 4⟩, ⟨18543,.truncation 2⟩, ⟨20086,.fallback⟩, ⟨28273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13678,.truncation 3⟩, ⟨23408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17364,.truncation 2⟩, ⟨18543,.neighbor⟩, ⟨19343,.truncation 2⟩, ⟨20085,.fallback⟩, ⟨29073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13648,.truncation 3⟩, ⟨13649,.neighbor⟩, ⟨13651,.truncation 3⟩, ⟨13678,.neighbor⟩, ⟨14422,.truncation 3⟩, ⟨23025,.truncation 1⟩, ⟨23408,.neighbor⟩, ⟨24208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17364,.truncation 2⟩, ⟨19343,.neighbor⟩, ⟨20087,.truncation 2⟩, ⟨29873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23025,.truncation 1⟩, ⟨24208,.neighbor⟩, ⟨25008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23025,.truncation 1⟩, ⟨25008,.neighbor⟩, ⟨25748,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18543,20086)]
  | 1, true => [(19343,20085)]
  | _, _ => []

end Stage1928

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1927.overrides,Stage1927.pieces⟩,Stage1927.quadraticRuns⟩,Stage1927.fullRuns⟩, ⟨⟨⟨Stage1928.overrides,Stage1928.pieces⟩,Stage1928.quadraticRuns⟩,Stage1928.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1928.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5661 (ordinaryHeadBands% 5661,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1926 Rebate800OrdinaryScanReads1924To1926.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1926<headSlot k) (high : headSlot k≤1928) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1927 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1928 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1927=5661 by decide +kernel] at lower
  rw [show firstHeadScore 1928=5665 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5661≤k := lower.trans starts
  have beforeEnd : k<5673 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1926 1928
    Rebate800OrdinaryScanReads1924To1926.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1926To1928

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1896To1928

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1896 1928 Rebate800OrdinaryBoundary1896.packed Rebate800OrdinaryBoundary1928.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1896To1898.block).append Rebate800OrdinaryScanReads1898To1900.block).append Rebate800OrdinaryScanReads1900To1902.block).append Rebate800OrdinaryScanReads1902To1904.block).append Rebate800OrdinaryScanReads1904To1906.block).append Rebate800OrdinaryScanReads1906To1908.block).append Rebate800OrdinaryScanReads1908To1910.block).append Rebate800OrdinaryScanReads1910To1912.block).append Rebate800OrdinaryScanReads1912To1914.block).append Rebate800OrdinaryScanReads1914To1916.block).append Rebate800OrdinaryScanReads1916To1918.block).append Rebate800OrdinaryScanReads1918To1920.block).append Rebate800OrdinaryScanReads1920To1922.block).append Rebate800OrdinaryScanReads1922To1924.block).append Rebate800OrdinaryScanReads1924To1926.block).append Rebate800OrdinaryScanReads1926To1928.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1896To1928
