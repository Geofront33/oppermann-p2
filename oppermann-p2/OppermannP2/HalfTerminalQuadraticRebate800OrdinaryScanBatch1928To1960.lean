import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1928
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedQuadraticScan
import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1960

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1928To1930

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1929

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30673,31415)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8727,.truncation 4⟩, ⟨18531,.truncation 2⟩, ⟨20075,.fallback⟩, ⟨28269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13662,.truncation 3⟩, ⟨23400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17352,.truncation 2⟩, ⟨18531,.neighbor⟩, ⟨19331,.truncation 2⟩, ⟨20075,.fallback⟩, ⟨29069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13639,.truncation 3⟩, ⟨13662,.neighbor⟩, ⟨14408,.truncation 3⟩, ⟨23017,.truncation 1⟩, ⟨23400,.neighbor⟩, ⟨24200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17352,.truncation 2⟩, ⟨19331,.neighbor⟩, ⟨20075,.truncation 2⟩, ⟨29869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23017,.truncation 1⟩, ⟨24200,.neighbor⟩, ⟨25000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23017,.truncation 1⟩, ⟨25000,.neighbor⟩, ⟨25744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18531,20075)]
  | 1, true => [(19331,20075)]
  | _, _ => []

end Stage1929

namespace Stage1930

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30669,31414)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8709,.truncation 4⟩, ⟨18519,.truncation 2⟩, ⟨20066,.fallback⟩, ⟨28265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13646,.truncation 3⟩, ⟨23392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17340,.truncation 2⟩, ⟨18519,.neighbor⟩, ⟨19319,.truncation 2⟩, ⟨20066,.fallback⟩, ⟨29065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13628,.truncation 3⟩, ⟨13629,.neighbor⟩, ⟨13631,.truncation 3⟩, ⟨13646,.neighbor⟩, ⟨14395,.truncation 3⟩, ⟨23009,.truncation 1⟩, ⟨23392,.neighbor⟩, ⟨24192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17340,.truncation 2⟩, ⟨19319,.neighbor⟩, ⟨20067,.truncation 2⟩, ⟨29865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23009,.truncation 1⟩, ⟨24192,.neighbor⟩, ⟨24992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23009,.truncation 1⟩, ⟨24992,.neighbor⟩, ⟨25736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18519,20066)]
  | 1, true => [(19319,20066)]
  | _, _ => []

end Stage1930

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1929.overrides,Stage1929.pieces⟩,Stage1929.quadraticRuns⟩,Stage1929.fullRuns⟩, ⟨⟨⟨Stage1930.overrides,Stage1930.pieces⟩,Stage1930.quadraticRuns⟩,Stage1930.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1930 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5669 (ordinaryHeadBands% 5669,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1928 Rebate800OrdinaryBoundary1928.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1928<headSlot k) (high : headSlot k≤1930) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1929 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1930 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1929=5669 by decide +kernel] at lower
  rw [show firstHeadScore 1930=5673 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5669≤k := lower.trans starts
  have beforeEnd : k<5681 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1928 1930
    Rebate800OrdinaryBoundary1928.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1928To1930

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1930To1932

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1931

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30665,31413)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8691,.truncation 4⟩, ⟨18507,.truncation 2⟩, ⟨20058,.fallback⟩, ⟨28261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13630,.truncation 3⟩, ⟨23384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17328,.truncation 2⟩, ⟨18507,.neighbor⟩, ⟨19307,.truncation 2⟩, ⟨20057,.fallback⟩, ⟨29061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13622,.truncation 3⟩, ⟨13630,.neighbor⟩, ⟨14382,.truncation 3⟩, ⟨23001,.truncation 1⟩, ⟨23384,.neighbor⟩, ⟨24184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17328,.truncation 2⟩, ⟨19307,.neighbor⟩, ⟨20059,.truncation 2⟩, ⟨29861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨23001,.truncation 1⟩, ⟨24184,.neighbor⟩, ⟨24984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨23001,.truncation 1⟩, ⟨24984,.neighbor⟩, ⟨25732,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18507,20058)]
  | 1, true => [(19307,20057)]
  | _, _ => []

end Stage1931

namespace Stage1932

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30661,31411)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8675,.truncation 4⟩, ⟨18495,.truncation 2⟩, ⟨20047,.fallback⟩, ⟨28257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13614,.truncation 3⟩, ⟨23376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17316,.truncation 2⟩, ⟨18495,.neighbor⟩, ⟨19295,.truncation 2⟩, ⟨20047,.fallback⟩, ⟨29057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13607,.truncation 3⟩, ⟨13609,.neighbor⟩, ⟨13610,.truncation 3⟩, ⟨13611,.neighbor⟩, ⟨13612,.truncation 3⟩, ⟨13614,.neighbor⟩, ⟨14368,.truncation 3⟩, ⟨22993,.truncation 1⟩, ⟨23376,.neighbor⟩, ⟨24176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17316,.truncation 2⟩, ⟨19295,.neighbor⟩, ⟨20047,.truncation 2⟩, ⟨29857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22993,.truncation 1⟩, ⟨24176,.neighbor⟩, ⟨24976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22993,.truncation 1⟩, ⟨24976,.neighbor⟩, ⟨25728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18495,20047)]
  | 1, true => [(19295,20047)]
  | _, _ => []

end Stage1932

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1931.overrides,Stage1931.pieces⟩,Stage1931.quadraticRuns⟩,Stage1931.fullRuns⟩, ⟨⟨⟨Stage1932.overrides,Stage1932.pieces⟩,Stage1932.quadraticRuns⟩,Stage1932.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1932 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5677 (ordinaryHeadBands% 5677,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1930 Rebate800OrdinaryScanReads1928To1930.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1930<headSlot k) (high : headSlot k≤1932) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1931 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1932 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1931=5677 by decide +kernel] at lower
  rw [show firstHeadScore 1932=5681 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5677≤k := lower.trans starts
  have beforeEnd : k<5689 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1930 1932
    Rebate800OrdinaryScanReads1928To1930.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1930To1932

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1932To1934

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1933

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30657,31411)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8657,.truncation 4⟩, ⟨18483,.truncation 2⟩, ⟨20038,.fallback⟩, ⟨28253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13598,.truncation 3⟩, ⟨23368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17304,.truncation 2⟩, ⟨18483,.neighbor⟩, ⟨19283,.truncation 2⟩, ⟨20038,.fallback⟩, ⟨29053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13591,.truncation 3⟩, ⟨13593,.neighbor⟩, ⟨13597,.truncation 3⟩, ⟨13598,.neighbor⟩, ⟨14356,.truncation 3⟩, ⟨22985,.truncation 1⟩, ⟨23368,.neighbor⟩, ⟨24168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17304,.truncation 2⟩, ⟨19283,.neighbor⟩, ⟨20039,.truncation 2⟩, ⟨29853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22985,.truncation 1⟩, ⟨24168,.neighbor⟩, ⟨24968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22985,.truncation 1⟩, ⟨24968,.neighbor⟩, ⟨25721,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18483,20038)]
  | 1, true => [(19283,20038)]
  | _, _ => []

end Stage1933

namespace Stage1934

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30653,31409)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8639,.truncation 4⟩, ⟨18471,.truncation 2⟩, ⟨20030,.fallback⟩, ⟨28249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13582,.truncation 3⟩, ⟨23360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17292,.truncation 2⟩, ⟨18471,.neighbor⟩, ⟨19271,.truncation 2⟩, ⟨20030,.fallback⟩, ⟨29049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14342,.truncation 3⟩, ⟨22977,.truncation 1⟩, ⟨23360,.neighbor⟩, ⟨24160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17292,.truncation 2⟩, ⟨19271,.neighbor⟩, ⟨20031,.truncation 2⟩, ⟨29849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22977,.truncation 1⟩, ⟨24160,.neighbor⟩, ⟨24960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22977,.truncation 1⟩, ⟨24960,.neighbor⟩, ⟨25716,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18471,20030)]
  | 1, true => [(19271,20030)]
  | _, _ => []

end Stage1934

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1933.overrides,Stage1933.pieces⟩,Stage1933.quadraticRuns⟩,Stage1933.fullRuns⟩, ⟨⟨⟨Stage1934.overrides,Stage1934.pieces⟩,Stage1934.quadraticRuns⟩,Stage1934.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1934 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5685 (ordinaryHeadBands% 5685,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1932 Rebate800OrdinaryScanReads1930To1932.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1932<headSlot k) (high : headSlot k≤1934) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1933 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1934 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1933=5685 by decide +kernel] at lower
  rw [show firstHeadScore 1934=5689 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5685≤k := lower.trans starts
  have beforeEnd : k<5697 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1932 1934
    Rebate800OrdinaryScanReads1930To1932.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1932To1934

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1934To1936

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1935

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30649,31407)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8623,.truncation 4⟩, ⟨18459,.truncation 2⟩, ⟨20019,.fallback⟩, ⟨28245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13566,.truncation 3⟩, ⟨23352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17280,.truncation 2⟩, ⟨18459,.neighbor⟩, ⟨19259,.truncation 2⟩, ⟨20019,.fallback⟩, ⟨29045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14328,.truncation 3⟩, ⟨22969,.truncation 1⟩, ⟨23352,.neighbor⟩, ⟨24152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17280,.truncation 2⟩, ⟨19259,.neighbor⟩, ⟨20020,.truncation 2⟩, ⟨29845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22969,.truncation 1⟩, ⟨24152,.neighbor⟩, ⟨24952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22969,.truncation 1⟩, ⟨24952,.neighbor⟩, ⟨25712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18459,20019)]
  | 1, true => [(19259,20019)]
  | _, _ => []

end Stage1935

namespace Stage1936

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30645,31407)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8605,.truncation 4⟩, ⟨18447,.truncation 2⟩, ⟨20011,.fallback⟩, ⟨28241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13550,.truncation 3⟩, ⟨23344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17268,.truncation 2⟩, ⟨18447,.neighbor⟩, ⟨19247,.truncation 2⟩, ⟨20010,.fallback⟩, ⟨29041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14316,.truncation 3⟩, ⟨22961,.truncation 1⟩, ⟨23344,.neighbor⟩, ⟨24144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17268,.truncation 2⟩, ⟨19247,.neighbor⟩, ⟨20011,.truncation 2⟩, ⟨29841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22961,.truncation 1⟩, ⟨24144,.neighbor⟩, ⟨24944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22961,.truncation 1⟩, ⟨24944,.neighbor⟩, ⟨25705,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18447,20011)]
  | 1, true => [(19247,20010)]
  | _, _ => []

end Stage1936

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1935.overrides,Stage1935.pieces⟩,Stage1935.quadraticRuns⟩,Stage1935.fullRuns⟩, ⟨⟨⟨Stage1936.overrides,Stage1936.pieces⟩,Stage1936.quadraticRuns⟩,Stage1936.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1936 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5693 (ordinaryHeadBands% 5693,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1934 Rebate800OrdinaryScanReads1932To1934.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1934<headSlot k) (high : headSlot k≤1936) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1935 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1936 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1935=5693 by decide +kernel] at lower
  rw [show firstHeadScore 1936=5697 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5693≤k := lower.trans starts
  have beforeEnd : k<5705 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1934 1936
    Rebate800OrdinaryScanReads1932To1934.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1934To1936

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1936To1938

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1937

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30641,31405)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8587,.truncation 4⟩, ⟨18435,.truncation 2⟩, ⟨20002,.fallback⟩, ⟨28237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13534,.truncation 3⟩, ⟨23336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17256,.truncation 2⟩, ⟨18435,.neighbor⟩, ⟨19235,.truncation 2⟩, ⟨20002,.fallback⟩, ⟨29037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14302,.truncation 3⟩, ⟨22953,.truncation 1⟩, ⟨23336,.neighbor⟩, ⟨24136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17256,.truncation 2⟩, ⟨19235,.neighbor⟩, ⟨20003,.truncation 2⟩, ⟨29837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22953,.truncation 1⟩, ⟨24136,.neighbor⟩, ⟨24936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30637,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22953,.truncation 1⟩, ⟨24936,.neighbor⟩, ⟨25701,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18435,20002)]
  | 1, true => [(19235,20002)]
  | _, _ => []

end Stage1937

namespace Stage1938

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30637,31403)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8571,.truncation 4⟩, ⟨18423,.truncation 2⟩, ⟨19991,.fallback⟩, ⟨28233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13518,.truncation 3⟩, ⟨23328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17244,.truncation 2⟩, ⟨18423,.neighbor⟩, ⟨19223,.truncation 2⟩, ⟨19991,.fallback⟩, ⟨29033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14288,.truncation 3⟩, ⟨22945,.truncation 1⟩, ⟨23328,.neighbor⟩, ⟨24128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17244,.truncation 2⟩, ⟨19223,.neighbor⟩, ⟨19992,.truncation 2⟩, ⟨29833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22945,.truncation 1⟩, ⟨24128,.neighbor⟩, ⟨24928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22945,.truncation 1⟩, ⟨24928,.neighbor⟩, ⟨25696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18423,19991)]
  | 1, true => [(19223,19991)]
  | _, _ => []

end Stage1938

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1937.overrides,Stage1937.pieces⟩,Stage1937.quadraticRuns⟩,Stage1937.fullRuns⟩, ⟨⟨⟨Stage1938.overrides,Stage1938.pieces⟩,Stage1938.quadraticRuns⟩,Stage1938.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1938 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5701 (ordinaryHeadBands% 5701,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1936 Rebate800OrdinaryScanReads1934To1936.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1936<headSlot k) (high : headSlot k≤1938) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1937 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1938 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1937=5701 by decide +kernel] at lower
  rw [show firstHeadScore 1938=5705 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5701≤k := lower.trans starts
  have beforeEnd : k<5713 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1936 1938
    Rebate800OrdinaryScanReads1934To1936.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1936To1938

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1938To1940

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1939

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30633,31403)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8553,.truncation 4⟩, ⟨18411,.truncation 2⟩, ⟨19983,.fallback⟩, ⟨28229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13502,.truncation 3⟩, ⟨23320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17232,.truncation 2⟩, ⟨18411,.neighbor⟩, ⟨19211,.truncation 2⟩, ⟨19982,.fallback⟩, ⟨29029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14276,.truncation 3⟩, ⟨22937,.truncation 1⟩, ⟨23320,.neighbor⟩, ⟨24120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17232,.truncation 2⟩, ⟨19211,.neighbor⟩, ⟨19984,.truncation 2⟩, ⟨29829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22937,.truncation 1⟩, ⟨24120,.neighbor⟩, ⟨24920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30629,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22937,.truncation 1⟩, ⟨24920,.neighbor⟩, ⟨25689,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18411,19983)]
  | 1, true => [(19211,19982)]
  | _, _ => []

end Stage1939

namespace Stage1940

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30629,31401)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8535,.truncation 4⟩, ⟨18399,.truncation 2⟩, ⟨19975,.fallback⟩, ⟨28225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13486,.truncation 3⟩, ⟨23312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17220,.truncation 2⟩, ⟨18399,.neighbor⟩, ⟨19199,.truncation 2⟩, ⟨19974,.fallback⟩, ⟨29025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14262,.truncation 3⟩, ⟨22929,.truncation 1⟩, ⟨23312,.neighbor⟩, ⟨24112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17220,.truncation 2⟩, ⟨19199,.neighbor⟩, ⟨19975,.truncation 2⟩, ⟨29825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22929,.truncation 1⟩, ⟨24112,.neighbor⟩, ⟨24912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22929,.truncation 1⟩, ⟨24912,.neighbor⟩, ⟨25685,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18399,19975)]
  | 1, true => [(19199,19974)]
  | _, _ => []

end Stage1940

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1939.overrides,Stage1939.pieces⟩,Stage1939.quadraticRuns⟩,Stage1939.fullRuns⟩, ⟨⟨⟨Stage1940.overrides,Stage1940.pieces⟩,Stage1940.quadraticRuns⟩,Stage1940.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1940 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5709 (ordinaryHeadBands% 5709,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1938 Rebate800OrdinaryScanReads1936To1938.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1938<headSlot k) (high : headSlot k≤1940) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1939 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1940 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1939=5709 by decide +kernel] at lower
  rw [show firstHeadScore 1940=5713 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5709≤k := lower.trans starts
  have beforeEnd : k<5721 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1938 1940
    Rebate800OrdinaryScanReads1936To1938.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1938To1940

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1940To1942

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1941

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30625,31399)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8519,.truncation 4⟩, ⟨18387,.truncation 2⟩, ⟨19963,.fallback⟩, ⟨28221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13470,.truncation 3⟩, ⟨23304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17208,.truncation 2⟩, ⟨18387,.neighbor⟩, ⟨19187,.truncation 2⟩, ⟨19963,.fallback⟩, ⟨29021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14248,.truncation 3⟩, ⟨22921,.truncation 1⟩, ⟨23304,.neighbor⟩, ⟨24104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17208,.truncation 2⟩, ⟨19187,.neighbor⟩, ⟨19964,.truncation 2⟩, ⟨29821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22921,.truncation 1⟩, ⟨24104,.neighbor⟩, ⟨24904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22921,.truncation 1⟩, ⟨24904,.neighbor⟩, ⟨25680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18387,19963)]
  | 1, true => [(19187,19963)]
  | _, _ => []

end Stage1941

namespace Stage1942

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30621,31399)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8501,.truncation 4⟩, ⟨18375,.truncation 2⟩, ⟨19955,.fallback⟩, ⟨28217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13454,.truncation 3⟩, ⟨23296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17196,.truncation 2⟩, ⟨18375,.neighbor⟩, ⟨19175,.truncation 2⟩, ⟨19954,.fallback⟩, ⟨29017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14236,.truncation 3⟩, ⟨22913,.truncation 1⟩, ⟨23296,.neighbor⟩, ⟨24096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17196,.truncation 2⟩, ⟨19175,.neighbor⟩, ⟨19956,.truncation 2⟩, ⟨29817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22913,.truncation 1⟩, ⟨24096,.neighbor⟩, ⟨24896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22913,.truncation 1⟩, ⟨24896,.neighbor⟩, ⟨25673,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18375,19955)]
  | 1, true => [(19175,19954)]
  | _, _ => []

end Stage1942

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1941.overrides,Stage1941.pieces⟩,Stage1941.quadraticRuns⟩,Stage1941.fullRuns⟩, ⟨⟨⟨Stage1942.overrides,Stage1942.pieces⟩,Stage1942.quadraticRuns⟩,Stage1942.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1942 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5717 (ordinaryHeadBands% 5717,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1940 Rebate800OrdinaryScanReads1938To1940.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1940<headSlot k) (high : headSlot k≤1942) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1941 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1942 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1941=5717 by decide +kernel] at lower
  rw [show firstHeadScore 1942=5721 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5717≤k := lower.trans starts
  have beforeEnd : k<5729 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1940 1942
    Rebate800OrdinaryScanReads1938To1940.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1940To1942

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1942To1944

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1943

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30617,31397)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8483,.truncation 4⟩, ⟨18363,.truncation 2⟩, ⟨19947,.fallback⟩, ⟨28213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13438,.truncation 3⟩, ⟨23288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17184,.truncation 2⟩, ⟨18363,.neighbor⟩, ⟨19163,.truncation 2⟩, ⟨19946,.fallback⟩, ⟨29013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14222,.truncation 3⟩, ⟨22905,.truncation 1⟩, ⟨23288,.neighbor⟩, ⟨24088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17184,.truncation 2⟩, ⟨19163,.neighbor⟩, ⟨19947,.truncation 2⟩, ⟨29813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22905,.truncation 1⟩, ⟨24088,.neighbor⟩, ⟨24888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨22905,.truncation 1⟩, ⟨24888,.neighbor⟩, ⟨25669,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18363,19947)]
  | 1, true => [(19163,19946)]
  | _, _ => []

end Stage1943

namespace Stage1944

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30613,31395)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8467,.truncation 4⟩, ⟨18351,.truncation 2⟩, ⟨19935,.fallback⟩, ⟨28209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13422,.truncation 3⟩, ⟨23280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17172,.truncation 2⟩, ⟨18351,.neighbor⟩, ⟨19151,.truncation 2⟩, ⟨19935,.fallback⟩, ⟨29009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14208,.truncation 3⟩, ⟨22897,.truncation 1⟩, ⟨23280,.neighbor⟩, ⟨24080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19151,.neighbor⟩, ⟨19936,.truncation 2⟩, ⟨29809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22897,.truncation 1⟩, ⟨24080,.neighbor⟩, ⟨24880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24880,.neighbor⟩, ⟨25664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18351,19935)]
  | 1, true => [(19151,19935)]
  | _, _ => []

end Stage1944

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1943.overrides,Stage1943.pieces⟩,Stage1943.quadraticRuns⟩,Stage1943.fullRuns⟩, ⟨⟨⟨Stage1944.overrides,Stage1944.pieces⟩,Stage1944.quadraticRuns⟩,Stage1944.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1944 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5725 (ordinaryHeadBands% 5725,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1942 Rebate800OrdinaryScanReads1940To1942.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1942<headSlot k) (high : headSlot k≤1944) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1943 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1944 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1943=5725 by decide +kernel] at lower
  rw [show firstHeadScore 1944=5729 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5725≤k := lower.trans starts
  have beforeEnd : k<5737 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1942 1944
    Rebate800OrdinaryScanReads1940To1942.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1942To1944

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1944To1946

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1945

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30609,31395)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8449,.truncation 4⟩, ⟨18339,.truncation 2⟩, ⟨19927,.fallback⟩, ⟨28205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13406,.truncation 3⟩, ⟨23272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17160,.truncation 2⟩, ⟨18339,.neighbor⟩, ⟨19139,.truncation 2⟩, ⟨19926,.fallback⟩, ⟨29005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14196,.truncation 3⟩, ⟨22889,.truncation 1⟩, ⟨23272,.neighbor⟩, ⟨24072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19139,.neighbor⟩, ⟨19928,.truncation 2⟩, ⟨29805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22889,.truncation 1⟩, ⟨24072,.neighbor⟩, ⟨24872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24872,.neighbor⟩, ⟨25657,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18339,19927)]
  | 1, true => [(19139,19926)]
  | _, _ => []

end Stage1945

namespace Stage1946

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30605,31393)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8431,.truncation 4⟩, ⟨18327,.truncation 2⟩, ⟨19919,.fallback⟩, ⟨28201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13390,.truncation 3⟩, ⟨23264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17148,.truncation 2⟩, ⟨18327,.neighbor⟩, ⟨19127,.truncation 2⟩, ⟨19918,.fallback⟩, ⟨29001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14182,.truncation 3⟩, ⟨22881,.truncation 1⟩, ⟨23264,.neighbor⟩, ⟨24064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19127,.neighbor⟩, ⟨19919,.truncation 2⟩, ⟨29801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22881,.truncation 1⟩, ⟨24064,.neighbor⟩, ⟨24864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24864,.neighbor⟩, ⟨25653,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18327,19919)]
  | 1, true => [(19127,19918)]
  | _, _ => []

end Stage1946

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1945.overrides,Stage1945.pieces⟩,Stage1945.quadraticRuns⟩,Stage1945.fullRuns⟩, ⟨⟨⟨Stage1946.overrides,Stage1946.pieces⟩,Stage1946.quadraticRuns⟩,Stage1946.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1946 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5733 (ordinaryHeadBands% 5733,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1944 Rebate800OrdinaryScanReads1942To1944.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1944<headSlot k) (high : headSlot k≤1946) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1945 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1946 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1945=5733 by decide +kernel] at lower
  rw [show firstHeadScore 1946=5737 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5733≤k := lower.trans starts
  have beforeEnd : k<5745 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1944 1946
    Rebate800OrdinaryScanReads1942To1944.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1944To1946

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1946To1948

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1947

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30601,31392)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8415,.truncation 4⟩, ⟨18315,.truncation 2⟩, ⟨19907,.fallback⟩, ⟨28197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13374,.truncation 3⟩, ⟨23256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17136,.truncation 2⟩, ⟨18315,.neighbor⟩, ⟨19115,.truncation 2⟩, ⟨19907,.fallback⟩, ⟨28997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14169,.truncation 3⟩, ⟨22873,.truncation 1⟩, ⟨23256,.neighbor⟩, ⟨24056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19115,.neighbor⟩, ⟨19908,.truncation 2⟩, ⟨29797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22873,.truncation 1⟩, ⟨24056,.neighbor⟩, ⟨24856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24856,.neighbor⟩, ⟨25648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18315,19907)]
  | 1, true => [(19115,19907)]
  | _, _ => []

end Stage1947

namespace Stage1948

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30597,31391)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8397,.truncation 4⟩, ⟨18303,.truncation 2⟩, ⟨19899,.fallback⟩, ⟨28193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13358,.truncation 3⟩, ⟨23248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17124,.truncation 2⟩, ⟨18303,.neighbor⟩, ⟨19103,.truncation 2⟩, ⟨19899,.fallback⟩, ⟨28993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14156,.truncation 3⟩, ⟨22865,.truncation 1⟩, ⟨23248,.neighbor⟩, ⟨24048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19103,.neighbor⟩, ⟨19900,.truncation 2⟩, ⟨29793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22865,.truncation 1⟩, ⟨24048,.neighbor⟩, ⟨24848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24848,.neighbor⟩, ⟨25641,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18303,19899)]
  | 1, true => [(19103,19899)]
  | _, _ => []

end Stage1948

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1947.overrides,Stage1947.pieces⟩,Stage1947.quadraticRuns⟩,Stage1947.fullRuns⟩, ⟨⟨⟨Stage1948.overrides,Stage1948.pieces⟩,Stage1948.quadraticRuns⟩,Stage1948.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1948 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5741 (ordinaryHeadBands% 5741,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1946 Rebate800OrdinaryScanReads1944To1946.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1946<headSlot k) (high : headSlot k≤1948) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1947 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1948 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1947=5741 by decide +kernel] at lower
  rw [show firstHeadScore 1948=5745 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5741≤k := lower.trans starts
  have beforeEnd : k<5753 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1946 1948
    Rebate800OrdinaryScanReads1944To1946.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1946To1948

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1948To1950

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1949

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30593,31389)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8379,.truncation 4⟩, ⟨18291,.truncation 2⟩, ⟨19891,.fallback⟩, ⟨28189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13342,.truncation 3⟩, ⟨23240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17112,.truncation 2⟩, ⟨18291,.neighbor⟩, ⟨19091,.truncation 2⟩, ⟨19890,.fallback⟩, ⟨28989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14142,.truncation 3⟩, ⟨22857,.truncation 1⟩, ⟨23240,.neighbor⟩, ⟨24040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19091,.neighbor⟩, ⟨19891,.truncation 2⟩, ⟨29789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22857,.truncation 1⟩, ⟨24040,.neighbor⟩, ⟨24840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24840,.neighbor⟩, ⟨25637,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18291,19891)]
  | 1, true => [(19091,19890)]
  | _, _ => []

end Stage1949

namespace Stage1950

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30589,31385)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8363,.truncation 4⟩, ⟨18279,.truncation 2⟩, ⟨19880,.fallback⟩, ⟨28185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13326,.truncation 3⟩, ⟨23232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17100,.truncation 2⟩, ⟨18279,.neighbor⟩, ⟨19079,.truncation 2⟩, ⟨19879,.fallback⟩, ⟨28985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14126,.truncation 3⟩, ⟨22849,.truncation 1⟩, ⟨23232,.neighbor⟩, ⟨24032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19079,.neighbor⟩, ⟨19879,.truncation 2⟩, ⟨29785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22849,.truncation 1⟩, ⟨24032,.neighbor⟩, ⟨24832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24832,.neighbor⟩, ⟨25632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18279,19880)]
  | 1, true => [(19079,19879)]
  | _, _ => []

end Stage1950

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1949.overrides,Stage1949.pieces⟩,Stage1949.quadraticRuns⟩,Stage1949.fullRuns⟩, ⟨⟨⟨Stage1950.overrides,Stage1950.pieces⟩,Stage1950.quadraticRuns⟩,Stage1950.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1950 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5749 (ordinaryHeadBands% 5749,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1948 Rebate800OrdinaryScanReads1946To1948.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1948<headSlot k) (high : headSlot k≤1950) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1949 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1950 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1949=5749 by decide +kernel] at lower
  rw [show firstHeadScore 1950=5753 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5749≤k := lower.trans starts
  have beforeEnd : k<5761 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1948 1950
    Rebate800OrdinaryScanReads1946To1948.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1948To1950

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1950To1952

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1951

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30585,31381)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8345,.truncation 4⟩, ⟨18267,.truncation 2⟩, ⟨19871,.fallback⟩, ⟨28181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13310,.truncation 3⟩, ⟨23224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17088,.truncation 2⟩, ⟨18267,.neighbor⟩, ⟨19067,.truncation 2⟩, ⟨19871,.fallback⟩, ⟨28981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14110,.truncation 3⟩, ⟨22841,.truncation 1⟩, ⟨23224,.neighbor⟩, ⟨24024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19067,.neighbor⟩, ⟨19867,.truncation 2⟩, ⟨19870,.fallback⟩, ⟨29781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22841,.truncation 1⟩, ⟨24024,.neighbor⟩, ⟨24824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24824,.neighbor⟩, ⟨25624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18267,19871)]
  | 1, true => [(19067,19871)]
  | 2, true => [(19867,19870)]
  | _, _ => []

end Stage1951

namespace Stage1952

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30581,31377)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8327,.truncation 4⟩, ⟨18255,.truncation 2⟩, ⟨19863,.fallback⟩, ⟨28177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13294,.truncation 3⟩, ⟨23216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17076,.truncation 2⟩, ⟨18255,.neighbor⟩, ⟨19055,.truncation 2⟩, ⟨19863,.fallback⟩, ⟨28977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14094,.truncation 3⟩, ⟨22833,.truncation 1⟩, ⟨23216,.neighbor⟩, ⟨24016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19055,.neighbor⟩, ⟨19855,.truncation 2⟩, ⟨19862,.fallback⟩, ⟨29777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22833,.truncation 1⟩, ⟨24016,.neighbor⟩, ⟨24816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24816,.neighbor⟩, ⟨25616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18255,19863)]
  | 1, true => [(19055,19863)]
  | 2, true => [(19855,19862)]
  | _, _ => []

end Stage1952

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1951.overrides,Stage1951.pieces⟩,Stage1951.quadraticRuns⟩,Stage1951.fullRuns⟩, ⟨⟨⟨Stage1952.overrides,Stage1952.pieces⟩,Stage1952.quadraticRuns⟩,Stage1952.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1952 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5757 (ordinaryHeadBands% 5757,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1950 Rebate800OrdinaryScanReads1948To1950.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1950<headSlot k) (high : headSlot k≤1952) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1951 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1952 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1951=5757 by decide +kernel] at lower
  rw [show firstHeadScore 1952=5761 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5757≤k := lower.trans starts
  have beforeEnd : k<5769 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1950 1952
    Rebate800OrdinaryScanReads1948To1950.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1950To1952

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1952To1954

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1953

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30577,31373)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8311,.truncation 4⟩, ⟨18243,.truncation 2⟩, ⟨19851,.fallback⟩, ⟨28173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13278,.truncation 3⟩, ⟨23208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17064,.truncation 2⟩, ⟨18243,.neighbor⟩, ⟨19043,.truncation 2⟩, ⟨19851,.fallback⟩, ⟨28973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14078,.truncation 3⟩, ⟨22825,.truncation 1⟩, ⟨23208,.neighbor⟩, ⟨24008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19043,.neighbor⟩, ⟨19843,.truncation 2⟩, ⟨19851,.fallback⟩, ⟨29773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22825,.truncation 1⟩, ⟨24008,.neighbor⟩, ⟨24808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24808,.neighbor⟩, ⟨25608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18243,19851)]
  | 1, true => [(19043,19851)]
  | 2, true => [(19843,19851)]
  | _, _ => []

end Stage1953

namespace Stage1954

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30573,31369)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8293,.truncation 4⟩, ⟨18231,.truncation 2⟩, ⟨19839,.fallback⟩, ⟨28169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13262,.truncation 3⟩, ⟨23200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17052,.truncation 2⟩, ⟨18231,.neighbor⟩, ⟨19031,.truncation 2⟩, ⟨19839,.fallback⟩, ⟨28969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14062,.truncation 3⟩, ⟨22817,.truncation 1⟩, ⟨23200,.neighbor⟩, ⟨24000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19031,.neighbor⟩, ⟨19831,.truncation 2⟩, ⟨19839,.fallback⟩, ⟨29769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22817,.truncation 1⟩, ⟨24000,.neighbor⟩, ⟨24800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24800,.neighbor⟩, ⟨25600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18231,19839)]
  | 1, true => [(19031,19839)]
  | 2, true => [(19831,19839)]
  | _, _ => []

end Stage1954

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1953.overrides,Stage1953.pieces⟩,Stage1953.quadraticRuns⟩,Stage1953.fullRuns⟩, ⟨⟨⟨Stage1954.overrides,Stage1954.pieces⟩,Stage1954.quadraticRuns⟩,Stage1954.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1954 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5765 (ordinaryHeadBands% 5765,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1952 Rebate800OrdinaryScanReads1950To1952.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1952<headSlot k) (high : headSlot k≤1954) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1953 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1954 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1953=5765 by decide +kernel] at lower
  rw [show firstHeadScore 1954=5769 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5765≤k := lower.trans starts
  have beforeEnd : k<5777 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1952 1954
    Rebate800OrdinaryScanReads1950To1952.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1952To1954

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1954To1956

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1955

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30569,31365)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8273,.truncation 4⟩, ⟨18219,.truncation 2⟩, ⟨19827,.fallback⟩, ⟨28165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13246,.truncation 3⟩, ⟨23192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17040,.truncation 2⟩, ⟨18219,.neighbor⟩, ⟨19019,.truncation 2⟩, ⟨19827,.fallback⟩, ⟨28965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14046,.truncation 3⟩, ⟨22809,.truncation 1⟩, ⟨23192,.neighbor⟩, ⟨23992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19019,.neighbor⟩, ⟨19819,.truncation 2⟩, ⟨19827,.fallback⟩, ⟨29765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22809,.truncation 1⟩, ⟨23992,.neighbor⟩, ⟨24792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24792,.neighbor⟩, ⟨25592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18219,19827)]
  | 1, true => [(19019,19827)]
  | 2, true => [(19819,19827)]
  | _, _ => []

end Stage1955

namespace Stage1956

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30565,31361)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8253,.truncation 4⟩, ⟨18207,.truncation 2⟩, ⟨19815,.fallback⟩, ⟨28161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13230,.truncation 3⟩, ⟨23184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17028,.truncation 2⟩, ⟨18207,.neighbor⟩, ⟨19007,.truncation 2⟩, ⟨19815,.fallback⟩, ⟨28961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14030,.truncation 3⟩, ⟨22801,.truncation 1⟩, ⟨23184,.neighbor⟩, ⟨23984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19007,.neighbor⟩, ⟨19807,.truncation 2⟩, ⟨19815,.fallback⟩, ⟨29761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22801,.truncation 1⟩, ⟨23984,.neighbor⟩, ⟨24784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24784,.neighbor⟩, ⟨25584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18207,19815)]
  | 1, true => [(19007,19815)]
  | 2, true => [(19807,19815)]
  | _, _ => []

end Stage1956

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1955.overrides,Stage1955.pieces⟩,Stage1955.quadraticRuns⟩,Stage1955.fullRuns⟩, ⟨⟨⟨Stage1956.overrides,Stage1956.pieces⟩,Stage1956.quadraticRuns⟩,Stage1956.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1956 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5773 (ordinaryHeadBands% 5773,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1954 Rebate800OrdinaryScanReads1952To1954.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1954<headSlot k) (high : headSlot k≤1956) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1955 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1956 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1955=5773 by decide +kernel] at lower
  rw [show firstHeadScore 1956=5777 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5773≤k := lower.trans starts
  have beforeEnd : k<5785 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1954 1956
    Rebate800OrdinaryScanReads1952To1954.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1954To1956

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1956To1958

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1957

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30561,31357)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8233,.truncation 4⟩, ⟨18195,.truncation 2⟩, ⟨19803,.fallback⟩, ⟨28157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13214,.truncation 3⟩, ⟨23176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17016,.truncation 2⟩, ⟨18195,.neighbor⟩, ⟨18995,.truncation 2⟩, ⟨19803,.fallback⟩, ⟨28957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨14014,.truncation 3⟩, ⟨22793,.truncation 1⟩, ⟨23176,.neighbor⟩, ⟨23976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18995,.neighbor⟩, ⟨19795,.truncation 2⟩, ⟨19803,.fallback⟩, ⟨29757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22793,.truncation 1⟩, ⟨23976,.neighbor⟩, ⟨24776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24776,.neighbor⟩, ⟨25576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18195,19803)]
  | 1, true => [(18995,19803)]
  | 2, true => [(19795,19803)]
  | _, _ => []

end Stage1957

namespace Stage1958

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30557,31353)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8213,.truncation 4⟩, ⟨18183,.truncation 2⟩, ⟨19791,.fallback⟩, ⟨28153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13198,.truncation 3⟩, ⟨23168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17004,.truncation 2⟩, ⟨18183,.neighbor⟩, ⟨18983,.truncation 2⟩, ⟨19791,.fallback⟩, ⟨28953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13998,.truncation 3⟩, ⟨22785,.truncation 1⟩, ⟨23168,.neighbor⟩, ⟨23968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18983,.neighbor⟩, ⟨19783,.truncation 2⟩, ⟨19791,.fallback⟩, ⟨29753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22785,.truncation 1⟩, ⟨23968,.neighbor⟩, ⟨24768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24768,.neighbor⟩, ⟨25568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18183,19791)]
  | 1, true => [(18983,19791)]
  | 2, true => [(19783,19791)]
  | _, _ => []

end Stage1958

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1957.overrides,Stage1957.pieces⟩,Stage1957.quadraticRuns⟩,Stage1957.fullRuns⟩, ⟨⟨⟨Stage1958.overrides,Stage1958.pieces⟩,Stage1958.quadraticRuns⟩,Stage1958.fullRuns⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1958 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5781 (ordinaryHeadBands% 5781,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1956 Rebate800OrdinaryScanReads1954To1956.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1956<headSlot k) (high : headSlot k≤1958) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1957 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1958 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1957=5781 by decide +kernel] at lower
  rw [show firstHeadScore 1958=5785 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5781≤k := lower.trans starts
  have beforeEnd : k<5793 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1956 1958
    Rebate800OrdinaryScanReads1954To1956.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1956To1958

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1958To1960

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1959

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30553,31349)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8193,.truncation 4⟩, ⟨18171,.truncation 2⟩, ⟨19779,.fallback⟩, ⟨28149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13182,.truncation 3⟩, ⟨23160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16992,.truncation 2⟩, ⟨18171,.neighbor⟩, ⟨18971,.truncation 2⟩, ⟨19779,.fallback⟩, ⟨28949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13982,.truncation 3⟩, ⟨22777,.truncation 1⟩, ⟨23160,.neighbor⟩, ⟨23960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18971,.neighbor⟩, ⟨19771,.truncation 2⟩, ⟨19779,.fallback⟩, ⟨29749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22777,.truncation 1⟩, ⟨23960,.neighbor⟩, ⟨24760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24760,.neighbor⟩, ⟨25560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18171,19779)]
  | 1, true => [(18971,19779)]
  | 2, true => [(19771,19779)]
  | _, _ => []

end Stage1959

namespace Stage1960

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def fullRuns : ℕ → List (ℕ × ℕ)
  | 4 => [(30549,31345)]
  | _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨8173,.truncation 4⟩, ⟨18159,.truncation 2⟩, ⟨19767,.fallback⟩, ⟨28145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨13166,.truncation 3⟩, ⟨23152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨16980,.truncation 2⟩, ⟨18159,.neighbor⟩, ⟨18959,.truncation 2⟩, ⟨19767,.fallback⟩, ⟨28945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨13966,.truncation 3⟩, ⟨22769,.truncation 1⟩, ⟨23152,.neighbor⟩, ⟨23952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18959,.neighbor⟩, ⟨19759,.truncation 2⟩, ⟨19767,.fallback⟩, ⟨29745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22769,.truncation 1⟩, ⟨23952,.neighbor⟩, ⟨24752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨30545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24752,.neighbor⟩, ⟨25552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | _, _ => []

def quadraticRuns : ℕ → Bool → List (ℕ × ℕ)
  | 0, true => [(18159,19767)]
  | 1, true => [(18959,19767)]
  | 2, true => [(19759,19767)]
  | _, _ => []

end Stage1960

private def plans : List FullQuadraticPlan := [⟨⟨⟨Stage1959.overrides,Stage1959.pieces⟩,Stage1959.quadraticRuns⟩,Stage1959.fullRuns⟩, ⟨⟨⟨Stage1960.overrides,Stage1960.pieces⟩,Stage1960.quadraticRuns⟩,Stage1960.fullRuns⟩]

def packed := Rebate800OrdinaryBoundary1960.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 5789 (ordinaryHeadBands% 5789,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReadsFullQuadratic reads 1958 Rebate800OrdinaryScanReads1956To1958.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1958<headSlot k) (high : headSlot k≤1960) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1959 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1960 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1959=5789 by decide +kernel] at lower
  rw [show firstHeadScore 1960=5793 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 5789≤k := lower.trans starts
  have beforeEnd : k<5801 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1958 1960
    Rebate800OrdinaryScanReads1956To1958.packed packed :=
  OrdinaryPackedRuns.certified_block_full_quadratic checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1958To1960

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1928To1960

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1928 1960 Rebate800OrdinaryBoundary1928.packed Rebate800OrdinaryBoundary1960.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1928To1930.block).append Rebate800OrdinaryScanReads1930To1932.block).append Rebate800OrdinaryScanReads1932To1934.block).append Rebate800OrdinaryScanReads1934To1936.block).append Rebate800OrdinaryScanReads1936To1938.block).append Rebate800OrdinaryScanReads1938To1940.block).append Rebate800OrdinaryScanReads1940To1942.block).append Rebate800OrdinaryScanReads1942To1944.block).append Rebate800OrdinaryScanReads1944To1946.block).append Rebate800OrdinaryScanReads1946To1948.block).append Rebate800OrdinaryScanReads1948To1950.block).append Rebate800OrdinaryScanReads1950To1952.block).append Rebate800OrdinaryScanReads1952To1954.block).append Rebate800OrdinaryScanReads1954To1956.block).append Rebate800OrdinaryScanReads1956To1958.block).append Rebate800OrdinaryScanReads1958To1960.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1928To1960
