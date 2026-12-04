import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary998
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1030

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads998To1000

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage999

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21977,.truncation 4⟩, ⟨27252,.truncation 2⟩, ⟨31339,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24653,.truncation 3⟩, ⟨29540,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21961,.truncation 4⟩, ⟨26552,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32139,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24390,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨24395,.truncation 3⟩, ⟨24653,.neighbor⟩, ⟨29150,.truncation 1⟩, ⟨29540,.neighbor⟩, ⟨29850,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21945,.truncation 4⟩, ⟨26552,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32939,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24382,.truncation 3⟩, ⟨24383,.neighbor⟩, ⟨24385,.truncation 3⟩, ⟨24386,.neighbor⟩, ⟨24387,.truncation 3⟩, ⟨24653,.neighbor⟩, ⟨29150,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21931,.truncation 4⟩, ⟨26552,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33739,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24333,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24340,.truncation 3⟩, ⟨24343,.neighbor⟩, ⟨24344,.truncation 3⟩, ⟨24653,.neighbor⟩, ⟨29150,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage999

namespace Stage1000

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21980,.truncation 4⟩, ⟨27250,.truncation 2⟩, ⟨31338,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24650,.truncation 3⟩, ⟨29538,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21967,.truncation 4⟩, ⟨26549,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32138,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24382,.truncation 3⟩, ⟨24383,.neighbor⟩, ⟨24385,.truncation 3⟩, ⟨24386,.neighbor⟩, ⟨24387,.truncation 3⟩, ⟨24650,.neighbor⟩, ⟨29148,.truncation 1⟩, ⟨29538,.neighbor⟩, ⟨29849,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21953,.truncation 4⟩, ⟨26549,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32938,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24382,.truncation 3⟩, ⟨24383,.neighbor⟩, ⟨24384,.truncation 3⟩, ⟨24650,.neighbor⟩, ⟨29148,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21939,.truncation 4⟩, ⟨26549,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24337,.truncation 3⟩, ⟨24650,.neighbor⟩, ⟨29148,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1000

private def plans : List Plan := [⟨Stage999.overrides,Stage999.pieces⟩, ⟨Stage1000.overrides,Stage1000.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1000 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2599 (ordinaryHeadBands% 2599,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 998 Rebate800OrdinaryBoundary998.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 998<headSlot k) (high : headSlot k≤1000) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 999 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1000 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 999=2599 by decide +kernel] at lower
  rw [show firstHeadScore 1000=2600 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2599≤k := lower.trans starts
  have beforeEnd : k<2608 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 998 1000
    Rebate800OrdinaryBoundary998.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads998To1000

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1000To1002

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1001

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21973,.truncation 4⟩, ⟨27247,.truncation 2⟩, ⟨31337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24646,.truncation 3⟩, ⟨29536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21958,.truncation 4⟩, ⟨26546,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24382,.truncation 3⟩, ⟨24383,.neighbor⟩, ⟨24384,.truncation 3⟩, ⟨24646,.neighbor⟩, ⟨29146,.truncation 1⟩, ⟨29536,.neighbor⟩, ⟨29848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21943,.truncation 4⟩, ⟨26546,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24372,.truncation 3⟩, ⟨24373,.neighbor⟩, ⟨24376,.truncation 3⟩, ⟨24377,.neighbor⟩, ⟨24379,.truncation 3⟩, ⟨24381,.neighbor⟩, ⟨24382,.truncation 3⟩, ⟨24646,.neighbor⟩, ⟨29146,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21929,.truncation 4⟩, ⟨26546,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24646,.neighbor⟩, ⟨29146,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1001

namespace Stage1002

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21968,.truncation 4⟩, ⟨27245,.truncation 2⟩, ⟨31336,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24643,.truncation 3⟩, ⟨29534,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21954,.truncation 4⟩, ⟨26543,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32136,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24372,.truncation 3⟩, ⟨24373,.neighbor⟩, ⟨24376,.truncation 3⟩, ⟨24377,.neighbor⟩, ⟨24379,.truncation 3⟩, ⟨24381,.neighbor⟩, ⟨24382,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨29144,.truncation 1⟩, ⟨29534,.neighbor⟩, ⟨29846,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21939,.truncation 4⟩, ⟨26543,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32936,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24372,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨24375,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨29144,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21925,.truncation 4⟩, ⟨26543,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33736,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨29144,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1002

private def plans : List Plan := [⟨Stage1001.overrides,Stage1001.pieces⟩, ⟨Stage1002.overrides,Stage1002.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1002 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2601 (ordinaryHeadBands% 2601,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1000 Rebate800OrdinaryScanReads998To1000.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1000<headSlot k) (high : headSlot k≤1002) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1001 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1002 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1001=2601 by decide +kernel] at lower
  rw [show firstHeadScore 1002=2602 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2601≤k := lower.trans starts
  have beforeEnd : k<2610 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1000 1002
    Rebate800OrdinaryScanReads998To1000.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1000To1002

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1002To1004

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1003

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21974,.truncation 4⟩, ⟨27243,.truncation 2⟩, ⟨31335,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24640,.truncation 3⟩, ⟨29532,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21962,.truncation 4⟩, ⟨26540,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32135,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24372,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨24375,.truncation 3⟩, ⟨24640,.neighbor⟩, ⟨29142,.truncation 1⟩, ⟨29532,.neighbor⟩, ⟨29845,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21949,.truncation 4⟩, ⟨26540,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24366,.truncation 3⟩, ⟨24367,.neighbor⟩, ⟨24371,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨24375,.truncation 3⟩, ⟨24640,.neighbor⟩, ⟨29142,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21937,.truncation 4⟩, ⟨26540,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33735,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24328,.truncation 3⟩, ⟨24329,.neighbor⟩, ⟨24331,.truncation 3⟩, ⟨24640,.neighbor⟩, ⟨29142,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1003

namespace Stage1004

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21954,.truncation 4⟩, ⟨27240,.truncation 2⟩, ⟨31334,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24636,.truncation 3⟩, ⟨29530,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21938,.truncation 4⟩, ⟨26537,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32134,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24366,.truncation 3⟩, ⟨24367,.neighbor⟩, ⟨24371,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨24375,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨29140,.truncation 1⟩, ⟨29530,.neighbor⟩, ⟨29844,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21922,.truncation 4⟩, ⟨26537,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24364,.truncation 3⟩, ⟨24367,.neighbor⟩, ⟨24369,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨29140,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21908,.truncation 4⟩, ⟨26537,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33734,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24324,.truncation 3⟩, ⟨24325,.neighbor⟩, ⟨24326,.truncation 3⟩, ⟨24327,.neighbor⟩, ⟨24328,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨29140,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1004

private def plans : List Plan := [⟨Stage1003.overrides,Stage1003.pieces⟩, ⟨Stage1004.overrides,Stage1004.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1004 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2603 (ordinaryHeadBands% 2603,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1002 Rebate800OrdinaryScanReads1000To1002.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1002<headSlot k) (high : headSlot k≤1004) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1003 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1004 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1003=2603 by decide +kernel] at lower
  rw [show firstHeadScore 1004=2604 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2603≤k := lower.trans starts
  have beforeEnd : k<2612 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1002 1004
    Rebate800OrdinaryScanReads1000To1002.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1002To1004

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1004To1006

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1005

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21957,.truncation 4⟩, ⟨27238,.truncation 2⟩, ⟨31333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24633,.truncation 3⟩, ⟨29528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21943,.truncation 4⟩, ⟨26534,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24364,.truncation 3⟩, ⟨24367,.neighbor⟩, ⟨24369,.truncation 3⟩, ⟨24633,.neighbor⟩, ⟨29138,.truncation 1⟩, ⟨29528,.neighbor⟩, ⟨29842,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21929,.truncation 4⟩, ⟨26534,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24361,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24364,.truncation 3⟩, ⟨24633,.neighbor⟩, ⟨29138,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21915,.truncation 4⟩, ⟨26534,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24320,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨24324,.truncation 3⟩, ⟨24327,.neighbor⟩, ⟨24328,.truncation 3⟩, ⟨24633,.neighbor⟩, ⟨29138,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1005

namespace Stage1006

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21956,.truncation 4⟩, ⟨27236,.truncation 2⟩, ⟨31332,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24630,.truncation 3⟩, ⟨29526,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21943,.truncation 4⟩, ⟨26531,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32132,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24361,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24364,.truncation 3⟩, ⟨24630,.neighbor⟩, ⟨29136,.truncation 1⟩, ⟨29526,.neighbor⟩, ⟨29841,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21929,.truncation 4⟩, ⟨26531,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24361,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24363,.truncation 3⟩, ⟨24630,.neighbor⟩, ⟨29136,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21916,.truncation 4⟩, ⟨26531,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33732,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24320,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨24323,.truncation 3⟩, ⟨24630,.neighbor⟩, ⟨29136,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1006

private def plans : List Plan := [⟨Stage1005.overrides,Stage1005.pieces⟩, ⟨Stage1006.overrides,Stage1006.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1006 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2605 (ordinaryHeadBands% 2605,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1004 Rebate800OrdinaryScanReads1002To1004.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1004<headSlot k) (high : headSlot k≤1006) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1005 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1006 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1005=2605 by decide +kernel] at lower
  rw [show firstHeadScore 1006=2606 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2605≤k := lower.trans starts
  have beforeEnd : k<2614 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1004 1006
    Rebate800OrdinaryScanReads1002To1004.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1004To1006

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1006To1008

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1007

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21944,.truncation 4⟩, ⟨27233,.truncation 2⟩, ⟨31331,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24626,.truncation 3⟩, ⟨29524,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21929,.truncation 4⟩, ⟨26528,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32131,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24361,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24363,.truncation 3⟩, ⟨24626,.neighbor⟩, ⟨29134,.truncation 1⟩, ⟨29524,.neighbor⟩, ⟨29840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21914,.truncation 4⟩, ⟨26528,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32931,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24356,.truncation 3⟩, ⟨24357,.neighbor⟩, ⟨24360,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24363,.truncation 3⟩, ⟨24626,.neighbor⟩, ⟨29134,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21899,.truncation 4⟩, ⟨26528,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33731,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24314,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24317,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24322,.neighbor⟩, ⟨24323,.truncation 3⟩, ⟨24626,.neighbor⟩, ⟨29134,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1007

namespace Stage1008

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21942,.truncation 4⟩, ⟨27231,.truncation 2⟩, ⟨31330,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24623,.truncation 3⟩, ⟨29522,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21928,.truncation 4⟩, ⟨26525,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32130,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24356,.truncation 3⟩, ⟨24357,.neighbor⟩, ⟨24360,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24363,.truncation 3⟩, ⟨24623,.neighbor⟩, ⟨29132,.truncation 1⟩, ⟨29522,.neighbor⟩, ⟨29838,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21913,.truncation 4⟩, ⟨26525,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24354,.truncation 3⟩, ⟨24355,.neighbor⟩, ⟨24356,.truncation 3⟩, ⟨24359,.neighbor⟩, ⟨24360,.truncation 3⟩, ⟨24623,.neighbor⟩, ⟨29132,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21899,.truncation 4⟩, ⟨26525,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33730,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24314,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24317,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24623,.neighbor⟩, ⟨29132,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1008

private def plans : List Plan := [⟨Stage1007.overrides,Stage1007.pieces⟩, ⟨Stage1008.overrides,Stage1008.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1008 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2607 (ordinaryHeadBands% 2607,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1006 Rebate800OrdinaryScanReads1004To1006.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1006<headSlot k) (high : headSlot k≤1008) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1007 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1008 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1007=2607 by decide +kernel] at lower
  rw [show firstHeadScore 1008=2608 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2607≤k := lower.trans starts
  have beforeEnd : k<2616 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1006 1008
    Rebate800OrdinaryScanReads1004To1006.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1006To1008

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1008To1010

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1009

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21942,.truncation 4⟩, ⟨27229,.truncation 2⟩, ⟨31329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24620,.truncation 3⟩, ⟨29520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21928,.truncation 4⟩, ⟨26522,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24354,.truncation 3⟩, ⟨24355,.neighbor⟩, ⟨24356,.truncation 3⟩, ⟨24359,.neighbor⟩, ⟨24360,.truncation 3⟩, ⟨24620,.neighbor⟩, ⟨29130,.truncation 1⟩, ⟨29520,.neighbor⟩, ⟨29837,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21914,.truncation 4⟩, ⟨26522,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24353,.truncation 3⟩, ⟨24620,.neighbor⟩, ⟨29130,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21900,.truncation 4⟩, ⟨26522,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24308,.truncation 3⟩, ⟨24309,.neighbor⟩, ⟨24313,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24316,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24620,.neighbor⟩, ⟨29130,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1009

namespace Stage1010

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21933,.truncation 4⟩, ⟨27226,.truncation 2⟩, ⟨31328,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24616,.truncation 3⟩, ⟨29518,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21918,.truncation 4⟩, ⟨26519,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32128,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24353,.truncation 3⟩, ⟨24616,.neighbor⟩, ⟨29128,.truncation 1⟩, ⟨29518,.neighbor⟩, ⟨29836,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21903,.truncation 4⟩, ⟨26519,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32928,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24347,.truncation 3⟩, ⟨24350,.neighbor⟩, ⟨24352,.truncation 3⟩, ⟨24616,.neighbor⟩, ⟨29128,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21889,.truncation 4⟩, ⟨26519,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33728,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24302,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24305,.neighbor⟩, ⟨24308,.truncation 3⟩, ⟨24616,.neighbor⟩, ⟨29128,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1010

private def plans : List Plan := [⟨Stage1009.overrides,Stage1009.pieces⟩, ⟨Stage1010.overrides,Stage1010.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1010 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2609 (ordinaryHeadBands% 2609,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1008 Rebate800OrdinaryScanReads1006To1008.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1008<headSlot k) (high : headSlot k≤1010) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1009 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1010 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1009=2609 by decide +kernel] at lower
  rw [show firstHeadScore 1010=2610 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2609≤k := lower.trans starts
  have beforeEnd : k<2618 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1008 1010
    Rebate800OrdinaryScanReads1006To1008.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1008To1010

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1010To1012

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1011

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21941,.truncation 4⟩, ⟨27224,.truncation 2⟩, ⟨31327,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24613,.truncation 3⟩, ⟨29516,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21929,.truncation 4⟩, ⟨26516,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32127,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24347,.truncation 3⟩, ⟨24350,.neighbor⟩, ⟨24352,.truncation 3⟩, ⟨24613,.neighbor⟩, ⟨29126,.truncation 1⟩, ⟨29516,.neighbor⟩, ⟨29834,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21916,.truncation 4⟩, ⟨26516,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32927,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24347,.truncation 3⟩, ⟨24350,.neighbor⟩, ⟨24351,.truncation 3⟩, ⟨24613,.neighbor⟩, ⟨29126,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21904,.truncation 4⟩, ⟨26516,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33727,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24302,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24305,.neighbor⟩, ⟨24306,.truncation 3⟩, ⟨24307,.neighbor⟩, ⟨24308,.truncation 3⟩, ⟨24613,.neighbor⟩, ⟨29126,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1011

namespace Stage1012

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21920,.truncation 4⟩, ⟨27222,.truncation 2⟩, ⟨31326,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24610,.truncation 3⟩, ⟨29514,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21904,.truncation 4⟩, ⟨26513,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32126,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24347,.truncation 3⟩, ⟨24350,.neighbor⟩, ⟨24351,.truncation 3⟩, ⟨24610,.neighbor⟩, ⟨29124,.truncation 1⟩, ⟨29514,.neighbor⟩, ⟨29833,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21889,.truncation 4⟩, ⟨26513,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24341,.truncation 3⟩, ⟨24342,.neighbor⟩, ⟨24344,.truncation 3⟩, ⟨24345,.neighbor⟩, ⟨24346,.truncation 3⟩, ⟨24610,.neighbor⟩, ⟨29124,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21874,.truncation 4⟩, ⟨26513,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33726,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24298,.truncation 3⟩, ⟨24299,.neighbor⟩, ⟨24300,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24610,.neighbor⟩, ⟨29124,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1012

private def plans : List Plan := [⟨Stage1011.overrides,Stage1011.pieces⟩, ⟨Stage1012.overrides,Stage1012.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1012 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2611 (ordinaryHeadBands% 2611,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1010 Rebate800OrdinaryScanReads1008To1010.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1010<headSlot k) (high : headSlot k≤1012) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1011 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1012 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1011=2611 by decide +kernel] at lower
  rw [show firstHeadScore 1012=2612 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2611≤k := lower.trans starts
  have beforeEnd : k<2620 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1010 1012
    Rebate800OrdinaryScanReads1008To1010.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1010To1012

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1012To1014

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1013

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21928,.truncation 4⟩, ⟨27219,.truncation 2⟩, ⟨31325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24606,.truncation 3⟩, ⟨29512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21915,.truncation 4⟩, ⟨26510,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24341,.truncation 3⟩, ⟨24342,.neighbor⟩, ⟨24344,.truncation 3⟩, ⟨24345,.neighbor⟩, ⟨24346,.truncation 3⟩, ⟨24606,.neighbor⟩, ⟨29122,.truncation 1⟩, ⟨29512,.neighbor⟩, ⟨29832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21902,.truncation 4⟩, ⟨26510,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24333,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24340,.truncation 3⟩, ⟨24606,.neighbor⟩, ⟨29122,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21889,.truncation 4⟩, ⟨26510,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24298,.truncation 3⟩, ⟨24299,.neighbor⟩, ⟨24300,.truncation 3⟩, ⟨24606,.neighbor⟩, ⟨29122,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1013

namespace Stage1014

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21918,.truncation 4⟩, ⟨27217,.truncation 2⟩, ⟨31324,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24603,.truncation 3⟩, ⟨29510,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21904,.truncation 4⟩, ⟨26507,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32124,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24333,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24340,.truncation 3⟩, ⟨24603,.neighbor⟩, ⟨29120,.truncation 1⟩, ⟨29510,.neighbor⟩, ⟨29830,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21890,.truncation 4⟩, ⟨26507,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32924,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24603,.neighbor⟩, ⟨29120,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21876,.truncation 4⟩, ⟨26507,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33724,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24297,.truncation 3⟩, ⟨24603,.neighbor⟩, ⟨29120,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1014

private def plans : List Plan := [⟨Stage1013.overrides,Stage1013.pieces⟩, ⟨Stage1014.overrides,Stage1014.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1014 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2613 (ordinaryHeadBands% 2613,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1012 Rebate800OrdinaryScanReads1010To1012.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1012<headSlot k) (high : headSlot k≤1014) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1013 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1014 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1013=2613 by decide +kernel] at lower
  rw [show firstHeadScore 1014=2614 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2613≤k := lower.trans starts
  have beforeEnd : k<2622 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1012 1014
    Rebate800OrdinaryScanReads1010To1012.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1012To1014

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1014To1016

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1015

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21914,.truncation 4⟩, ⟨27215,.truncation 2⟩, ⟨31323,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24600,.truncation 3⟩, ⟨29508,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21899,.truncation 4⟩, ⟨26504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32123,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24600,.neighbor⟩, ⟨29118,.truncation 1⟩, ⟨29508,.neighbor⟩, ⟨29829,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21885,.truncation 4⟩, ⟨26504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32923,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24600,.neighbor⟩, ⟨29118,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21871,.truncation 4⟩, ⟨26504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33723,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24293,.truncation 3⟩, ⟨24294,.neighbor⟩, ⟨24297,.truncation 3⟩, ⟨24600,.neighbor⟩, ⟨29118,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1015

namespace Stage1016

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21896,.truncation 4⟩, ⟨27212,.truncation 2⟩, ⟨31322,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24596,.truncation 3⟩, ⟨29506,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21879,.truncation 4⟩, ⟨26501,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32122,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24596,.neighbor⟩, ⟨29116,.truncation 1⟩, ⟨29506,.neighbor⟩, ⟨29828,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21863,.truncation 4⟩, ⟨26501,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24332,.truncation 3⟩, ⟨24334,.neighbor⟩, ⟨24335,.truncation 3⟩, ⟨24596,.neighbor⟩, ⟨29116,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21846,.truncation 4⟩, ⟨26501,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33722,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24293,.truncation 3⟩, ⟨24596,.neighbor⟩, ⟨29116,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1016

private def plans : List Plan := [⟨Stage1015.overrides,Stage1015.pieces⟩, ⟨Stage1016.overrides,Stage1016.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1016 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2615 (ordinaryHeadBands% 2615,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1014 Rebate800OrdinaryScanReads1012To1014.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1014<headSlot k) (high : headSlot k≤1016) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1015 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1016 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1015=2615 by decide +kernel] at lower
  rw [show firstHeadScore 1016=2616 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2615≤k := lower.trans starts
  have beforeEnd : k<2624 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1014 1016
    Rebate800OrdinaryScanReads1012To1014.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1014To1016

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1016To1018

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1017

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21910,.truncation 4⟩, ⟨27210,.truncation 2⟩, ⟨31321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24593,.truncation 3⟩, ⟨29504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21897,.truncation 4⟩, ⟨26498,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24332,.truncation 3⟩, ⟨24593,.neighbor⟩, ⟨29114,.truncation 1⟩, ⟨29504,.neighbor⟩, ⟨29826,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21883,.truncation 4⟩, ⟨26498,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24328,.truncation 3⟩, ⟨24329,.neighbor⟩, ⟨24331,.truncation 3⟩, ⟨24593,.neighbor⟩, ⟨29114,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21871,.truncation 4⟩, ⟨26498,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24288,.truncation 3⟩, ⟨24289,.neighbor⟩, ⟨24290,.truncation 3⟩, ⟨24292,.neighbor⟩, ⟨24293,.truncation 3⟩, ⟨24593,.neighbor⟩, ⟨29114,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1017

namespace Stage1018

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21906,.truncation 4⟩, ⟨27208,.truncation 2⟩, ⟨31320,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24590,.truncation 3⟩, ⟨29502,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21892,.truncation 4⟩, ⟨26495,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32120,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24328,.truncation 3⟩, ⟨24329,.neighbor⟩, ⟨24331,.truncation 3⟩, ⟨24590,.neighbor⟩, ⟨29112,.truncation 1⟩, ⟨29502,.neighbor⟩, ⟨29825,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21879,.truncation 4⟩, ⟨26495,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32920,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24324,.truncation 3⟩, ⟨24325,.neighbor⟩, ⟨24326,.truncation 3⟩, ⟨24327,.neighbor⟩, ⟨24328,.truncation 3⟩, ⟨24590,.neighbor⟩, ⟨29112,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21866,.truncation 4⟩, ⟨26495,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33720,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24285,.truncation 3⟩, ⟨24289,.neighbor⟩, ⟨24290,.truncation 3⟩, ⟨24590,.neighbor⟩, ⟨29112,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1018

private def plans : List Plan := [⟨Stage1017.overrides,Stage1017.pieces⟩, ⟨Stage1018.overrides,Stage1018.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1018 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2617 (ordinaryHeadBands% 2617,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1016 Rebate800OrdinaryScanReads1014To1016.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1016<headSlot k) (high : headSlot k≤1018) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1017 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1018 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1017=2617 by decide +kernel] at lower
  rw [show firstHeadScore 1018=2618 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2617≤k := lower.trans starts
  have beforeEnd : k<2626 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1016 1018
    Rebate800OrdinaryScanReads1014To1016.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1016To1018

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1018To1020

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1019

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21895,.truncation 4⟩, ⟨27205,.truncation 2⟩, ⟨31319,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24587,.truncation 3⟩, ⟨29500,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21880,.truncation 4⟩, ⟨26492,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32119,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24324,.truncation 3⟩, ⟨24325,.neighbor⟩, ⟨24326,.truncation 3⟩, ⟨24327,.neighbor⟩, ⟨24328,.truncation 3⟩, ⟨24587,.neighbor⟩, ⟨29110,.truncation 1⟩, ⟨29500,.neighbor⟩, ⟨29824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21865,.truncation 4⟩, ⟨26492,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32919,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24320,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨24324,.truncation 3⟩, ⟨24587,.neighbor⟩, ⟨29110,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21851,.truncation 4⟩, ⟨26492,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33719,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24282,.truncation 3⟩, ⟨24283,.neighbor⟩, ⟨24285,.truncation 3⟩, ⟨24587,.neighbor⟩, ⟨29110,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1019

namespace Stage1020

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21895,.truncation 4⟩, ⟨27203,.truncation 2⟩, ⟨31318,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24583,.truncation 3⟩, ⟨29498,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21881,.truncation 4⟩, ⟨26489,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32118,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24320,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨24324,.truncation 3⟩, ⟨24583,.neighbor⟩, ⟨29108,.truncation 1⟩, ⟨29498,.neighbor⟩, ⟨29822,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21867,.truncation 4⟩, ⟨26489,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24320,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨24323,.truncation 3⟩, ⟨24583,.neighbor⟩, ⟨29108,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21854,.truncation 4⟩, ⟨26489,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33718,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24279,.truncation 3⟩, ⟨24583,.neighbor⟩, ⟨29108,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1020

private def plans : List Plan := [⟨Stage1019.overrides,Stage1019.pieces⟩, ⟨Stage1020.overrides,Stage1020.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1020 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2619 (ordinaryHeadBands% 2619,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1018 Rebate800OrdinaryScanReads1016To1018.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1018<headSlot k) (high : headSlot k≤1020) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1019 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1020 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1019=2619 by decide +kernel] at lower
  rw [show firstHeadScore 1020=2620 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2619≤k := lower.trans starts
  have beforeEnd : k<2628 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1018 1020
    Rebate800OrdinaryScanReads1016To1018.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1018To1020

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1020To1022

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1021

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21887,.truncation 4⟩, ⟨27201,.truncation 2⟩, ⟨31317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24580,.truncation 3⟩, ⟨29496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21872,.truncation 4⟩, ⟨26486,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24320,.truncation 3⟩, ⟨24321,.neighbor⟩, ⟨24323,.truncation 3⟩, ⟨24580,.neighbor⟩, ⟨29106,.truncation 1⟩, ⟨29496,.neighbor⟩, ⟨29821,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21858,.truncation 4⟩, ⟨26486,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24314,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24317,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24580,.neighbor⟩, ⟨29106,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21844,.truncation 4⟩, ⟨26486,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24279,.truncation 3⟩, ⟨24580,.neighbor⟩, ⟨29106,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1021

namespace Stage1022

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21888,.truncation 4⟩, ⟨27198,.truncation 2⟩, ⟨31316,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24577,.truncation 3⟩, ⟨29494,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21875,.truncation 4⟩, ⟨26483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32116,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24314,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24317,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24577,.neighbor⟩, ⟨29104,.truncation 1⟩, ⟨29494,.neighbor⟩, ⟨29820,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21862,.truncation 4⟩, ⟨26483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32916,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24314,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24316,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24577,.neighbor⟩, ⟨29104,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21849,.truncation 4⟩, ⟨26483,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33716,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24276,.truncation 3⟩, ⟨24577,.neighbor⟩, ⟨29104,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1022

private def plans : List Plan := [⟨Stage1021.overrides,Stage1021.pieces⟩, ⟨Stage1022.overrides,Stage1022.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1022 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2621 (ordinaryHeadBands% 2621,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1020 Rebate800OrdinaryScanReads1018To1020.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1020<headSlot k) (high : headSlot k≤1022) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1021 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1022 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1021=2621 by decide +kernel] at lower
  rw [show firstHeadScore 1022=2622 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2621≤k := lower.trans starts
  have beforeEnd : k<2630 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1020 1022
    Rebate800OrdinaryScanReads1018To1020.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1020To1022

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1022To1024

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1023

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21872,.truncation 4⟩, ⟨27196,.truncation 2⟩, ⟨31315,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24573,.truncation 3⟩, ⟨29492,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21857,.truncation 4⟩, ⟨26480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32115,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24314,.truncation 3⟩, ⟨24315,.neighbor⟩, ⟨24316,.truncation 3⟩, ⟨24318,.neighbor⟩, ⟨24319,.truncation 3⟩, ⟨24573,.neighbor⟩, ⟨29102,.truncation 1⟩, ⟨29492,.neighbor⟩, ⟨29818,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21841,.truncation 4⟩, ⟨26480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32915,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24308,.truncation 3⟩, ⟨24309,.neighbor⟩, ⟨24313,.truncation 3⟩, ⟨24573,.neighbor⟩, ⟨29102,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21827,.truncation 4⟩, ⟨26480,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33715,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24267,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨24272,.truncation 3⟩, ⟨24275,.neighbor⟩, ⟨24276,.truncation 3⟩, ⟨24573,.neighbor⟩, ⟨29102,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1023

namespace Stage1024

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21876,.truncation 4⟩, ⟨27194,.truncation 2⟩, ⟨31314,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24570,.truncation 3⟩, ⟨29490,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21862,.truncation 4⟩, ⟨26477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32114,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24308,.truncation 3⟩, ⟨24309,.neighbor⟩, ⟨24313,.truncation 3⟩, ⟨24570,.neighbor⟩, ⟨29100,.truncation 1⟩, ⟨29490,.neighbor⟩, ⟨29817,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21848,.truncation 4⟩, ⟨26477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24302,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24305,.neighbor⟩, ⟨24308,.truncation 3⟩, ⟨24570,.neighbor⟩, ⟨29100,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21835,.truncation 4⟩, ⟨26477,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33714,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24261,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24264,.truncation 3⟩, ⟨24265,.neighbor⟩, ⟨24267,.truncation 3⟩, ⟨24268,.neighbor⟩, ⟨24270,.truncation 3⟩, ⟨24570,.neighbor⟩, ⟨29100,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1024

private def plans : List Plan := [⟨Stage1023.overrides,Stage1023.pieces⟩, ⟨Stage1024.overrides,Stage1024.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1024 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2623 (ordinaryHeadBands% 2623,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1022 Rebate800OrdinaryScanReads1020To1022.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1022<headSlot k) (high : headSlot k≤1024) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1023 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1024 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1023=2623 by decide +kernel] at lower
  rw [show firstHeadScore 1024=2624 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2623≤k := lower.trans starts
  have beforeEnd : k<2632 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1022 1024
    Rebate800OrdinaryScanReads1020To1022.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1022To1024

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1024To1026

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1025

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21872,.truncation 4⟩, ⟨27191,.truncation 2⟩, ⟨31313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24567,.truncation 3⟩, ⟨29488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21858,.truncation 4⟩, ⟨26474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24302,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24305,.neighbor⟩, ⟨24308,.truncation 3⟩, ⟨24567,.neighbor⟩, ⟨29098,.truncation 1⟩, ⟨29488,.neighbor⟩, ⟨29816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21844,.truncation 4⟩, ⟨26474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24302,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24305,.neighbor⟩, ⟨24306,.truncation 3⟩, ⟨24307,.neighbor⟩, ⟨24308,.truncation 3⟩, ⟨24567,.neighbor⟩, ⟨29098,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21831,.truncation 4⟩, ⟨26474,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24261,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24264,.truncation 3⟩, ⟨24567,.neighbor⟩, ⟨29098,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1025

namespace Stage1026

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21864,.truncation 4⟩, ⟨27189,.truncation 2⟩, ⟨31312,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24563,.truncation 3⟩, ⟨29486,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21849,.truncation 4⟩, ⟨26471,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32112,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24302,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24305,.neighbor⟩, ⟨24306,.truncation 3⟩, ⟨24307,.neighbor⟩, ⟨24308,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨29096,.truncation 1⟩, ⟨29486,.neighbor⟩, ⟨29815,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21835,.truncation 4⟩, ⟨26471,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32912,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24300,.truncation 3⟩, ⟨24303,.neighbor⟩, ⟨24304,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨29096,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21821,.truncation 4⟩, ⟨26471,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33712,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24255,.truncation 3⟩, ⟨24256,.neighbor⟩, ⟨24260,.truncation 3⟩, ⟨24262,.neighbor⟩, ⟨24263,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨29096,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1026

private def plans : List Plan := [⟨Stage1025.overrides,Stage1025.pieces⟩, ⟨Stage1026.overrides,Stage1026.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1026 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2625 (ordinaryHeadBands% 2625,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1024 Rebate800OrdinaryScanReads1022To1024.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1024<headSlot k) (high : headSlot k≤1026) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1025 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1026 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1025=2625 by decide +kernel] at lower
  rw [show firstHeadScore 1026=2626 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2625≤k := lower.trans starts
  have beforeEnd : k<2634 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1024 1026
    Rebate800OrdinaryScanReads1022To1024.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1024To1026

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1026To1028

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1027

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21869,.truncation 4⟩, ⟨27187,.truncation 2⟩, ⟨31311,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24560,.truncation 3⟩, ⟨29484,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21857,.truncation 4⟩, ⟨26468,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32111,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24298,.truncation 3⟩, ⟨24299,.neighbor⟩, ⟨24300,.truncation 3⟩, ⟨24560,.neighbor⟩, ⟨29094,.truncation 1⟩, ⟨29484,.neighbor⟩, ⟨29813,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21844,.truncation 4⟩, ⟨26468,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32911,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24298,.truncation 3⟩, ⟨24299,.neighbor⟩, ⟨24300,.truncation 3⟩, ⟨24560,.neighbor⟩, ⟨29094,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21831,.truncation 4⟩, ⟨26468,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33711,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24252,.truncation 3⟩, ⟨24254,.neighbor⟩, ⟨24255,.truncation 3⟩, ⟨24256,.neighbor⟩, ⟨24258,.truncation 3⟩, ⟨24560,.neighbor⟩, ⟨29094,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1027

namespace Stage1028

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21854,.truncation 4⟩, ⟨27184,.truncation 2⟩, ⟨31310,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24557,.truncation 3⟩, ⟨29482,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21840,.truncation 4⟩, ⟨26465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32110,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24298,.truncation 3⟩, ⟨24299,.neighbor⟩, ⟨24300,.truncation 3⟩, ⟨24557,.neighbor⟩, ⟨29092,.truncation 1⟩, ⟨29482,.neighbor⟩, ⟨29812,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21825,.truncation 4⟩, ⟨26465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24297,.truncation 3⟩, ⟨24557,.neighbor⟩, ⟨29092,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21811,.truncation 4⟩, ⟨26465,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33710,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24250,.truncation 3⟩, ⟨24557,.neighbor⟩, ⟨29092,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1028

private def plans : List Plan := [⟨Stage1027.overrides,Stage1027.pieces⟩, ⟨Stage1028.overrides,Stage1028.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1028 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2627 (ordinaryHeadBands% 2627,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1026 Rebate800OrdinaryScanReads1024To1026.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1026<headSlot k) (high : headSlot k≤1028) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1027 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1028 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1027=2627 by decide +kernel] at lower
  rw [show firstHeadScore 1028=2628 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2627≤k := lower.trans starts
  have beforeEnd : k<2636 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1026 1028
    Rebate800OrdinaryScanReads1024To1026.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1026To1028

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1028To1030

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1029

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21848,.truncation 4⟩, ⟨27182,.truncation 2⟩, ⟨31309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24553,.truncation 3⟩, ⟨29480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21833,.truncation 4⟩, ⟨26462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24297,.truncation 3⟩, ⟨24553,.neighbor⟩, ⟨29090,.truncation 1⟩, ⟨29480,.neighbor⟩, ⟨29811,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21818,.truncation 4⟩, ⟨26462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24293,.truncation 3⟩, ⟨24294,.neighbor⟩, ⟨24297,.truncation 3⟩, ⟨24553,.neighbor⟩, ⟨29090,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21803,.truncation 4⟩, ⟨26462,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24248,.truncation 3⟩, ⟨24553,.neighbor⟩, ⟨29090,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1029

namespace Stage1030

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21841,.truncation 4⟩, ⟨27180,.truncation 2⟩, ⟨31308,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24550,.truncation 3⟩, ⟨29478,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21825,.truncation 4⟩, ⟨26459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32108,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24297,.truncation 3⟩, ⟨24550,.neighbor⟩, ⟨29088,.truncation 1⟩, ⟨29478,.neighbor⟩, ⟨29809,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21810,.truncation 4⟩, ⟨26459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32908,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24293,.truncation 3⟩, ⟨24550,.neighbor⟩, ⟨29088,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21794,.truncation 4⟩, ⟨26459,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33708,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24248,.truncation 3⟩, ⟨24550,.neighbor⟩, ⟨29088,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1030

private def plans : List Plan := [⟨Stage1029.overrides,Stage1029.pieces⟩, ⟨Stage1030.overrides,Stage1030.pieces⟩]

def packed := Rebate800OrdinaryBoundary1030.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2629 (ordinaryHeadBands% 2629,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1028 Rebate800OrdinaryScanReads1026To1028.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1028<headSlot k) (high : headSlot k≤1030) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1029 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1030 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1029=2629 by decide +kernel] at lower
  rw [show firstHeadScore 1030=2630 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2629≤k := lower.trans starts
  have beforeEnd : k<2638 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1028 1030
    Rebate800OrdinaryScanReads1026To1028.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1028To1030

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch998To1030

theorem certified : Rebate800StageReads.CertifiedBlock 25000 998 1030 Rebate800OrdinaryBoundary998.packed Rebate800OrdinaryBoundary1030.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads998To1000.block).append Rebate800OrdinaryScanReads1000To1002.block).append Rebate800OrdinaryScanReads1002To1004.block).append Rebate800OrdinaryScanReads1004To1006.block).append Rebate800OrdinaryScanReads1006To1008.block).append Rebate800OrdinaryScanReads1008To1010.block).append Rebate800OrdinaryScanReads1010To1012.block).append Rebate800OrdinaryScanReads1012To1014.block).append Rebate800OrdinaryScanReads1014To1016.block).append Rebate800OrdinaryScanReads1016To1018.block).append Rebate800OrdinaryScanReads1018To1020.block).append Rebate800OrdinaryScanReads1020To1022.block).append Rebate800OrdinaryScanReads1022To1024.block).append Rebate800OrdinaryScanReads1024To1026.block).append Rebate800OrdinaryScanReads1026To1028.block).append Rebate800OrdinaryScanReads1028To1030.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch998To1030
