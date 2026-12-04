import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary902
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary934

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads902To904

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage903

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22410,.truncation 4⟩, ⟨27475,.truncation 2⟩, ⟨31435,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24972,.truncation 3⟩, ⟨29732,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22399,.truncation 4⟩, ⟨26838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32235,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24682,.truncation 3⟩, ⟨24972,.neighbor⟩, ⟨29340,.truncation 1⟩, ⟨29732,.neighbor⟩, ⟨29978,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22387,.truncation 4⟩, ⟨26838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33035,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24678,.truncation 3⟩, ⟨24679,.neighbor⟩, ⟨24680,.truncation 3⟩, ⟨24681,.neighbor⟩, ⟨24682,.truncation 3⟩, ⟨24972,.neighbor⟩, ⟨29340,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22375,.truncation 4⟩, ⟨26838,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33835,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24650,.truncation 3⟩, ⟨24651,.neighbor⟩, ⟨24653,.truncation 3⟩, ⟨24972,.neighbor⟩, ⟨29340,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage903

namespace Stage904

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22406,.truncation 4⟩, ⟨27473,.truncation 2⟩, ⟨31434,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24969,.truncation 3⟩, ⟨29730,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22395,.truncation 4⟩, ⟨26835,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32234,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24677,.truncation 3⟩, ⟨24679,.neighbor⟩, ⟨24680,.truncation 3⟩, ⟨24681,.neighbor⟩, ⟨24682,.truncation 3⟩, ⟨24969,.neighbor⟩, ⟨29338,.truncation 1⟩, ⟨29730,.neighbor⟩, ⟨29976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22383,.truncation 4⟩, ⟨26835,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33034,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24677,.truncation 3⟩, ⟨24679,.neighbor⟩, ⟨24680,.truncation 3⟩, ⟨24969,.neighbor⟩, ⟨29338,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22372,.truncation 4⟩, ⟨26835,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33834,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24642,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨24646,.truncation 3⟩, ⟨24648,.neighbor⟩, ⟨24650,.truncation 3⟩, ⟨24969,.neighbor⟩, ⟨29338,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage904

private def plans : List Plan := [⟨Stage903.overrides,Stage903.pieces⟩, ⟨Stage904.overrides,Stage904.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 904 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2503 (ordinaryHeadBands% 2503,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 902 Rebate800OrdinaryBoundary902.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 902<headSlot k) (high : headSlot k≤904) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 903 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 904 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 903=2503 by decide +kernel] at lower
  rw [show firstHeadScore 904=2504 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2503≤k := lower.trans starts
  have beforeEnd : k<2512 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 902 904
    Rebate800OrdinaryBoundary902.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads902To904

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads904To906

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage905

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22392,.truncation 4⟩, ⟨27471,.truncation 2⟩, ⟨31433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24966,.truncation 3⟩, ⟨29728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22379,.truncation 4⟩, ⟨26832,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24677,.truncation 3⟩, ⟨24966,.neighbor⟩, ⟨29336,.truncation 1⟩, ⟨29728,.neighbor⟩, ⟨29975,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22365,.truncation 4⟩, ⟨26832,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24671,.truncation 3⟩, ⟨24672,.neighbor⟩, ⟨24673,.truncation 3⟩, ⟨24674,.neighbor⟩, ⟨24676,.truncation 3⟩, ⟨24966,.neighbor⟩, ⟨29336,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22351,.truncation 4⟩, ⟨26832,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24640,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨24646,.truncation 3⟩, ⟨24648,.neighbor⟩, ⟨24649,.truncation 3⟩, ⟨24966,.neighbor⟩, ⟨29336,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage905

namespace Stage906

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22400,.truncation 4⟩, ⟨27468,.truncation 2⟩, ⟨31432,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24962,.truncation 3⟩, ⟨29726,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22389,.truncation 4⟩, ⟨26829,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32232,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24671,.truncation 3⟩, ⟨24675,.neighbor⟩, ⟨24676,.truncation 3⟩, ⟨24962,.neighbor⟩, ⟨29334,.truncation 1⟩, ⟨29726,.neighbor⟩, ⟨29974,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22378,.truncation 4⟩, ⟨26829,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33032,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24670,.truncation 3⟩, ⟨24962,.neighbor⟩, ⟨29334,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22366,.truncation 4⟩, ⟨26829,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33832,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24635,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨24638,.truncation 3⟩, ⟨24962,.neighbor⟩, ⟨29334,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage906

private def plans : List Plan := [⟨Stage905.overrides,Stage905.pieces⟩, ⟨Stage906.overrides,Stage906.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 906 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2505 (ordinaryHeadBands% 2505,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 904 Rebate800OrdinaryScanReads902To904.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 904<headSlot k) (high : headSlot k≤906) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 905 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 906 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 905=2505 by decide +kernel] at lower
  rw [show firstHeadScore 906=2506 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2505≤k := lower.trans starts
  have beforeEnd : k<2514 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 904 906
    Rebate800OrdinaryScanReads902To904.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads904To906

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads906To908

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage907

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22388,.truncation 4⟩, ⟨27466,.truncation 2⟩, ⟨31431,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24959,.truncation 3⟩, ⟨29724,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22375,.truncation 4⟩, ⟨26826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32231,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24668,.truncation 3⟩, ⟨24669,.neighbor⟩, ⟨24670,.truncation 3⟩, ⟨24959,.neighbor⟩, ⟨29332,.truncation 1⟩, ⟨29724,.neighbor⟩, ⟨29972,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22363,.truncation 4⟩, ⟨26826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33031,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24668,.truncation 3⟩, ⟨24669,.neighbor⟩, ⟨24670,.truncation 3⟩, ⟨24959,.neighbor⟩, ⟨29332,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22350,.truncation 4⟩, ⟨26826,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33831,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24634,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨24638,.truncation 3⟩, ⟨24959,.neighbor⟩, ⟨29332,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage907

namespace Stage908

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22389,.truncation 4⟩, ⟨27464,.truncation 2⟩, ⟨31430,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24956,.truncation 3⟩, ⟨29722,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22377,.truncation 4⟩, ⟨26823,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32230,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24668,.truncation 3⟩, ⟨24669,.neighbor⟩, ⟨24670,.truncation 3⟩, ⟨24956,.neighbor⟩, ⟨29330,.truncation 1⟩, ⟨29722,.neighbor⟩, ⟨29971,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22366,.truncation 4⟩, ⟨26823,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33030,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24662,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨24668,.truncation 3⟩, ⟨24956,.neighbor⟩, ⟨29330,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22354,.truncation 4⟩, ⟨26823,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24631,.truncation 3⟩, ⟨24956,.neighbor⟩, ⟨29330,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage908

private def plans : List Plan := [⟨Stage907.overrides,Stage907.pieces⟩, ⟨Stage908.overrides,Stage908.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 908 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2507 (ordinaryHeadBands% 2507,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 906 Rebate800OrdinaryScanReads904To906.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 906<headSlot k) (high : headSlot k≤908) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 907 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 908 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 907=2507 by decide +kernel] at lower
  rw [show firstHeadScore 908=2508 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2507≤k := lower.trans starts
  have beforeEnd : k<2516 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 906 908
    Rebate800OrdinaryScanReads904To906.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads906To908

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads908To910

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage909

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22384,.truncation 4⟩, ⟨27461,.truncation 2⟩, ⟨31429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24952,.truncation 3⟩, ⟨29720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22371,.truncation 4⟩, ⟨26820,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24662,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨24667,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨29328,.truncation 1⟩, ⟨29720,.neighbor⟩, ⟨29970,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22359,.truncation 4⟩, ⟨26820,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24662,.truncation 3⟩, ⟨24664,.neighbor⟩, ⟨24666,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨29328,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22348,.truncation 4⟩, ⟨26820,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24628,.truncation 3⟩, ⟨24630,.neighbor⟩, ⟨24631,.truncation 3⟩, ⟨24952,.neighbor⟩, ⟨29328,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage909

namespace Stage910

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22378,.truncation 4⟩, ⟨27459,.truncation 2⟩, ⟨31428,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24949,.truncation 3⟩, ⟨29718,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22366,.truncation 4⟩, ⟨26817,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32228,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24658,.truncation 3⟩, ⟨24659,.neighbor⟩, ⟨24660,.truncation 3⟩, ⟨24661,.neighbor⟩, ⟨24662,.truncation 3⟩, ⟨24665,.neighbor⟩, ⟨24666,.truncation 3⟩, ⟨24949,.neighbor⟩, ⟨29326,.truncation 1⟩, ⟨29718,.neighbor⟩, ⟨29968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22354,.truncation 4⟩, ⟨26817,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33028,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24655,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨24658,.truncation 3⟩, ⟨24949,.neighbor⟩, ⟨29326,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22341,.truncation 4⟩, ⟨26817,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33828,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24628,.truncation 3⟩, ⟨24949,.neighbor⟩, ⟨29326,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage910

private def plans : List Plan := [⟨Stage909.overrides,Stage909.pieces⟩, ⟨Stage910.overrides,Stage910.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 910 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2509 (ordinaryHeadBands% 2509,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 908 Rebate800OrdinaryScanReads906To908.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 908<headSlot k) (high : headSlot k≤910) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 909 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 910 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 909=2509 by decide +kernel] at lower
  rw [show firstHeadScore 910=2510 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2509≤k := lower.trans starts
  have beforeEnd : k<2518 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 908 910
    Rebate800OrdinaryScanReads906To908.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads908To910

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads910To912

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage911

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22372,.truncation 4⟩, ⟨27457,.truncation 2⟩, ⟨31427,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24946,.truncation 3⟩, ⟨29716,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22359,.truncation 4⟩, ⟨26814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32227,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24655,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨24658,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨29324,.truncation 1⟩, ⟨29716,.neighbor⟩, ⟨29967,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22346,.truncation 4⟩, ⟨26814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33027,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24655,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨24658,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨29324,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22334,.truncation 4⟩, ⟨26814,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33827,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24623,.truncation 3⟩, ⟨24626,.neighbor⟩, ⟨24627,.truncation 3⟩, ⟨24946,.neighbor⟩, ⟨29324,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage911

namespace Stage912

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22366,.truncation 4⟩, ⟨27454,.truncation 2⟩, ⟨31426,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24942,.truncation 3⟩, ⟨29714,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22354,.truncation 4⟩, ⟨26811,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32226,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24655,.truncation 3⟩, ⟨24942,.neighbor⟩, ⟨29322,.truncation 1⟩, ⟨29714,.neighbor⟩, ⟨29966,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22341,.truncation 4⟩, ⟨26811,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33026,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24654,.truncation 3⟩, ⟨24942,.neighbor⟩, ⟨29322,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22328,.truncation 4⟩, ⟨26811,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24622,.truncation 3⟩, ⟨24942,.neighbor⟩, ⟨29322,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage912

private def plans : List Plan := [⟨Stage911.overrides,Stage911.pieces⟩, ⟨Stage912.overrides,Stage912.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 912 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2511 (ordinaryHeadBands% 2511,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 910 Rebate800OrdinaryScanReads908To910.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 910<headSlot k) (high : headSlot k≤912) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 911 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 912 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 911=2511 by decide +kernel] at lower
  rw [show firstHeadScore 912=2512 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2511≤k := lower.trans starts
  have beforeEnd : k<2520 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 910 912
    Rebate800OrdinaryScanReads908To910.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads910To912

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads912To914

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage913

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22366,.truncation 4⟩, ⟨27452,.truncation 2⟩, ⟨31425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24939,.truncation 3⟩, ⟨29712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22354,.truncation 4⟩, ⟨26808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24653,.truncation 3⟩, ⟨24939,.neighbor⟩, ⟨29320,.truncation 1⟩, ⟨29712,.neighbor⟩, ⟨29964,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22342,.truncation 4⟩, ⟨26808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24650,.truncation 3⟩, ⟨24651,.neighbor⟩, ⟨24653,.truncation 3⟩, ⟨24939,.neighbor⟩, ⟨29320,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22330,.truncation 4⟩, ⟨26808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24617,.truncation 3⟩, ⟨24619,.neighbor⟩, ⟨24620,.truncation 3⟩, ⟨24939,.neighbor⟩, ⟨29320,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage913

namespace Stage914

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22361,.truncation 4⟩, ⟨27450,.truncation 2⟩, ⟨31424,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24936,.truncation 3⟩, ⟨29710,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22348,.truncation 4⟩, ⟨26805,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32224,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24650,.truncation 3⟩, ⟨24651,.neighbor⟩, ⟨24653,.truncation 3⟩, ⟨24936,.neighbor⟩, ⟨29318,.truncation 1⟩, ⟨29710,.neighbor⟩, ⟨29963,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22336,.truncation 4⟩, ⟨26805,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33024,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24642,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨24646,.truncation 3⟩, ⟨24648,.neighbor⟩, ⟨24650,.truncation 3⟩, ⟨24936,.neighbor⟩, ⟨29318,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22324,.truncation 4⟩, ⟨26805,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33824,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24614,.truncation 3⟩, ⟨24619,.neighbor⟩, ⟨24620,.truncation 3⟩, ⟨24936,.neighbor⟩, ⟨29318,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage914

private def plans : List Plan := [⟨Stage913.overrides,Stage913.pieces⟩, ⟨Stage914.overrides,Stage914.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 914 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2513 (ordinaryHeadBands% 2513,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 912 Rebate800OrdinaryScanReads910To912.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 912<headSlot k) (high : headSlot k≤914) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 913 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 914 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 913=2513 by decide +kernel] at lower
  rw [show firstHeadScore 914=2514 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2513≤k := lower.trans starts
  have beforeEnd : k<2522 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 912 914
    Rebate800OrdinaryScanReads910To912.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads912To914

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads914To916

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage915

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22353,.truncation 4⟩, ⟨27447,.truncation 2⟩, ⟨31423,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24932,.truncation 3⟩, ⟨29708,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22340,.truncation 4⟩, ⟨26802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32223,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24642,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨24646,.truncation 3⟩, ⟨24648,.neighbor⟩, ⟨24650,.truncation 3⟩, ⟨24932,.neighbor⟩, ⟨29316,.truncation 1⟩, ⟨29708,.neighbor⟩, ⟨29962,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22327,.truncation 4⟩, ⟨26802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33023,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24642,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨24646,.truncation 3⟩, ⟨24648,.neighbor⟩, ⟨24649,.truncation 3⟩, ⟨24932,.neighbor⟩, ⟨29316,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22314,.truncation 4⟩, ⟨26802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33823,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24612,.truncation 3⟩, ⟨24613,.neighbor⟩, ⟨24614,.truncation 3⟩, ⟨24932,.neighbor⟩, ⟨29316,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage915

namespace Stage916

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22361,.truncation 4⟩, ⟨27445,.truncation 2⟩, ⟨31422,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24929,.truncation 3⟩, ⟨29706,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22350,.truncation 4⟩, ⟨26799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32222,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24640,.truncation 3⟩, ⟨24643,.neighbor⟩, ⟨24644,.truncation 3⟩, ⟨24929,.neighbor⟩, ⟨29314,.truncation 1⟩, ⟨29706,.neighbor⟩, ⟨29960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22340,.truncation 4⟩, ⟨26799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33022,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24635,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨24638,.truncation 3⟩, ⟨24929,.neighbor⟩, ⟨29314,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22330,.truncation 4⟩, ⟨26799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24609,.truncation 3⟩, ⟨24610,.neighbor⟩, ⟨24611,.truncation 3⟩, ⟨24929,.neighbor⟩, ⟨29314,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage916

private def plans : List Plan := [⟨Stage915.overrides,Stage915.pieces⟩, ⟨Stage916.overrides,Stage916.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 916 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2515 (ordinaryHeadBands% 2515,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 914 Rebate800OrdinaryScanReads912To914.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 914<headSlot k) (high : headSlot k≤916) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 915 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 916 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 915=2515 by decide +kernel] at lower
  rw [show firstHeadScore 916=2516 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2515≤k := lower.trans starts
  have beforeEnd : k<2524 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 914 916
    Rebate800OrdinaryScanReads912To914.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads914To916

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads916To918

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage917

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22344,.truncation 4⟩, ⟨27443,.truncation 2⟩, ⟨31421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24926,.truncation 3⟩, ⟨29704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22331,.truncation 4⟩, ⟨26796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24634,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨24638,.truncation 3⟩, ⟨24926,.neighbor⟩, ⟨29312,.truncation 1⟩, ⟨29704,.neighbor⟩, ⟨29959,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22318,.truncation 4⟩, ⟨26796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24634,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨24638,.truncation 3⟩, ⟨24926,.neighbor⟩, ⟨29312,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22305,.truncation 4⟩, ⟨26796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24606,.truncation 3⟩, ⟨24608,.neighbor⟩, ⟨24609,.truncation 3⟩, ⟨24926,.neighbor⟩, ⟨29312,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage917

namespace Stage918

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22342,.truncation 4⟩, ⟨27440,.truncation 2⟩, ⟨31420,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24922,.truncation 3⟩, ⟨29702,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22329,.truncation 4⟩, ⟨26793,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32220,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24634,.truncation 3⟩, ⟨24636,.neighbor⟩, ⟨24638,.truncation 3⟩, ⟨24922,.neighbor⟩, ⟨29310,.truncation 1⟩, ⟨29702,.neighbor⟩, ⟨29958,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22317,.truncation 4⟩, ⟨26793,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33020,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24631,.truncation 3⟩, ⟨24632,.neighbor⟩, ⟨24633,.truncation 3⟩, ⟨24922,.neighbor⟩, ⟨29310,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22304,.truncation 4⟩, ⟨26793,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33820,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24605,.truncation 3⟩, ⟨24922,.neighbor⟩, ⟨29310,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage918

private def plans : List Plan := [⟨Stage917.overrides,Stage917.pieces⟩, ⟨Stage918.overrides,Stage918.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 918 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2517 (ordinaryHeadBands% 2517,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 916 Rebate800OrdinaryScanReads914To916.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 916<headSlot k) (high : headSlot k≤918) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 917 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 918 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 917=2517 by decide +kernel] at lower
  rw [show firstHeadScore 918=2518 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2517≤k := lower.trans starts
  have beforeEnd : k<2526 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 916 918
    Rebate800OrdinaryScanReads914To916.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads916To918

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads918To920

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage919

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22333,.truncation 4⟩, ⟨27438,.truncation 2⟩, ⟨31419,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24919,.truncation 3⟩, ⟨29700,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22319,.truncation 4⟩, ⟨26790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32219,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24631,.truncation 3⟩, ⟨24919,.neighbor⟩, ⟨29308,.truncation 1⟩, ⟨29700,.neighbor⟩, ⟨29956,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22306,.truncation 4⟩, ⟨26790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33019,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24628,.truncation 3⟩, ⟨24629,.neighbor⟩, ⟨24631,.truncation 3⟩, ⟨24919,.neighbor⟩, ⟨29308,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22293,.truncation 4⟩, ⟨26790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33819,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24598,.truncation 3⟩, ⟨24600,.neighbor⟩, ⟨24604,.truncation 3⟩, ⟨24919,.neighbor⟩, ⟨29308,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage919

namespace Stage920

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22334,.truncation 4⟩, ⟨27436,.truncation 2⟩, ⟨31418,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24916,.truncation 3⟩, ⟨29698,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22322,.truncation 4⟩, ⟨26787,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32218,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24628,.truncation 3⟩, ⟨24630,.neighbor⟩, ⟨24631,.truncation 3⟩, ⟨24916,.neighbor⟩, ⟨29306,.truncation 1⟩, ⟨29698,.neighbor⟩, ⟨29955,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22310,.truncation 4⟩, ⟨26787,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33018,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24628,.truncation 3⟩, ⟨24916,.neighbor⟩, ⟨29306,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22298,.truncation 4⟩, ⟨26787,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24596,.truncation 3⟩, ⟨24597,.neighbor⟩, ⟨24598,.truncation 3⟩, ⟨24602,.neighbor⟩, ⟨24603,.truncation 3⟩, ⟨24916,.neighbor⟩, ⟨29306,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage920

private def plans : List Plan := [⟨Stage919.overrides,Stage919.pieces⟩, ⟨Stage920.overrides,Stage920.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 920 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2519 (ordinaryHeadBands% 2519,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 918 Rebate800OrdinaryScanReads916To918.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 918<headSlot k) (high : headSlot k≤920) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 919 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 920 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 919=2519 by decide +kernel] at lower
  rw [show firstHeadScore 920=2520 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2519≤k := lower.trans starts
  have beforeEnd : k<2528 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 918 920
    Rebate800OrdinaryScanReads916To918.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads918To920

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads920To922

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage921

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22329,.truncation 4⟩, ⟨27433,.truncation 2⟩, ⟨31417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24912,.truncation 3⟩, ⟨29696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22317,.truncation 4⟩, ⟨26784,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24628,.truncation 3⟩, ⟨24912,.neighbor⟩, ⟨29304,.truncation 1⟩, ⟨29696,.neighbor⟩, ⟨29954,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22305,.truncation 4⟩, ⟨26784,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24623,.truncation 3⟩, ⟨24625,.neighbor⟩, ⟨24627,.truncation 3⟩, ⟨24912,.neighbor⟩, ⟨29304,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22293,.truncation 4⟩, ⟨26784,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24592,.truncation 3⟩, ⟨24593,.neighbor⟩, ⟨24594,.truncation 3⟩, ⟨24912,.neighbor⟩, ⟨29304,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage921

namespace Stage922

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22317,.truncation 4⟩, ⟨27431,.truncation 2⟩, ⟨31416,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24909,.truncation 3⟩, ⟨29694,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22302,.truncation 4⟩, ⟨26781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32216,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24623,.truncation 3⟩, ⟨24626,.neighbor⟩, ⟨24627,.truncation 3⟩, ⟨24909,.neighbor⟩, ⟨29303,.truncation 1⟩, ⟨29694,.neighbor⟩, ⟨29952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22289,.truncation 4⟩, ⟨26781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33016,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24622,.truncation 3⟩, ⟨24909,.neighbor⟩, ⟨29303,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22275,.truncation 4⟩, ⟨26781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33816,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24589,.truncation 3⟩, ⟨24909,.neighbor⟩, ⟨29303,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage922

private def plans : List Plan := [⟨Stage921.overrides,Stage921.pieces⟩, ⟨Stage922.overrides,Stage922.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 922 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2521 (ordinaryHeadBands% 2521,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 920 Rebate800OrdinaryScanReads918To920.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 920<headSlot k) (high : headSlot k≤922) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 921 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 922 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 921=2521 by decide +kernel] at lower
  rw [show firstHeadScore 922=2522 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2521≤k := lower.trans starts
  have beforeEnd : k<2530 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 920 922
    Rebate800OrdinaryScanReads918To920.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads920To922

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads922To924

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage923

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22322,.truncation 4⟩, ⟨27429,.truncation 2⟩, ⟨31415,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24906,.truncation 3⟩, ⟨29692,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22310,.truncation 4⟩, ⟨26779,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32215,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24622,.truncation 3⟩, ⟨24906,.neighbor⟩, ⟨29301,.truncation 1⟩, ⟨29692,.neighbor⟩, ⟨29951,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22298,.truncation 4⟩, ⟨26779,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33015,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24618,.truncation 3⟩, ⟨24619,.neighbor⟩, ⟨24620,.truncation 3⟩, ⟨24906,.neighbor⟩, ⟨29301,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22286,.truncation 4⟩, ⟨26779,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33815,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24588,.truncation 3⟩, ⟨24906,.neighbor⟩, ⟨29301,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage923

namespace Stage924

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22320,.truncation 4⟩, ⟨27426,.truncation 2⟩, ⟨31414,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24902,.truncation 3⟩, ⟨29690,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22308,.truncation 4⟩, ⟨26776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32214,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24617,.truncation 3⟩, ⟨24619,.neighbor⟩, ⟨24620,.truncation 3⟩, ⟨24902,.neighbor⟩, ⟨29298,.truncation 1⟩, ⟨29690,.neighbor⟩, ⟨29950,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22296,.truncation 4⟩, ⟨26776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33014,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24614,.truncation 3⟩, ⟨24619,.neighbor⟩, ⟨24620,.truncation 3⟩, ⟨24902,.neighbor⟩, ⟨29298,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22284,.truncation 4⟩, ⟨26776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24583,.truncation 3⟩, ⟨24902,.neighbor⟩, ⟨29298,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage924

private def plans : List Plan := [⟨Stage923.overrides,Stage923.pieces⟩, ⟨Stage924.overrides,Stage924.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 924 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2523 (ordinaryHeadBands% 2523,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 922 Rebate800OrdinaryScanReads920To922.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 922<headSlot k) (high : headSlot k≤924) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 923 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 924 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 923=2523 by decide +kernel] at lower
  rw [show firstHeadScore 924=2524 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2523≤k := lower.trans starts
  have beforeEnd : k<2532 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 922 924
    Rebate800OrdinaryScanReads920To922.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads922To924

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads924To926

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage925

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22312,.truncation 4⟩, ⟨27424,.truncation 2⟩, ⟨31413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24899,.truncation 3⟩, ⟨29688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22300,.truncation 4⟩, ⟨26773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24614,.truncation 3⟩, ⟨24619,.neighbor⟩, ⟨24620,.truncation 3⟩, ⟨24899,.neighbor⟩, ⟨29297,.truncation 1⟩, ⟨29688,.neighbor⟩, ⟨29948,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22287,.truncation 4⟩, ⟨26773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24614,.truncation 3⟩, ⟨24899,.neighbor⟩, ⟨29297,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22275,.truncation 4⟩, ⟨26773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24580,.truncation 3⟩, ⟨24581,.neighbor⟩, ⟨24582,.truncation 3⟩, ⟨24899,.neighbor⟩, ⟨29297,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage925

namespace Stage926

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22309,.truncation 4⟩, ⟨27422,.truncation 2⟩, ⟨31412,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24896,.truncation 3⟩, ⟨29686,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22297,.truncation 4⟩, ⟨26770,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32212,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24612,.truncation 3⟩, ⟨24613,.neighbor⟩, ⟨24614,.truncation 3⟩, ⟨24896,.neighbor⟩, ⟨29295,.truncation 1⟩, ⟨29686,.neighbor⟩, ⟨29947,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22285,.truncation 4⟩, ⟨26770,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33012,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24612,.truncation 3⟩, ⟨24896,.neighbor⟩, ⟨29295,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22273,.truncation 4⟩, ⟨26770,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33812,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24575,.truncation 3⟩, ⟨24576,.neighbor⟩, ⟨24577,.truncation 3⟩, ⟨24896,.neighbor⟩, ⟨29295,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage926

private def plans : List Plan := [⟨Stage925.overrides,Stage925.pieces⟩, ⟨Stage926.overrides,Stage926.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 926 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2525 (ordinaryHeadBands% 2525,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 924 Rebate800OrdinaryScanReads922To924.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 924<headSlot k) (high : headSlot k≤926) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 925 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 926 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 925=2525 by decide +kernel] at lower
  rw [show firstHeadScore 926=2526 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2525≤k := lower.trans starts
  have beforeEnd : k<2534 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 924 926
    Rebate800OrdinaryScanReads922To924.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads924To926

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads926To928

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage927

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22303,.truncation 4⟩, ⟨27419,.truncation 2⟩, ⟨31411,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24892,.truncation 3⟩, ⟨29684,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22290,.truncation 4⟩, ⟨26767,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32211,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24611,.truncation 3⟩, ⟨24892,.neighbor⟩, ⟨29293,.truncation 1⟩, ⟨29684,.neighbor⟩, ⟨29946,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22277,.truncation 4⟩, ⟨26767,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33011,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24609,.truncation 3⟩, ⟨24892,.neighbor⟩, ⟨29293,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22265,.truncation 4⟩, ⟨26767,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33811,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24572,.truncation 3⟩, ⟨24573,.neighbor⟩, ⟨24575,.truncation 3⟩, ⟨24892,.neighbor⟩, ⟨29293,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage927

namespace Stage928

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22302,.truncation 4⟩, ⟨27417,.truncation 2⟩, ⟨31410,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24889,.truncation 3⟩, ⟨29682,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22290,.truncation 4⟩, ⟨26764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32210,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24606,.truncation 3⟩, ⟨24608,.neighbor⟩, ⟨24609,.truncation 3⟩, ⟨24889,.neighbor⟩, ⟨29290,.truncation 1⟩, ⟨29682,.neighbor⟩, ⟨29944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22279,.truncation 4⟩, ⟨26764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33010,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24606,.truncation 3⟩, ⟨24889,.neighbor⟩, ⟨29290,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22267,.truncation 4⟩, ⟨26764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24570,.truncation 3⟩, ⟨24889,.neighbor⟩, ⟨29290,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage928

private def plans : List Plan := [⟨Stage927.overrides,Stage927.pieces⟩, ⟨Stage928.overrides,Stage928.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 928 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2527 (ordinaryHeadBands% 2527,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 926 Rebate800OrdinaryScanReads924To926.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 926<headSlot k) (high : headSlot k≤928) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 927 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 928 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 927=2527 by decide +kernel] at lower
  rw [show firstHeadScore 928=2528 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2527≤k := lower.trans starts
  have beforeEnd : k<2536 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 926 928
    Rebate800OrdinaryScanReads924To926.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads926To928

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads928To930

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage929

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22291,.truncation 4⟩, ⟨27415,.truncation 2⟩, ⟨31409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24886,.truncation 3⟩, ⟨29680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22278,.truncation 4⟩, ⟨26761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24605,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨29289,.truncation 1⟩, ⟨29680,.neighbor⟩, ⟨29943,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22265,.truncation 4⟩, ⟨26761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24599,.truncation 3⟩, ⟨24600,.neighbor⟩, ⟨24604,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨29289,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22252,.truncation 4⟩, ⟨26761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24565,.truncation 3⟩, ⟨24568,.neighbor⟩, ⟨24569,.truncation 3⟩, ⟨24886,.neighbor⟩, ⟨29289,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage929

namespace Stage930

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22284,.truncation 4⟩, ⟨27412,.truncation 2⟩, ⟨31408,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24882,.truncation 3⟩, ⟨29678,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22270,.truncation 4⟩, ⟨26758,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32208,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24598,.truncation 3⟩, ⟨24600,.neighbor⟩, ⟨24604,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨29287,.truncation 1⟩, ⟨29678,.neighbor⟩, ⟨29942,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22256,.truncation 4⟩, ⟨26758,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33008,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24598,.truncation 3⟩, ⟨24602,.neighbor⟩, ⟨24603,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨29287,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22242,.truncation 4⟩, ⟨26758,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33808,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24562,.truncation 3⟩, ⟨24563,.neighbor⟩, ⟨24565,.truncation 3⟩, ⟨24882,.neighbor⟩, ⟨29287,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage930

private def plans : List Plan := [⟨Stage929.overrides,Stage929.pieces⟩, ⟨Stage930.overrides,Stage930.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 930 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2529 (ordinaryHeadBands% 2529,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 928 Rebate800OrdinaryScanReads926To928.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 928<headSlot k) (high : headSlot k≤930) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 929 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 930 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 929=2529 by decide +kernel] at lower
  rw [show firstHeadScore 930=2530 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2529≤k := lower.trans starts
  have beforeEnd : k<2538 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 928 930
    Rebate800OrdinaryScanReads926To928.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads928To930

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads930To932

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage931

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22291,.truncation 4⟩, ⟨27410,.truncation 2⟩, ⟨31407,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24879,.truncation 3⟩, ⟨29676,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22279,.truncation 4⟩, ⟨26755,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32207,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24598,.truncation 3⟩, ⟨24602,.neighbor⟩, ⟨24603,.truncation 3⟩, ⟨24879,.neighbor⟩, ⟨29285,.truncation 1⟩, ⟨29676,.neighbor⟩, ⟨29940,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22267,.truncation 4⟩, ⟨26755,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33007,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24596,.truncation 3⟩, ⟨24879,.neighbor⟩, ⟨29285,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22256,.truncation 4⟩, ⟨26755,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33807,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24562,.truncation 3⟩, ⟨24879,.neighbor⟩, ⟨29285,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage931

namespace Stage932

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22273,.truncation 4⟩, ⟨27408,.truncation 2⟩, ⟨31406,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24876,.truncation 3⟩, ⟨29674,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22259,.truncation 4⟩, ⟨26752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32206,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24596,.truncation 3⟩, ⟨24876,.neighbor⟩, ⟨29283,.truncation 1⟩, ⟨29674,.neighbor⟩, ⟨29939,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22245,.truncation 4⟩, ⟨26752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33006,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24591,.truncation 3⟩, ⟨24593,.neighbor⟩, ⟨24594,.truncation 3⟩, ⟨24876,.neighbor⟩, ⟨29283,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22231,.truncation 4⟩, ⟨26752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24555,.truncation 3⟩, ⟨24557,.neighbor⟩, ⟨24558,.truncation 3⟩, ⟨24559,.neighbor⟩, ⟨24560,.truncation 3⟩, ⟨24561,.neighbor⟩, ⟨24562,.truncation 3⟩, ⟨24876,.neighbor⟩, ⟨29283,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage932

private def plans : List Plan := [⟨Stage931.overrides,Stage931.pieces⟩, ⟨Stage932.overrides,Stage932.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 932 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2531 (ordinaryHeadBands% 2531,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 930 Rebate800OrdinaryScanReads928To930.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 930<headSlot k) (high : headSlot k≤932) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 931 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 932 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 931=2531 by decide +kernel] at lower
  rw [show firstHeadScore 932=2532 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2531≤k := lower.trans starts
  have beforeEnd : k<2540 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 930 932
    Rebate800OrdinaryScanReads928To930.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads930To932

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads932To934

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage933

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22272,.truncation 4⟩, ⟨27405,.truncation 2⟩, ⟨31405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24872,.truncation 3⟩, ⟨29672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22259,.truncation 4⟩, ⟨26749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24591,.truncation 3⟩, ⟨24872,.neighbor⟩, ⟨29281,.truncation 1⟩, ⟨29672,.neighbor⟩, ⟨29938,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22245,.truncation 4⟩, ⟨26749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24588,.truncation 3⟩, ⟨24872,.neighbor⟩, ⟨29281,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22232,.truncation 4⟩, ⟨26749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24547,.truncation 3⟩, ⟨24548,.neighbor⟩, ⟨24554,.truncation 3⟩, ⟨24872,.neighbor⟩, ⟨29281,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage933

namespace Stage934

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22283,.truncation 4⟩, ⟨27403,.truncation 2⟩, ⟨31404,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24869,.truncation 3⟩, ⟨29670,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22272,.truncation 4⟩, ⟨26746,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32204,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24588,.truncation 3⟩, ⟨24869,.neighbor⟩, ⟨29279,.truncation 1⟩, ⟨29670,.neighbor⟩, ⟨29936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22262,.truncation 4⟩, ⟨26746,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33004,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24585,.truncation 3⟩, ⟨24586,.neighbor⟩, ⟨24588,.truncation 3⟩, ⟨24869,.neighbor⟩, ⟨29279,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22251,.truncation 4⟩, ⟨26746,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33804,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24547,.truncation 3⟩, ⟨24548,.neighbor⟩, ⟨24549,.truncation 3⟩, ⟨24551,.neighbor⟩, ⟨24552,.truncation 3⟩, ⟨24553,.neighbor⟩, ⟨24554,.truncation 3⟩, ⟨24869,.neighbor⟩, ⟨29279,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage934

private def plans : List Plan := [⟨Stage933.overrides,Stage933.pieces⟩, ⟨Stage934.overrides,Stage934.pieces⟩]

def packed := Rebate800OrdinaryBoundary934.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2533 (ordinaryHeadBands% 2533,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 932 Rebate800OrdinaryScanReads930To932.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 932<headSlot k) (high : headSlot k≤934) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 933 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 934 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 933=2533 by decide +kernel] at lower
  rw [show firstHeadScore 934=2534 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2533≤k := lower.trans starts
  have beforeEnd : k<2542 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 932 934
    Rebate800OrdinaryScanReads930To932.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads932To934

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch902To934

theorem certified : Rebate800StageReads.CertifiedBlock 25000 902 934 Rebate800OrdinaryBoundary902.packed Rebate800OrdinaryBoundary934.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads902To904.block).append Rebate800OrdinaryScanReads904To906.block).append Rebate800OrdinaryScanReads906To908.block).append Rebate800OrdinaryScanReads908To910.block).append Rebate800OrdinaryScanReads910To912.block).append Rebate800OrdinaryScanReads912To914.block).append Rebate800OrdinaryScanReads914To916.block).append Rebate800OrdinaryScanReads916To918.block).append Rebate800OrdinaryScanReads918To920.block).append Rebate800OrdinaryScanReads920To922.block).append Rebate800OrdinaryScanReads922To924.block).append Rebate800OrdinaryScanReads924To926.block).append Rebate800OrdinaryScanReads926To928.block).append Rebate800OrdinaryScanReads928To930.block).append Rebate800OrdinaryScanReads930To932.block).append Rebate800OrdinaryScanReads932To934.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch902To934
