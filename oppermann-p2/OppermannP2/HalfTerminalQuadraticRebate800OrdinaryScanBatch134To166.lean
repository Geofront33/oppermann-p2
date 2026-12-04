import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary134
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary166

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads134To136

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage135

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25678,.truncation 4⟩, ⟨29205,.truncation 2⟩, ⟨32203,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27471,.truncation 3⟩, ⟨30940,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25666,.truncation 4⟩, ⟨29103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33003,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27381,.truncation 3⟩, ⟨27471,.neighbor⟩, ⟨30837,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25654,.truncation 4⟩, ⟨29103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33803,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27381,.truncation 3⟩, ⟨27471,.neighbor⟩, ⟨30837,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25641,.truncation 4⟩, ⟨29103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27381,.truncation 3⟩, ⟨27471,.neighbor⟩, ⟨30837,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage135

namespace Stage136

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25698,.truncation 4⟩, ⟨29203,.truncation 2⟩, ⟨32202,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27467,.truncation 3⟩, ⟨30939,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25691,.truncation 4⟩, ⟨29100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33002,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27381,.truncation 3⟩, ⟨27467,.neighbor⟩, ⟨30835,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25684,.truncation 4⟩, ⟨29100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27381,.truncation 3⟩, ⟨27467,.neighbor⟩, ⟨30835,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25677,.truncation 4⟩, ⟨29100,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27381,.truncation 3⟩, ⟨27467,.neighbor⟩, ⟨30835,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage136

private def plans : List Plan := [⟨Stage135.overrides,Stage135.pieces⟩, ⟨Stage136.overrides,Stage136.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 136 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1735 (ordinaryHeadBands% 1735,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 134 Rebate800OrdinaryBoundary134.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 134<headSlot k) (high : headSlot k≤136) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 135 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 136 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 135=1735 by decide +kernel] at lower
  rw [show firstHeadScore 136=1736 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1735≤k := lower.trans starts
  have beforeEnd : k<1744 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 134 136
    Rebate800OrdinaryBoundary134.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads134To136

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads136To138

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage137

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25718,.truncation 4⟩, ⟨29201,.truncation 2⟩, ⟨32201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27464,.truncation 3⟩, ⟨30937,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25716,.truncation 4⟩, ⟨29097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27372,.truncation 3⟩, ⟨27464,.neighbor⟩, ⟨30832,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25714,.truncation 4⟩, ⟨29097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27372,.truncation 3⟩, ⟨27464,.neighbor⟩, ⟨30832,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25711,.truncation 4⟩, ⟨29097,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27370,.truncation 3⟩, ⟨27464,.neighbor⟩, ⟨30832,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage137

namespace Stage138

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25524,.truncation 4⟩, ⟨29199,.truncation 2⟩, ⟨32200,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27461,.truncation 3⟩, ⟨30937,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25512,.truncation 4⟩, ⟨29094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33000,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27370,.truncation 3⟩, ⟨27371,.neighbor⟩, ⟨27372,.truncation 3⟩, ⟨27461,.neighbor⟩, ⟨30831,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25503,.truncation 4⟩, ⟨29094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33800,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27370,.truncation 3⟩, ⟨27371,.neighbor⟩, ⟨27372,.truncation 3⟩, ⟨27461,.neighbor⟩, ⟨30831,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25496,.truncation 4⟩, ⟨29094,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27370,.truncation 3⟩, ⟨27461,.neighbor⟩, ⟨30831,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage138

private def plans : List Plan := [⟨Stage137.overrides,Stage137.pieces⟩, ⟨Stage138.overrides,Stage138.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 138 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1737 (ordinaryHeadBands% 1737,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 136 Rebate800OrdinaryScanReads134To136.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 136<headSlot k) (high : headSlot k≤138) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 137 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 138 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 137=1737 by decide +kernel] at lower
  rw [show firstHeadScore 138=1738 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1737≤k := lower.trans starts
  have beforeEnd : k<1746 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 136 138
    Rebate800OrdinaryScanReads134To136.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads136To138

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads138To140

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage139

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25705,.truncation 4⟩, ⟨29196,.truncation 2⟩, ⟨29197,.quadratic (2484014209410522)⟩, ⟨32199,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27458,.truncation 3⟩, ⟨30935,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25702,.truncation 4⟩, ⟨29091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32999,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27361,.truncation 3⟩, ⟨27458,.neighbor⟩, ⟨30829,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25698,.truncation 4⟩, ⟨29091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33799,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27361,.truncation 3⟩, ⟨27458,.neighbor⟩, ⟨30829,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25695,.truncation 4⟩, ⟨29091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27361,.truncation 3⟩, ⟨27458,.neighbor⟩, ⟨30829,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage139

namespace Stage140

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25599,.truncation 4⟩, ⟨29194,.truncation 2⟩, ⟨29195,.quadratic (2484305295136374)⟩, ⟨32198,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27455,.truncation 3⟩, ⟨30934,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25590,.truncation 4⟩, ⟨29088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32998,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27361,.truncation 3⟩, ⟨27455,.neighbor⟩, ⟨30827,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25583,.truncation 4⟩, ⟨29088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27361,.truncation 3⟩, ⟨27455,.neighbor⟩, ⟨30827,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25578,.truncation 4⟩, ⟨29088,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27361,.truncation 3⟩, ⟨27455,.neighbor⟩, ⟨30827,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage140

private def plans : List Plan := [⟨Stage139.overrides,Stage139.pieces⟩, ⟨Stage140.overrides,Stage140.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 140 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1739 (ordinaryHeadBands% 1739,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 138 Rebate800OrdinaryScanReads136To138.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 138<headSlot k) (high : headSlot k≤140) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 139 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 140 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 139=1739 by decide +kernel] at lower
  rw [show firstHeadScore 140=1740 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1739≤k := lower.trans starts
  have beforeEnd : k<1748 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 138 140
    Rebate800OrdinaryScanReads136To138.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads138To140

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads140To142

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage141

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25688,.truncation 4⟩, ⟨29192,.truncation 2⟩, ⟨32197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27451,.truncation 3⟩, ⟨30933,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25683,.truncation 4⟩, ⟨29086,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27361,.truncation 3⟩, ⟨27451,.neighbor⟩, ⟨30825,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25679,.truncation 4⟩, ⟨29086,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27361,.truncation 3⟩, ⟨27451,.neighbor⟩, ⟨30825,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25674,.truncation 4⟩, ⟨29086,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27361,.truncation 3⟩, ⟨27451,.neighbor⟩, ⟨30825,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage141

namespace Stage142

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25691,.truncation 4⟩, ⟨29190,.truncation 2⟩, ⟨32196,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27448,.truncation 3⟩, ⟨30931,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25688,.truncation 4⟩, ⟨29082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32996,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27353,.truncation 3⟩, ⟨27448,.neighbor⟩, ⟨30823,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25685,.truncation 4⟩, ⟨29082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33796,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27353,.truncation 3⟩, ⟨27448,.neighbor⟩, ⟨30823,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25681,.truncation 4⟩, ⟨29082,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27353,.truncation 3⟩, ⟨27448,.neighbor⟩, ⟨30823,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage142

private def plans : List Plan := [⟨Stage141.overrides,Stage141.pieces⟩, ⟨Stage142.overrides,Stage142.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 142 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1741 (ordinaryHeadBands% 1741,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 140 Rebate800OrdinaryScanReads138To140.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 140<headSlot k) (high : headSlot k≤142) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 141 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 142 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 141=1741 by decide +kernel] at lower
  rw [show firstHeadScore 142=1742 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1741≤k := lower.trans starts
  have beforeEnd : k<1750 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 140 142
    Rebate800OrdinaryScanReads138To140.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads140To142

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads142To144

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage143

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25679,.truncation 4⟩, ⟨29187,.truncation 2⟩, ⟨29188,.quadratic (2485324087173962)⟩, ⟨32195,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27445,.truncation 3⟩, ⟨30930,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25674,.truncation 4⟩, ⟨29079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32995,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27352,.truncation 3⟩, ⟨27445,.neighbor⟩, ⟨30821,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25669,.truncation 4⟩, ⟨29079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33795,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27352,.truncation 3⟩, ⟨27445,.neighbor⟩, ⟨30821,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25664,.truncation 4⟩, ⟨29079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27349,.truncation 3⟩, ⟨27445,.neighbor⟩, ⟨30821,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage143

namespace Stage144

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25674,.truncation 4⟩, ⟨29185,.truncation 2⟩, ⟨32194,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27441,.truncation 3⟩, ⟨30929,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25669,.truncation 4⟩, ⟨29076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32994,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27345,.truncation 3⟩, ⟨27441,.neighbor⟩, ⟨30819,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25664,.truncation 4⟩, ⟨29076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27345,.truncation 3⟩, ⟨27441,.neighbor⟩, ⟨30819,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25659,.truncation 4⟩, ⟨29076,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27345,.truncation 3⟩, ⟨27441,.neighbor⟩, ⟨30819,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage144

private def plans : List Plan := [⟨Stage143.overrides,Stage143.pieces⟩, ⟨Stage144.overrides,Stage144.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 144 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1743 (ordinaryHeadBands% 1743,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 142 Rebate800OrdinaryScanReads140To142.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 142<headSlot k) (high : headSlot k≤144) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 143 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 144 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 143=1743 by decide +kernel] at lower
  rw [show firstHeadScore 144=1744 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1743≤k := lower.trans starts
  have beforeEnd : k<1752 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 142 144
    Rebate800OrdinaryScanReads140To142.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads142To144

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads144To146

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage145

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25669,.truncation 4⟩, ⟨29183,.truncation 2⟩, ⟨32193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27438,.truncation 3⟩, ⟨30928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25664,.truncation 4⟩, ⟨29073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27341,.truncation 3⟩, ⟨27438,.neighbor⟩, ⟨30817,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25659,.truncation 4⟩, ⟨29073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27341,.truncation 3⟩, ⟨27438,.neighbor⟩, ⟨30817,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25654,.truncation 4⟩, ⟨29073,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27341,.truncation 3⟩, ⟨27438,.neighbor⟩, ⟨30817,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage145

namespace Stage146

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25650,.truncation 4⟩, ⟨29181,.truncation 2⟩, ⟨32192,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27435,.truncation 3⟩, ⟨30926,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25641,.truncation 4⟩, ⟨29070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32992,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27341,.truncation 3⟩, ⟨27435,.neighbor⟩, ⟨30815,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25633,.truncation 4⟩, ⟨29070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33792,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27341,.truncation 3⟩, ⟨27435,.neighbor⟩, ⟨30815,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25624,.truncation 4⟩, ⟨29070,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27341,.truncation 3⟩, ⟨27435,.neighbor⟩, ⟨30815,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage146

private def plans : List Plan := [⟨Stage145.overrides,Stage145.pieces⟩, ⟨Stage146.overrides,Stage146.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 146 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1745 (ordinaryHeadBands% 1745,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 144 Rebate800OrdinaryScanReads142To144.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 144<headSlot k) (high : headSlot k≤146) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 145 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 146 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 145=1745 by decide +kernel] at lower
  rw [show firstHeadScore 146=1746 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1745≤k := lower.trans starts
  have beforeEnd : k<1754 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 144 146
    Rebate800OrdinaryScanReads142To144.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads144To146

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads146To148

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage147

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25645,.truncation 4⟩, ⟨29179,.truncation 2⟩, ⟨32191,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27432,.truncation 3⟩, ⟨30925,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25636,.truncation 4⟩, ⟨29067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32991,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27337,.truncation 3⟩, ⟨27432,.neighbor⟩, ⟨30813,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25628,.truncation 4⟩, ⟨29067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33791,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27337,.truncation 3⟩, ⟨27432,.neighbor⟩, ⟨30813,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25619,.truncation 4⟩, ⟨29067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27337,.truncation 3⟩, ⟨27432,.neighbor⟩, ⟨30813,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage147

namespace Stage148

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25610,.truncation 4⟩, ⟨29177,.truncation 2⟩, ⟨32190,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27429,.truncation 3⟩, ⟨30924,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25595,.truncation 4⟩, ⟨29064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32990,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27337,.truncation 3⟩, ⟨27429,.neighbor⟩, ⟨30811,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25580,.truncation 4⟩, ⟨29064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27337,.truncation 3⟩, ⟨27429,.neighbor⟩, ⟨30811,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25568,.truncation 4⟩, ⟨29064,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27337,.truncation 3⟩, ⟨27429,.neighbor⟩, ⟨30811,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage148

private def plans : List Plan := [⟨Stage147.overrides,Stage147.pieces⟩, ⟨Stage148.overrides,Stage148.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 148 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1747 (ordinaryHeadBands% 1747,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 146 Rebate800OrdinaryScanReads144To146.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 146<headSlot k) (high : headSlot k≤148) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 147 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 148 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 147=1747 by decide +kernel] at lower
  rw [show firstHeadScore 148=1748 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1747≤k := lower.trans starts
  have beforeEnd : k<1756 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 146 148
    Rebate800OrdinaryScanReads144To146.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads146To148

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads148To150

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage149

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25665,.truncation 4⟩, ⟨29174,.truncation 2⟩, ⟨32189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27425,.truncation 3⟩, ⟨30923,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25662,.truncation 4⟩, ⟨29061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27328,.truncation 3⟩, ⟨27425,.neighbor⟩, ⟨30809,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25660,.truncation 4⟩, ⟨29061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27328,.truncation 3⟩, ⟨27425,.neighbor⟩, ⟨30809,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25657,.truncation 4⟩, ⟨29061,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27328,.truncation 3⟩, ⟨27425,.neighbor⟩, ⟨30809,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage149

namespace Stage150

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25655,.truncation 4⟩, ⟨29172,.truncation 2⟩, ⟨32188,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27422,.truncation 3⟩, ⟨30921,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25651,.truncation 4⟩, ⟨29058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32988,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27321,.truncation 3⟩, ⟨27422,.neighbor⟩, ⟨30806,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25647,.truncation 4⟩, ⟨29058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33788,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27321,.truncation 3⟩, ⟨27422,.neighbor⟩, ⟨30806,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25643,.truncation 4⟩, ⟨29058,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27321,.truncation 3⟩, ⟨27422,.neighbor⟩, ⟨30806,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage150

private def plans : List Plan := [⟨Stage149.overrides,Stage149.pieces⟩, ⟨Stage150.overrides,Stage150.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 150 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1749 (ordinaryHeadBands% 1749,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 148 Rebate800OrdinaryScanReads146To148.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 148<headSlot k) (high : headSlot k≤150) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 149 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 150 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 149=1749 by decide +kernel] at lower
  rw [show firstHeadScore 150=1750 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1749≤k := lower.trans starts
  have beforeEnd : k<1758 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 148 150
    Rebate800OrdinaryScanReads146To148.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads148To150

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads150To152

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage151

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25593,.truncation 4⟩, ⟨29170,.truncation 2⟩, ⟨32187,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27419,.truncation 3⟩, ⟨30920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25577,.truncation 4⟩, ⟨29055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32987,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27318,.truncation 3⟩, ⟨27319,.neighbor⟩, ⟨27320,.truncation 3⟩, ⟨27419,.neighbor⟩, ⟨30805,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25562,.truncation 4⟩, ⟨29055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33787,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27318,.truncation 3⟩, ⟨27319,.neighbor⟩, ⟨27320,.truncation 3⟩, ⟨27419,.neighbor⟩, ⟨30805,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25551,.truncation 4⟩, ⟨29055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27317,.truncation 3⟩, ⟨27319,.neighbor⟩, ⟨27320,.truncation 3⟩, ⟨27419,.neighbor⟩, ⟨30805,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage151

namespace Stage152

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25646,.truncation 4⟩, ⟨29167,.truncation 2⟩, ⟨32186,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27416,.truncation 3⟩, ⟨30919,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25642,.truncation 4⟩, ⟨29052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32986,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27313,.truncation 3⟩, ⟨27416,.neighbor⟩, ⟨30802,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25638,.truncation 4⟩, ⟨29052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27313,.truncation 3⟩, ⟨27416,.neighbor⟩, ⟨30802,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25634,.truncation 4⟩, ⟨29052,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27313,.truncation 3⟩, ⟨27416,.neighbor⟩, ⟨30802,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage152

private def plans : List Plan := [⟨Stage151.overrides,Stage151.pieces⟩, ⟨Stage152.overrides,Stage152.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 152 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1751 (ordinaryHeadBands% 1751,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 150 Rebate800OrdinaryScanReads148To150.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 150<headSlot k) (high : headSlot k≤152) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 151 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 152 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 151=1751 by decide +kernel] at lower
  rw [show firstHeadScore 152=1752 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1751≤k := lower.trans starts
  have beforeEnd : k<1760 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 150 152
    Rebate800OrdinaryScanReads148To150.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads150To152

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads152To154

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage153

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25582,.truncation 4⟩, ⟨29165,.truncation 2⟩, ⟨32185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27413,.truncation 3⟩, ⟨30918,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25565,.truncation 4⟩, ⟨29049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27313,.truncation 3⟩, ⟨27413,.neighbor⟩, ⟨30801,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25550,.truncation 4⟩, ⟨29049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27313,.truncation 3⟩, ⟨27413,.neighbor⟩, ⟨30801,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25540,.truncation 4⟩, ⟨29049,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27313,.truncation 3⟩, ⟨27412,.neighbor⟩, ⟨30801,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage153

namespace Stage154

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25611,.truncation 4⟩, ⟨29163,.truncation 2⟩, ⟨32184,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27409,.truncation 3⟩, ⟨30917,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25601,.truncation 4⟩, ⟨29046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32984,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27313,.truncation 3⟩, ⟨27409,.neighbor⟩, ⟨30799,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25591,.truncation 4⟩, ⟨29046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33784,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27313,.truncation 3⟩, ⟨27409,.neighbor⟩, ⟨30799,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25582,.truncation 4⟩, ⟨29046,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27313,.truncation 3⟩, ⟨27409,.neighbor⟩, ⟨30799,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage154

private def plans : List Plan := [⟨Stage153.overrides,Stage153.pieces⟩, ⟨Stage154.overrides,Stage154.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 154 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1753 (ordinaryHeadBands% 1753,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 152 Rebate800OrdinaryScanReads150To152.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 152<headSlot k) (high : headSlot k≤154) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 153 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 154 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 153=1753 by decide +kernel] at lower
  rw [show firstHeadScore 154=1754 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1753≤k := lower.trans starts
  have beforeEnd : k<1762 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 152 154
    Rebate800OrdinaryScanReads150To152.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads152To154

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads154To156

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage155

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25572,.truncation 4⟩, ⟨29161,.truncation 2⟩, ⟨32183,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27407,.truncation 3⟩, ⟨30916,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25554,.truncation 4⟩, ⟨29044,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32983,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27313,.truncation 3⟩, ⟨27407,.neighbor⟩, ⟨30798,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25538,.truncation 4⟩, ⟨29044,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33783,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27313,.truncation 3⟩, ⟨27406,.neighbor⟩, ⟨30798,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25530,.truncation 4⟩, ⟨29044,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27309,.truncation 3⟩, ⟨27310,.neighbor⟩, ⟨27312,.truncation 3⟩, ⟨27406,.neighbor⟩, ⟨30798,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage155

namespace Stage156

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25628,.truncation 4⟩, ⟨29159,.truncation 2⟩, ⟨32182,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27403,.truncation 3⟩, ⟨30915,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25624,.truncation 4⟩, ⟨29041,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32982,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27308,.truncation 3⟩, ⟨27403,.neighbor⟩, ⟨30795,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25620,.truncation 4⟩, ⟨29041,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27308,.truncation 3⟩, ⟨27403,.neighbor⟩, ⟨30795,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25616,.truncation 4⟩, ⟨29041,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27308,.truncation 3⟩, ⟨27403,.neighbor⟩, ⟨30795,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage156

private def plans : List Plan := [⟨Stage155.overrides,Stage155.pieces⟩, ⟨Stage156.overrides,Stage156.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 156 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1755 (ordinaryHeadBands% 1755,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 154 Rebate800OrdinaryScanReads152To154.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 154<headSlot k) (high : headSlot k≤156) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 155 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 156 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 155=1755 by decide +kernel] at lower
  rw [show firstHeadScore 156=1756 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1755≤k := lower.trans starts
  have beforeEnd : k<1764 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 154 156
    Rebate800OrdinaryScanReads152To154.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads154To156

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads156To158

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage157

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25561,.truncation 4⟩, ⟨29157,.truncation 2⟩, ⟨32181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27400,.truncation 3⟩, ⟨30914,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25544,.truncation 4⟩, ⟨29038,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27304,.truncation 3⟩, ⟨27305,.neighbor⟩, ⟨27308,.truncation 3⟩, ⟨27400,.neighbor⟩, ⟨30794,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25527,.truncation 4⟩, ⟨29038,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27304,.truncation 3⟩, ⟨27305,.neighbor⟩, ⟨27308,.truncation 3⟩, ⟨27400,.neighbor⟩, ⟨30794,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25520,.truncation 4⟩, ⟨29038,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27304,.truncation 3⟩, ⟨27400,.neighbor⟩, ⟨30794,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage157

namespace Stage158

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25591,.truncation 4⟩, ⟨29155,.truncation 2⟩, ⟨32180,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27397,.truncation 3⟩, ⟨30913,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25581,.truncation 4⟩, ⟨29035,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32980,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27301,.truncation 3⟩, ⟨27397,.neighbor⟩, ⟨30792,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25571,.truncation 4⟩, ⟨29035,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33780,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27301,.truncation 3⟩, ⟨27397,.neighbor⟩, ⟨30792,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25561,.truncation 4⟩, ⟨29035,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27301,.truncation 3⟩, ⟨27397,.neighbor⟩, ⟨30792,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage158

private def plans : List Plan := [⟨Stage157.overrides,Stage157.pieces⟩, ⟨Stage158.overrides,Stage158.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 158 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1757 (ordinaryHeadBands% 1757,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 156 Rebate800OrdinaryScanReads154To156.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 156<headSlot k) (high : headSlot k≤158) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 157 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 158 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 157=1757 by decide +kernel] at lower
  rw [show firstHeadScore 158=1758 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1757≤k := lower.trans starts
  have beforeEnd : k<1766 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 156 158
    Rebate800OrdinaryScanReads154To156.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads156To158

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads158To160

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage159

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25615,.truncation 4⟩, ⟨29153,.truncation 2⟩, ⟨32179,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27394,.truncation 3⟩, ⟨30911,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25611,.truncation 4⟩, ⟨29032,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32979,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27298,.truncation 3⟩, ⟨27394,.neighbor⟩, ⟨30790,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25606,.truncation 4⟩, ⟨29032,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33779,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27298,.truncation 3⟩, ⟨27394,.neighbor⟩, ⟨30790,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25602,.truncation 4⟩, ⟨29032,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27296,.truncation 3⟩, ⟨27394,.neighbor⟩, ⟨30790,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage159

namespace Stage160

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25610,.truncation 4⟩, ⟨29150,.truncation 2⟩, ⟨32178,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27391,.truncation 3⟩, ⟨30910,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25606,.truncation 4⟩, ⟨29029,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32978,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27286,.truncation 3⟩, ⟨27288,.neighbor⟩, ⟨27289,.truncation 3⟩, ⟨27391,.neighbor⟩, ⟨30788,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25601,.truncation 4⟩, ⟨29029,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27286,.truncation 3⟩, ⟨27288,.neighbor⟩, ⟨27289,.truncation 3⟩, ⟨27391,.neighbor⟩, ⟨30788,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25597,.truncation 4⟩, ⟨29029,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27286,.truncation 3⟩, ⟨27288,.neighbor⟩, ⟨27289,.truncation 3⟩, ⟨27391,.neighbor⟩, ⟨30788,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage160

private def plans : List Plan := [⟨Stage159.overrides,Stage159.pieces⟩, ⟨Stage160.overrides,Stage160.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 160 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1759 (ordinaryHeadBands% 1759,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 158 Rebate800OrdinaryScanReads156To158.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 158<headSlot k) (high : headSlot k≤160) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 159 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 160 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 159=1759 by decide +kernel] at lower
  rw [show firstHeadScore 160=1760 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1759≤k := lower.trans starts
  have beforeEnd : k<1768 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 158 160
    Rebate800OrdinaryScanReads156To158.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads158To160

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads160To162

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage161

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25576,.truncation 4⟩, ⟨29148,.truncation 2⟩, ⟨32177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27387,.truncation 3⟩, ⟨30909,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25565,.truncation 4⟩, ⟨29026,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27285,.truncation 3⟩, ⟨27387,.neighbor⟩, ⟨30786,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25555,.truncation 4⟩, ⟨29026,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27285,.truncation 3⟩, ⟨27387,.neighbor⟩, ⟨30786,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25544,.truncation 4⟩, ⟨29026,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27285,.truncation 3⟩, ⟨27387,.neighbor⟩, ⟨30786,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage161

namespace Stage162

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25608,.truncation 4⟩, ⟨29146,.truncation 2⟩, ⟨32176,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27384,.truncation 3⟩, ⟨30907,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25604,.truncation 4⟩, ⟨29023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32976,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27278,.truncation 3⟩, ⟨27384,.neighbor⟩, ⟨30783,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25601,.truncation 4⟩, ⟨29023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33776,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27278,.truncation 3⟩, ⟨27384,.neighbor⟩, ⟨30783,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25598,.truncation 4⟩, ⟨29023,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27274,.truncation 3⟩, ⟨27276,.neighbor⟩, ⟨27277,.truncation 3⟩, ⟨27384,.neighbor⟩, ⟨30783,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage162

private def plans : List Plan := [⟨Stage161.overrides,Stage161.pieces⟩, ⟨Stage162.overrides,Stage162.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 162 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1761 (ordinaryHeadBands% 1761,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 160 Rebate800OrdinaryScanReads158To160.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 160<headSlot k) (high : headSlot k≤162) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 161 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 162 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 161=1761 by decide +kernel] at lower
  rw [show firstHeadScore 162=1762 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1761≤k := lower.trans starts
  have beforeEnd : k<1770 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 160 162
    Rebate800OrdinaryScanReads158To160.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads160To162

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads162To164

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage163

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25526,.truncation 4⟩, ⟨29144,.truncation 2⟩, ⟨32175,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27381,.truncation 3⟩, ⟨30907,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25508,.truncation 4⟩, ⟨29020,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32975,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27274,.truncation 3⟩, ⟨27381,.neighbor⟩, ⟨30782,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25493,.truncation 4⟩, ⟨29020,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33775,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27274,.truncation 3⟩, ⟨27381,.neighbor⟩, ⟨30782,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25487,.truncation 4⟩, ⟨29020,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27274,.truncation 3⟩, ⟨27381,.neighbor⟩, ⟨30782,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage163

namespace Stage164

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25561,.truncation 4⟩, ⟨29142,.truncation 2⟩, ⟨32174,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27378,.truncation 3⟩, ⟨30906,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25550,.truncation 4⟩, ⟨29017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32974,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27274,.truncation 3⟩, ⟨27378,.neighbor⟩, ⟨30780,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25539,.truncation 4⟩, ⟨29017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27274,.truncation 3⟩, ⟨27378,.neighbor⟩, ⟨30780,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25528,.truncation 4⟩, ⟨29017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27274,.truncation 3⟩, ⟨27378,.neighbor⟩, ⟨30780,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage164

private def plans : List Plan := [⟨Stage163.overrides,Stage163.pieces⟩, ⟨Stage164.overrides,Stage164.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 164 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1763 (ordinaryHeadBands% 1763,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 162 Rebate800OrdinaryScanReads160To162.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 162<headSlot k) (high : headSlot k≤164) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 163 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 164 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 163=1763 by decide +kernel] at lower
  rw [show firstHeadScore 164=1764 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1763≤k := lower.trans starts
  have beforeEnd : k<1772 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 162 164
    Rebate800OrdinaryScanReads160To162.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads162To164

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads164To166

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage165

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25556,.truncation 4⟩, ⟨29140,.truncation 2⟩, ⟨32173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27375,.truncation 3⟩, ⟨30904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25545,.truncation 4⟩, ⟨29015,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27274,.truncation 3⟩, ⟨27375,.neighbor⟩, ⟨30779,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25533,.truncation 4⟩, ⟨29015,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27274,.truncation 3⟩, ⟨27375,.neighbor⟩, ⟨30779,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25522,.truncation 4⟩, ⟨29015,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27273,.truncation 3⟩, ⟨27375,.neighbor⟩, ⟨30779,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage165

namespace Stage166

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25510,.truncation 4⟩, ⟨29138,.truncation 2⟩, ⟨32172,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27372,.truncation 3⟩, ⟨30904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25491,.truncation 4⟩, ⟨29012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32972,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27270,.truncation 3⟩, ⟨27372,.neighbor⟩, ⟨30777,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25477,.truncation 4⟩, ⟨29012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33772,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27270,.truncation 3⟩, ⟨27372,.neighbor⟩, ⟨30777,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25471,.truncation 4⟩, ⟨29012,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27270,.truncation 3⟩, ⟨27372,.neighbor⟩, ⟨30777,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage166

private def plans : List Plan := [⟨Stage165.overrides,Stage165.pieces⟩, ⟨Stage166.overrides,Stage166.pieces⟩]

def packed := Rebate800OrdinaryBoundary166.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1765 (ordinaryHeadBands% 1765,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 164 Rebate800OrdinaryScanReads162To164.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 164<headSlot k) (high : headSlot k≤166) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 165 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 166 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 165=1765 by decide +kernel] at lower
  rw [show firstHeadScore 166=1766 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1765≤k := lower.trans starts
  have beforeEnd : k<1774 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 164 166
    Rebate800OrdinaryScanReads162To164.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads164To166

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch134To166

theorem certified : Rebate800StageReads.CertifiedBlock 25000 134 166 Rebate800OrdinaryBoundary134.packed Rebate800OrdinaryBoundary166.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads134To136.block).append Rebate800OrdinaryScanReads136To138.block).append Rebate800OrdinaryScanReads138To140.block).append Rebate800OrdinaryScanReads140To142.block).append Rebate800OrdinaryScanReads142To144.block).append Rebate800OrdinaryScanReads144To146.block).append Rebate800OrdinaryScanReads146To148.block).append Rebate800OrdinaryScanReads148To150.block).append Rebate800OrdinaryScanReads150To152.block).append Rebate800OrdinaryScanReads152To154.block).append Rebate800OrdinaryScanReads154To156.block).append Rebate800OrdinaryScanReads156To158.block).append Rebate800OrdinaryScanReads158To160.block).append Rebate800OrdinaryScanReads160To162.block).append Rebate800OrdinaryScanReads162To164.block).append Rebate800OrdinaryScanReads164To166.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch134To166
