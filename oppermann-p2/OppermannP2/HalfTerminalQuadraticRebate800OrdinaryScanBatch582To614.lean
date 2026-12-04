import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary582
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary614

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads582To584

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage583

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23827,.truncation 4⟩, ⟨28227,.truncation 2⟩, ⟨31755,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26044,.truncation 3⟩, ⟨30372,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23819,.truncation 4⟩, ⟨27788,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32555,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25744,.truncation 3⟩, ⟨25747,.neighbor⟩, ⟨25748,.truncation 3⟩, ⟨26044,.neighbor⟩, ⟨29970,.truncation 1⟩, ⟨30372,.neighbor⟩, ⟨30409,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23810,.truncation 4⟩, ⟨27788,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33355,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25744,.truncation 3⟩, ⟨25747,.neighbor⟩, ⟨25748,.truncation 3⟩, ⟨26044,.neighbor⟩, ⟨29970,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23801,.truncation 4⟩, ⟨27788,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25734,.truncation 3⟩, ⟨26044,.neighbor⟩, ⟨29970,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage583

namespace Stage584

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23831,.truncation 4⟩, ⟨28224,.truncation 2⟩, ⟨31754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26040,.truncation 3⟩, ⟨30370,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23825,.truncation 4⟩, ⟨27785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32554,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25741,.truncation 3⟩, ⟨26040,.neighbor⟩, ⟨29967,.truncation 1⟩, ⟨30370,.neighbor⟩, ⟨30408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23820,.truncation 4⟩, ⟨27785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33354,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25740,.truncation 3⟩, ⟨26040,.neighbor⟩, ⟨29967,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23813,.truncation 4⟩, ⟨27785,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25728,.truncation 3⟩, ⟨26040,.neighbor⟩, ⟨29967,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage584

private def plans : List Plan := [⟨Stage583.overrides,Stage583.pieces⟩, ⟨Stage584.overrides,Stage584.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 584 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2183 (ordinaryHeadBands% 2183,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 582 Rebate800OrdinaryBoundary582.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 582<headSlot k) (high : headSlot k≤584) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 583 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 584 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 583=2183 by decide +kernel] at lower
  rw [show firstHeadScore 584=2184 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2183≤k := lower.trans starts
  have beforeEnd : k<2192 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 582 584
    Rebate800OrdinaryBoundary582.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads582To584

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads584To586

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage585

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23814,.truncation 4⟩, ⟨28222,.truncation 2⟩, ⟨31753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26037,.truncation 3⟩, ⟨30368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23804,.truncation 4⟩, ⟨27781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25736,.truncation 3⟩, ⟨25739,.neighbor⟩, ⟨25740,.truncation 3⟩, ⟨26037,.neighbor⟩, ⟨29965,.truncation 1⟩, ⟨30368,.neighbor⟩, ⟨30406,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23793,.truncation 4⟩, ⟨27781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25736,.truncation 3⟩, ⟨25739,.neighbor⟩, ⟨25740,.truncation 3⟩, ⟨26037,.neighbor⟩, ⟨29965,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23783,.truncation 4⟩, ⟨27781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25725,.truncation 3⟩, ⟨25726,.neighbor⟩, ⟨25728,.truncation 3⟩, ⟨26037,.neighbor⟩, ⟨29965,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage585

namespace Stage586

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23804,.truncation 4⟩, ⟨28220,.truncation 2⟩, ⟨31752,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26034,.truncation 3⟩, ⟨30366,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23792,.truncation 4⟩, ⟨27778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32552,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25734,.truncation 3⟩, ⟨26034,.neighbor⟩, ⟨29964,.truncation 1⟩, ⟨30366,.neighbor⟩, ⟨30405,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23780,.truncation 4⟩, ⟨27778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33352,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25732,.truncation 3⟩, ⟨25733,.neighbor⟩, ⟨25734,.truncation 3⟩, ⟨26034,.neighbor⟩, ⟨29964,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23768,.truncation 4⟩, ⟨27778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25721,.truncation 3⟩, ⟨25723,.neighbor⟩, ⟨25724,.truncation 3⟩, ⟨26034,.neighbor⟩, ⟨29964,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage586

private def plans : List Plan := [⟨Stage585.overrides,Stage585.pieces⟩, ⟨Stage586.overrides,Stage586.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 586 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2185 (ordinaryHeadBands% 2185,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 584 Rebate800OrdinaryScanReads582To584.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 584<headSlot k) (high : headSlot k≤586) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 585 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 586 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 585=2185 by decide +kernel] at lower
  rw [show firstHeadScore 586=2186 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2185≤k := lower.trans starts
  have beforeEnd : k<2194 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 584 586
    Rebate800OrdinaryScanReads582To584.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads584To586

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads586To588

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage587

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23799,.truncation 4⟩, ⟨28217,.truncation 2⟩, ⟨31751,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26030,.truncation 3⟩, ⟨30364,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23787,.truncation 4⟩, ⟨27776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32551,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25728,.truncation 3⟩, ⟨25729,.neighbor⟩, ⟨25732,.truncation 3⟩, ⟨26030,.neighbor⟩, ⟨29962,.truncation 1⟩, ⟨30364,.neighbor⟩, ⟨30404,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23775,.truncation 4⟩, ⟨27776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33351,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25728,.truncation 3⟩, ⟨25729,.neighbor⟩, ⟨25732,.truncation 3⟩, ⟨26030,.neighbor⟩, ⟨29962,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23763,.truncation 4⟩, ⟨27776,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25717,.truncation 3⟩, ⟨25718,.neighbor⟩, ⟨25720,.truncation 3⟩, ⟨26030,.neighbor⟩, ⟨29962,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage587

namespace Stage588

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23803,.truncation 4⟩, ⟨28215,.truncation 2⟩, ⟨31750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26027,.truncation 3⟩, ⟨30362,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23794,.truncation 4⟩, ⟨27773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32550,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25728,.truncation 3⟩, ⟨26027,.neighbor⟩, ⟨29960,.truncation 1⟩, ⟨30362,.neighbor⟩, ⟨30402,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23784,.truncation 4⟩, ⟨27773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33350,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25728,.truncation 3⟩, ⟨26027,.neighbor⟩, ⟨29960,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23774,.truncation 4⟩, ⟨27773,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25716,.truncation 3⟩, ⟨26027,.neighbor⟩, ⟨29960,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage588

private def plans : List Plan := [⟨Stage587.overrides,Stage587.pieces⟩, ⟨Stage588.overrides,Stage588.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 588 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2187 (ordinaryHeadBands% 2187,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 586 Rebate800OrdinaryScanReads584To586.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 586<headSlot k) (high : headSlot k≤588) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 587 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 588 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 587=2187 by decide +kernel] at lower
  rw [show firstHeadScore 588=2188 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2187≤k := lower.trans starts
  have beforeEnd : k<2196 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 586 588
    Rebate800OrdinaryScanReads584To586.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads586To588

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads588To590

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage589

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23801,.truncation 4⟩, ⟨28212,.truncation 2⟩, ⟨31749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26024,.truncation 3⟩, ⟨30360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23794,.truncation 4⟩, ⟨27770,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25721,.truncation 3⟩, ⟨25722,.neighbor⟩, ⟨25724,.truncation 3⟩, ⟨26024,.neighbor⟩, ⟨29958,.truncation 1⟩, ⟨30360,.neighbor⟩, ⟨30400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23784,.truncation 4⟩, ⟨27770,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25721,.truncation 3⟩, ⟨25723,.neighbor⟩, ⟨25724,.truncation 3⟩, ⟨26024,.neighbor⟩, ⟨29958,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23775,.truncation 4⟩, ⟨27770,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25713,.truncation 3⟩, ⟨26024,.neighbor⟩, ⟨29958,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage589

namespace Stage590

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23793,.truncation 4⟩, ⟨28210,.truncation 2⟩, ⟨31748,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26020,.truncation 3⟩, ⟨30358,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23784,.truncation 4⟩, ⟨27767,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32548,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25717,.truncation 3⟩, ⟨25718,.neighbor⟩, ⟨25720,.truncation 3⟩, ⟨26020,.neighbor⟩, ⟨29956,.truncation 1⟩, ⟨30358,.neighbor⟩, ⟨30399,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23773,.truncation 4⟩, ⟨27767,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33348,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25717,.truncation 3⟩, ⟨25718,.neighbor⟩, ⟨25720,.truncation 3⟩, ⟨26020,.neighbor⟩, ⟨29956,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23763,.truncation 4⟩, ⟨27767,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25709,.truncation 3⟩, ⟨26020,.neighbor⟩, ⟨29956,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage590

private def plans : List Plan := [⟨Stage589.overrides,Stage589.pieces⟩, ⟨Stage590.overrides,Stage590.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 590 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2189 (ordinaryHeadBands% 2189,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 588 Rebate800OrdinaryScanReads586To588.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 588<headSlot k) (high : headSlot k≤590) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 589 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 590 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 589=2189 by decide +kernel] at lower
  rw [show firstHeadScore 590=2190 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2189≤k := lower.trans starts
  have beforeEnd : k<2198 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 588 590
    Rebate800OrdinaryScanReads586To588.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads588To590

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads590To592

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage591

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23795,.truncation 4⟩, ⟨28207,.truncation 2⟩, ⟨31747,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26016,.truncation 3⟩, ⟨30356,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23789,.truncation 4⟩, ⟨27764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32547,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25716,.truncation 3⟩, ⟨26016,.neighbor⟩, ⟨29953,.truncation 1⟩, ⟨30356,.neighbor⟩, ⟨30398,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23782,.truncation 4⟩, ⟨27764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33347,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25716,.truncation 3⟩, ⟨26016,.neighbor⟩, ⟨29953,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23774,.truncation 4⟩, ⟨27764,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25702,.truncation 3⟩, ⟨25703,.neighbor⟩, ⟨25704,.truncation 3⟩, ⟨26016,.neighbor⟩, ⟨29953,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage591

namespace Stage592

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23766,.truncation 4⟩, ⟨28205,.truncation 2⟩, ⟨31746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26013,.truncation 3⟩, ⟨30354,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23752,.truncation 4⟩, ⟨27761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32546,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25713,.truncation 3⟩, ⟨26013,.neighbor⟩, ⟨29952,.truncation 1⟩, ⟨30354,.neighbor⟩, ⟨30396,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23737,.truncation 4⟩, ⟨27761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33346,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25713,.truncation 3⟩, ⟨26013,.neighbor⟩, ⟨29952,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23723,.truncation 4⟩, ⟨27761,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25701,.truncation 3⟩, ⟨25703,.neighbor⟩, ⟨25704,.truncation 3⟩, ⟨26013,.neighbor⟩, ⟨29952,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage592

private def plans : List Plan := [⟨Stage591.overrides,Stage591.pieces⟩, ⟨Stage592.overrides,Stage592.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 592 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2191 (ordinaryHeadBands% 2191,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 590 Rebate800OrdinaryScanReads588To590.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 590<headSlot k) (high : headSlot k≤592) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 591 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 592 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 591=2191 by decide +kernel] at lower
  rw [show firstHeadScore 592=2192 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2191≤k := lower.trans starts
  have beforeEnd : k<2200 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 590 592
    Rebate800OrdinaryScanReads588To590.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads590To592

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads592To594

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage593

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23774,.truncation 4⟩, ⟨28203,.truncation 2⟩, ⟨31745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26010,.truncation 3⟩, ⟨30352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23762,.truncation 4⟩, ⟨27758,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25709,.truncation 3⟩, ⟨25710,.neighbor⟩, ⟨25713,.truncation 3⟩, ⟨26010,.neighbor⟩, ⟨29950,.truncation 1⟩, ⟨30352,.neighbor⟩, ⟨30395,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23750,.truncation 4⟩, ⟨27758,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25709,.truncation 3⟩, ⟨25710,.neighbor⟩, ⟨25711,.truncation 3⟩, ⟨26010,.neighbor⟩, ⟨29950,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23738,.truncation 4⟩, ⟨27758,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25700,.truncation 3⟩, ⟨26010,.neighbor⟩, ⟨29950,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage593

namespace Stage594

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23759,.truncation 4⟩, ⟨28200,.truncation 2⟩, ⟨31744,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26006,.truncation 3⟩, ⟨30350,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23745,.truncation 4⟩, ⟨27755,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32544,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25709,.truncation 3⟩, ⟨26006,.neighbor⟩, ⟨29948,.truncation 1⟩, ⟨30350,.neighbor⟩, ⟨30394,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23731,.truncation 4⟩, ⟨27755,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33344,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25709,.truncation 3⟩, ⟨26006,.neighbor⟩, ⟨29948,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23716,.truncation 4⟩, ⟨27755,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25696,.truncation 3⟩, ⟨25698,.neighbor⟩, ⟨25699,.truncation 3⟩, ⟨26006,.neighbor⟩, ⟨29948,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage594

private def plans : List Plan := [⟨Stage593.overrides,Stage593.pieces⟩, ⟨Stage594.overrides,Stage594.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 594 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2193 (ordinaryHeadBands% 2193,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 592 Rebate800OrdinaryScanReads590To592.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 592<headSlot k) (high : headSlot k≤594) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 593 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 594 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 593=2193 by decide +kernel] at lower
  rw [show firstHeadScore 594=2194 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2193≤k := lower.trans starts
  have beforeEnd : k<2202 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 592 594
    Rebate800OrdinaryScanReads590To592.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads592To594

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads594To596

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage595

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23761,.truncation 4⟩, ⟨28198,.truncation 2⟩, ⟨31743,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26003,.truncation 3⟩, ⟨30348,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23748,.truncation 4⟩, ⟨27752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32543,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25702,.truncation 3⟩, ⟨25703,.neighbor⟩, ⟨25704,.truncation 3⟩, ⟨26003,.neighbor⟩, ⟨29946,.truncation 1⟩, ⟨30348,.neighbor⟩, ⟨30393,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23735,.truncation 4⟩, ⟨27752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33343,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25702,.truncation 3⟩, ⟨25703,.neighbor⟩, ⟨25704,.truncation 3⟩, ⟨26003,.neighbor⟩, ⟨29946,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23722,.truncation 4⟩, ⟨27752,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25693,.truncation 3⟩, ⟨26003,.neighbor⟩, ⟨29946,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage595

namespace Stage596

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23775,.truncation 4⟩, ⟨28196,.truncation 2⟩, ⟨31742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26000,.truncation 3⟩, ⟨30346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23769,.truncation 4⟩, ⟨27749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32542,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25700,.truncation 3⟩, ⟨26000,.neighbor⟩, ⟨29944,.truncation 1⟩, ⟨30346,.neighbor⟩, ⟨30391,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23763,.truncation 4⟩, ⟨27749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33342,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25700,.truncation 3⟩, ⟨26000,.neighbor⟩, ⟨29944,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23756,.truncation 4⟩, ⟨27749,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25689,.truncation 3⟩, ⟨26000,.neighbor⟩, ⟨29944,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage596

private def plans : List Plan := [⟨Stage595.overrides,Stage595.pieces⟩, ⟨Stage596.overrides,Stage596.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 596 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2195 (ordinaryHeadBands% 2195,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 594 Rebate800OrdinaryScanReads592To594.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 594<headSlot k) (high : headSlot k≤596) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 595 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 596 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 595=2195 by decide +kernel] at lower
  rw [show firstHeadScore 596=2196 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2195≤k := lower.trans starts
  have beforeEnd : k<2204 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 594 596
    Rebate800OrdinaryScanReads592To594.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads594To596

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads596To598

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage597

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23755,.truncation 4⟩, ⟨28193,.truncation 2⟩, ⟨31741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25996,.truncation 3⟩, ⟨30344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23744,.truncation 4⟩, ⟨27746,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25697,.truncation 3⟩, ⟨25698,.neighbor⟩, ⟨25699,.truncation 3⟩, ⟨25996,.neighbor⟩, ⟨29942,.truncation 1⟩, ⟨30344,.neighbor⟩, ⟨30390,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23732,.truncation 4⟩, ⟨27746,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25696,.truncation 3⟩, ⟨25698,.neighbor⟩, ⟨25699,.truncation 3⟩, ⟨25996,.neighbor⟩, ⟨29942,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23719,.truncation 4⟩, ⟨27746,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25688,.truncation 3⟩, ⟨25996,.neighbor⟩, ⟨29942,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage597

namespace Stage598

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23756,.truncation 4⟩, ⟨28191,.truncation 2⟩, ⟨31740,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25993,.truncation 3⟩, ⟨30342,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23748,.truncation 4⟩, ⟨27743,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32540,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25693,.truncation 3⟩, ⟨25993,.neighbor⟩, ⟨29940,.truncation 1⟩, ⟨30342,.neighbor⟩, ⟨30388,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23737,.truncation 4⟩, ⟨27743,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33340,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25693,.truncation 3⟩, ⟨25993,.neighbor⟩, ⟨29940,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23726,.truncation 4⟩, ⟨27743,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25682,.truncation 3⟩, ⟨25993,.neighbor⟩, ⟨29940,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage598

private def plans : List Plan := [⟨Stage597.overrides,Stage597.pieces⟩, ⟨Stage598.overrides,Stage598.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 598 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2197 (ordinaryHeadBands% 2197,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 596 Rebate800OrdinaryScanReads594To596.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 596<headSlot k) (high : headSlot k≤598) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 597 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 598 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 597=2197 by decide +kernel] at lower
  rw [show firstHeadScore 598=2198 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2197≤k := lower.trans starts
  have beforeEnd : k<2206 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 596 598
    Rebate800OrdinaryScanReads594To596.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads596To598

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads598To600

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage599

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23743,.truncation 4⟩, ⟨28189,.truncation 2⟩, ⟨31739,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25990,.truncation 3⟩, ⟨30340,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23729,.truncation 4⟩, ⟨27740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32539,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25693,.truncation 3⟩, ⟨25990,.neighbor⟩, ⟨29938,.truncation 1⟩, ⟨30340,.neighbor⟩, ⟨30387,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23716,.truncation 4⟩, ⟨27740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33339,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25693,.truncation 3⟩, ⟨25990,.neighbor⟩, ⟨29938,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23703,.truncation 4⟩, ⟨27740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25681,.truncation 3⟩, ⟨25990,.neighbor⟩, ⟨29938,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage599

namespace Stage600

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23757,.truncation 4⟩, ⟨28186,.truncation 2⟩, ⟨31738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25986,.truncation 3⟩, ⟨30338,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23751,.truncation 4⟩, ⟨27737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32538,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25689,.truncation 3⟩, ⟨25986,.neighbor⟩, ⟨29936,.truncation 1⟩, ⟨30338,.neighbor⟩, ⟨30386,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23744,.truncation 4⟩, ⟨27737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33338,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25689,.truncation 3⟩, ⟨25986,.neighbor⟩, ⟨29936,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23738,.truncation 4⟩, ⟨27737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25672,.truncation 3⟩, ⟨25986,.neighbor⟩, ⟨29936,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage600

private def plans : List Plan := [⟨Stage599.overrides,Stage599.pieces⟩, ⟨Stage600.overrides,Stage600.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 600 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2199 (ordinaryHeadBands% 2199,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 598 Rebate800OrdinaryScanReads596To598.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 598<headSlot k) (high : headSlot k≤600) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 599 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 600 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 599=2199 by decide +kernel] at lower
  rw [show firstHeadScore 600=2200 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2199≤k := lower.trans starts
  have beforeEnd : k<2208 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 598 600
    Rebate800OrdinaryScanReads596To598.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads598To600

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads600To602

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage601

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23747,.truncation 4⟩, ⟨28184,.truncation 2⟩, ⟨31737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25983,.truncation 3⟩, ⟨30336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23739,.truncation 4⟩, ⟨27734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25683,.truncation 3⟩, ⟨25686,.neighbor⟩, ⟨25687,.truncation 3⟩, ⟨25983,.neighbor⟩, ⟨29934,.truncation 1⟩, ⟨30336,.neighbor⟩, ⟨30384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23730,.truncation 4⟩, ⟨27734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25683,.truncation 3⟩, ⟨25983,.neighbor⟩, ⟨29934,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23721,.truncation 4⟩, ⟨27734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25669,.truncation 3⟩, ⟨25983,.neighbor⟩, ⟨29934,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage601

namespace Stage602

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23736,.truncation 4⟩, ⟨28182,.truncation 2⟩, ⟨31736,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25980,.truncation 3⟩, ⟨30334,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23727,.truncation 4⟩, ⟨27731,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32536,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25681,.truncation 3⟩, ⟨25980,.neighbor⟩, ⟨29932,.truncation 1⟩, ⟨30334,.neighbor⟩, ⟨30383,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23715,.truncation 4⟩, ⟨27731,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33336,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25681,.truncation 3⟩, ⟨25980,.neighbor⟩, ⟨29932,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23704,.truncation 4⟩, ⟨27731,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25665,.truncation 3⟩, ⟨25666,.neighbor⟩, ⟨25668,.truncation 3⟩, ⟨25980,.neighbor⟩, ⟨29932,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage602

private def plans : List Plan := [⟨Stage601.overrides,Stage601.pieces⟩, ⟨Stage602.overrides,Stage602.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 602 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2201 (ordinaryHeadBands% 2201,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 600 Rebate800OrdinaryScanReads598To600.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 600<headSlot k) (high : headSlot k≤602) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 601 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 602 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 601=2201 by decide +kernel] at lower
  rw [show firstHeadScore 602=2202 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2201≤k := lower.trans starts
  have beforeEnd : k<2210 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 600 602
    Rebate800OrdinaryScanReads598To600.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads600To602

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads602To604

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage603

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23748,.truncation 4⟩, ⟨28179,.truncation 2⟩, ⟨31735,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25976,.truncation 3⟩, ⟨30332,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23743,.truncation 4⟩, ⟨27728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32535,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25672,.truncation 3⟩, ⟨25976,.neighbor⟩, ⟨29930,.truncation 1⟩, ⟨30332,.neighbor⟩, ⟨30382,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23737,.truncation 4⟩, ⟨27728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33335,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25672,.truncation 3⟩, ⟨25976,.neighbor⟩, ⟨29930,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23732,.truncation 4⟩, ⟨27728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25660,.truncation 3⟩, ⟨25663,.neighbor⟩, ⟨25664,.truncation 3⟩, ⟨25667,.neighbor⟩, ⟨25668,.truncation 3⟩, ⟨25976,.neighbor⟩, ⟨29930,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage603

namespace Stage604

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23728,.truncation 4⟩, ⟨28177,.truncation 2⟩, ⟨31734,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25973,.truncation 3⟩, ⟨30330,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23719,.truncation 4⟩, ⟨27725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32534,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25669,.truncation 3⟩, ⟨25973,.neighbor⟩, ⟨29928,.truncation 1⟩, ⟨30330,.neighbor⟩, ⟨30380,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23708,.truncation 4⟩, ⟨27725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33334,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25669,.truncation 3⟩, ⟨25973,.neighbor⟩, ⟨29928,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23697,.truncation 4⟩, ⟨27725,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25659,.truncation 3⟩, ⟨25973,.neighbor⟩, ⟨29928,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage604

private def plans : List Plan := [⟨Stage603.overrides,Stage603.pieces⟩, ⟨Stage604.overrides,Stage604.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 604 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2203 (ordinaryHeadBands% 2203,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 602 Rebate800OrdinaryScanReads600To602.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 602<headSlot k) (high : headSlot k≤604) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 603 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 604 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 603=2203 by decide +kernel] at lower
  rw [show firstHeadScore 604=2204 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2203≤k := lower.trans starts
  have beforeEnd : k<2212 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 602 604
    Rebate800OrdinaryScanReads600To602.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads602To604

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads604To606

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage605

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23725,.truncation 4⟩, ⟨28175,.truncation 2⟩, ⟨31733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25970,.truncation 3⟩, ⟨30328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23716,.truncation 4⟩, ⟨27722,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25665,.truncation 3⟩, ⟨25666,.neighbor⟩, ⟨25668,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨29926,.truncation 1⟩, ⟨30328,.neighbor⟩, ⟨30379,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23706,.truncation 4⟩, ⟨27722,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25665,.truncation 3⟩, ⟨25667,.neighbor⟩, ⟨25668,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨29926,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23695,.truncation 4⟩, ⟨27722,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25653,.truncation 3⟩, ⟨25654,.neighbor⟩, ⟨25656,.truncation 3⟩, ⟨25970,.neighbor⟩, ⟨29926,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage605

namespace Stage606

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23720,.truncation 4⟩, ⟨28172,.truncation 2⟩, ⟨31732,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25966,.truncation 3⟩, ⟨30326,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23711,.truncation 4⟩, ⟨27719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32532,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25661,.truncation 3⟩, ⟨25662,.neighbor⟩, ⟨25664,.truncation 3⟩, ⟨25667,.neighbor⟩, ⟨25668,.truncation 3⟩, ⟨25966,.neighbor⟩, ⟨29924,.truncation 1⟩, ⟨30326,.neighbor⟩, ⟨30377,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23700,.truncation 4⟩, ⟨27719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33332,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25661,.truncation 3⟩, ⟨25662,.neighbor⟩, ⟨25664,.truncation 3⟩, ⟨25667,.neighbor⟩, ⟨25668,.truncation 3⟩, ⟨25966,.neighbor⟩, ⟨29924,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23689,.truncation 4⟩, ⟨27719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25650,.truncation 3⟩, ⟨25966,.neighbor⟩, ⟨29924,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage606

private def plans : List Plan := [⟨Stage605.overrides,Stage605.pieces⟩, ⟨Stage606.overrides,Stage606.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 606 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2205 (ordinaryHeadBands% 2205,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 604 Rebate800OrdinaryScanReads602To604.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 604<headSlot k) (high : headSlot k≤606) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 605 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 606 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 605=2205 by decide +kernel] at lower
  rw [show firstHeadScore 606=2206 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2205≤k := lower.trans starts
  have beforeEnd : k<2214 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 604 606
    Rebate800OrdinaryScanReads602To604.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads604To606

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads606To608

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage607

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23717,.truncation 4⟩, ⟨28170,.truncation 2⟩, ⟨31731,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25963,.truncation 3⟩, ⟨30324,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23708,.truncation 4⟩, ⟨27716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32531,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25660,.truncation 3⟩, ⟨25963,.neighbor⟩, ⟨29922,.truncation 1⟩, ⟨30324,.neighbor⟩, ⟨30376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23699,.truncation 4⟩, ⟨27716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33331,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25660,.truncation 3⟩, ⟨25963,.neighbor⟩, ⟨29922,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23688,.truncation 4⟩, ⟨27716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25646,.truncation 3⟩, ⟨25647,.neighbor⟩, ⟨25649,.truncation 3⟩, ⟨25963,.neighbor⟩, ⟨29922,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage607

namespace Stage608

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23722,.truncation 4⟩, ⟨28167,.truncation 2⟩, ⟨31730,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25959,.truncation 3⟩, ⟨30322,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23715,.truncation 4⟩, ⟨27713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32530,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25657,.truncation 3⟩, ⟨25959,.neighbor⟩, ⟨29920,.truncation 1⟩, ⟨30322,.neighbor⟩, ⟨30374,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23709,.truncation 4⟩, ⟨27713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33330,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25656,.truncation 3⟩, ⟨25959,.neighbor⟩, ⟨29920,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23702,.truncation 4⟩, ⟨27713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25646,.truncation 3⟩, ⟨25959,.neighbor⟩, ⟨29920,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage608

private def plans : List Plan := [⟨Stage607.overrides,Stage607.pieces⟩, ⟨Stage608.overrides,Stage608.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 608 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2207 (ordinaryHeadBands% 2207,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 606 Rebate800OrdinaryScanReads604To606.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 606<headSlot k) (high : headSlot k≤608) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 607 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 608 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 607=2207 by decide +kernel] at lower
  rw [show firstHeadScore 608=2208 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2207≤k := lower.trans starts
  have beforeEnd : k<2216 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 606 608
    Rebate800OrdinaryScanReads604To606.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads606To608

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads608To610

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage609

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23677,.truncation 4⟩, ⟨28165,.truncation 2⟩, ⟨31729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25956,.truncation 3⟩, ⟨30320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23659,.truncation 4⟩, ⟨27710,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25650,.truncation 3⟩, ⟨25651,.neighbor⟩, ⟨25653,.truncation 3⟩, ⟨25654,.neighbor⟩, ⟨25656,.truncation 3⟩, ⟨25956,.neighbor⟩, ⟨29918,.truncation 1⟩, ⟨30320,.neighbor⟩, ⟨30373,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23641,.truncation 4⟩, ⟨27710,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25650,.truncation 3⟩, ⟨25651,.neighbor⟩, ⟨25653,.truncation 3⟩, ⟨25654,.neighbor⟩, ⟨25656,.truncation 3⟩, ⟨25956,.neighbor⟩, ⟨29918,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23623,.truncation 4⟩, ⟨27710,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25641,.truncation 3⟩, ⟨25642,.neighbor⟩, ⟨25643,.truncation 3⟩, ⟨25644,.neighbor⟩, ⟨25645,.truncation 3⟩, ⟨25956,.neighbor⟩, ⟨29918,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage609

namespace Stage610

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23709,.truncation 4⟩, ⟨28163,.truncation 2⟩, ⟨31728,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25953,.truncation 3⟩, ⟨30318,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23702,.truncation 4⟩, ⟨27707,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32528,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25649,.truncation 3⟩, ⟨25953,.neighbor⟩, ⟨29916,.truncation 1⟩, ⟨30318,.neighbor⟩, ⟨30372,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23695,.truncation 4⟩, ⟨27707,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33328,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25649,.truncation 3⟩, ⟨25953,.neighbor⟩, ⟨29916,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23687,.truncation 4⟩, ⟨27707,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25641,.truncation 3⟩, ⟨25953,.neighbor⟩, ⟨29916,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage610

private def plans : List Plan := [⟨Stage609.overrides,Stage609.pieces⟩, ⟨Stage610.overrides,Stage610.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 610 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2209 (ordinaryHeadBands% 2209,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 608 Rebate800OrdinaryScanReads606To608.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 608<headSlot k) (high : headSlot k≤610) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 609 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 610 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 609=2209 by decide +kernel] at lower
  rw [show firstHeadScore 610=2210 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2209≤k := lower.trans starts
  have beforeEnd : k<2218 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 608 610
    Rebate800OrdinaryScanReads606To608.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads608To610

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads610To612

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage611

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23688,.truncation 4⟩, ⟨28160,.truncation 2⟩, ⟨31727,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25950,.truncation 3⟩, ⟨30316,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23676,.truncation 4⟩, ⟨27704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32527,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25646,.truncation 3⟩, ⟨25647,.neighbor⟩, ⟨25649,.truncation 3⟩, ⟨25950,.neighbor⟩, ⟨29915,.truncation 1⟩, ⟨30316,.neighbor⟩, ⟨30371,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23662,.truncation 4⟩, ⟨27704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33327,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25646,.truncation 3⟩, ⟨25647,.neighbor⟩, ⟨25649,.truncation 3⟩, ⟨25950,.neighbor⟩, ⟨29915,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23647,.truncation 4⟩, ⟨27704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25635,.truncation 3⟩, ⟨25636,.neighbor⟩, ⟨25637,.truncation 3⟩, ⟨25950,.neighbor⟩, ⟨29915,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage611

namespace Stage612

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23680,.truncation 4⟩, ⟨28158,.truncation 2⟩, ⟨31726,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25946,.truncation 3⟩, ⟨30314,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23666,.truncation 4⟩, ⟨27702,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32526,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25646,.truncation 3⟩, ⟨25647,.neighbor⟩, ⟨25648,.truncation 3⟩, ⟨25946,.neighbor⟩, ⟨29913,.truncation 1⟩, ⟨30314,.neighbor⟩, ⟨30370,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23650,.truncation 4⟩, ⟨27702,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33326,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25646,.truncation 3⟩, ⟨25946,.neighbor⟩, ⟨29913,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23635,.truncation 4⟩, ⟨27702,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25633,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨25635,.truncation 3⟩, ⟨25946,.neighbor⟩, ⟨29913,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage612

private def plans : List Plan := [⟨Stage611.overrides,Stage611.pieces⟩, ⟨Stage612.overrides,Stage612.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 612 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2211 (ordinaryHeadBands% 2211,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 610 Rebate800OrdinaryScanReads608To610.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 610<headSlot k) (high : headSlot k≤612) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 611 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 612 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 611=2211 by decide +kernel] at lower
  rw [show firstHeadScore 612=2212 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2211≤k := lower.trans starts
  have beforeEnd : k<2220 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 610 612
    Rebate800OrdinaryScanReads608To610.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads610To612

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads612To614

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage613

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23699,.truncation 4⟩, ⟨28156,.truncation 2⟩, ⟨31725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25943,.truncation 3⟩, ⟨30312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23692,.truncation 4⟩, ⟨27699,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25641,.truncation 3⟩, ⟨25642,.neighbor⟩, ⟨25643,.truncation 3⟩, ⟨25943,.neighbor⟩, ⟨29911,.truncation 1⟩, ⟨30312,.neighbor⟩, ⟨30368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23685,.truncation 4⟩, ⟨27699,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25641,.truncation 3⟩, ⟨25642,.neighbor⟩, ⟨25643,.truncation 3⟩, ⟨25943,.neighbor⟩, ⟨29911,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23679,.truncation 4⟩, ⟨27699,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25626,.truncation 3⟩, ⟨25627,.neighbor⟩, ⟨25629,.truncation 3⟩, ⟨25943,.neighbor⟩, ⟨29911,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage613

namespace Stage614

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23687,.truncation 4⟩, ⟨28154,.truncation 2⟩, ⟨31724,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25940,.truncation 3⟩, ⟨30310,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23678,.truncation 4⟩, ⟨27696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32524,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25640,.truncation 3⟩, ⟨25940,.neighbor⟩, ⟨29909,.truncation 1⟩, ⟨30310,.neighbor⟩, ⟨30367,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23670,.truncation 4⟩, ⟨27696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33324,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25640,.truncation 3⟩, ⟨25940,.neighbor⟩, ⟨29909,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23660,.truncation 4⟩, ⟨27696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25625,.truncation 3⟩, ⟨25628,.neighbor⟩, ⟨25629,.truncation 3⟩, ⟨25940,.neighbor⟩, ⟨29909,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage614

private def plans : List Plan := [⟨Stage613.overrides,Stage613.pieces⟩, ⟨Stage614.overrides,Stage614.pieces⟩]

def packed := Rebate800OrdinaryBoundary614.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2213 (ordinaryHeadBands% 2213,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 612 Rebate800OrdinaryScanReads610To612.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 612<headSlot k) (high : headSlot k≤614) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 613 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 614 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 613=2213 by decide +kernel] at lower
  rw [show firstHeadScore 614=2214 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2213≤k := lower.trans starts
  have beforeEnd : k<2222 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 612 614
    Rebate800OrdinaryScanReads610To612.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads612To614

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch582To614

theorem certified : Rebate800StageReads.CertifiedBlock 25000 582 614 Rebate800OrdinaryBoundary582.packed Rebate800OrdinaryBoundary614.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads582To584.block).append Rebate800OrdinaryScanReads584To586.block).append Rebate800OrdinaryScanReads586To588.block).append Rebate800OrdinaryScanReads588To590.block).append Rebate800OrdinaryScanReads590To592.block).append Rebate800OrdinaryScanReads592To594.block).append Rebate800OrdinaryScanReads594To596.block).append Rebate800OrdinaryScanReads596To598.block).append Rebate800OrdinaryScanReads598To600.block).append Rebate800OrdinaryScanReads600To602.block).append Rebate800OrdinaryScanReads602To604.block).append Rebate800OrdinaryScanReads604To606.block).append Rebate800OrdinaryScanReads606To608.block).append Rebate800OrdinaryScanReads608To610.block).append Rebate800OrdinaryScanReads610To612.block).append Rebate800OrdinaryScanReads612To614.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch582To614
