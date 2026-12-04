import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary614
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary646

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads614To616

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage615

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23680,.truncation 4⟩, ⟨28151,.truncation 2⟩, ⟨31723,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25936,.truncation 3⟩, ⟨30308,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23671,.truncation 4⟩, ⟨27693,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32523,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25633,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨25635,.truncation 3⟩, ⟨25636,.neighbor⟩, ⟨25637,.truncation 3⟩, ⟨25936,.neighbor⟩, ⟨29907,.truncation 1⟩, ⟨30308,.neighbor⟩, ⟨30365,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23662,.truncation 4⟩, ⟨27693,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33323,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25633,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨25635,.truncation 3⟩, ⟨25936,.neighbor⟩, ⟨29907,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23650,.truncation 4⟩, ⟨27693,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25622,.truncation 3⟩, ⟨25936,.neighbor⟩, ⟨29907,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage615

namespace Stage616

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23671,.truncation 4⟩, ⟨28149,.truncation 2⟩, ⟨31722,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25933,.truncation 3⟩, ⟨30306,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23661,.truncation 4⟩, ⟨27690,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32522,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25633,.truncation 3⟩, ⟨25634,.neighbor⟩, ⟨25635,.truncation 3⟩, ⟨25933,.neighbor⟩, ⟨29905,.truncation 1⟩, ⟨30306,.neighbor⟩, ⟨30364,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23649,.truncation 4⟩, ⟨27690,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33322,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25633,.truncation 3⟩, ⟨25933,.neighbor⟩, ⟨29905,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23636,.truncation 4⟩, ⟨27690,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25618,.truncation 3⟩, ⟨25619,.neighbor⟩, ⟨25620,.truncation 3⟩, ⟨25933,.neighbor⟩, ⟨29905,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage616

private def plans : List Plan := [⟨Stage615.overrides,Stage615.pieces⟩, ⟨Stage616.overrides,Stage616.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 616 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2215 (ordinaryHeadBands% 2215,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 614 Rebate800OrdinaryBoundary614.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 614<headSlot k) (high : headSlot k≤616) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 615 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 616 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 615=2215 by decide +kernel] at lower
  rw [show firstHeadScore 616=2216 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2215≤k := lower.trans starts
  have beforeEnd : k<2224 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 614 616
    Rebate800OrdinaryBoundary614.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads614To616

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads616To618

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage617

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23673,.truncation 4⟩, ⟨28146,.truncation 2⟩, ⟨31721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25930,.truncation 3⟩, ⟨30304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23665,.truncation 4⟩, ⟨27687,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25626,.truncation 3⟩, ⟨25627,.neighbor⟩, ⟨25629,.truncation 3⟩, ⟨25930,.neighbor⟩, ⟨29903,.truncation 1⟩, ⟨30304,.neighbor⟩, ⟨30363,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23657,.truncation 4⟩, ⟨27687,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25626,.truncation 3⟩, ⟨25627,.neighbor⟩, ⟨25629,.truncation 3⟩, ⟨25930,.neighbor⟩, ⟨29903,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23647,.truncation 4⟩, ⟨27687,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25614,.truncation 3⟩, ⟨25615,.neighbor⟩, ⟨25617,.truncation 3⟩, ⟨25930,.neighbor⟩, ⟨29903,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage617

namespace Stage618

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23671,.truncation 4⟩, ⟨28144,.truncation 2⟩, ⟨31720,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25926,.truncation 3⟩, ⟨30302,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23663,.truncation 4⟩, ⟨27684,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32520,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25625,.truncation 3⟩, ⟨25926,.neighbor⟩, ⟨29901,.truncation 1⟩, ⟨30302,.neighbor⟩, ⟨30361,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23656,.truncation 4⟩, ⟨27684,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33320,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25625,.truncation 3⟩, ⟨25926,.neighbor⟩, ⟨29901,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23647,.truncation 4⟩, ⟨27684,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25609,.truncation 3⟩, ⟨25610,.neighbor⟩, ⟨25611,.truncation 3⟩, ⟨25926,.neighbor⟩, ⟨29901,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage618

private def plans : List Plan := [⟨Stage617.overrides,Stage617.pieces⟩, ⟨Stage618.overrides,Stage618.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 618 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2217 (ordinaryHeadBands% 2217,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 616 Rebate800OrdinaryScanReads614To616.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 616<headSlot k) (high : headSlot k≤618) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 617 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 618 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 617=2217 by decide +kernel] at lower
  rw [show firstHeadScore 618=2218 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2217≤k := lower.trans starts
  have beforeEnd : k<2226 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 616 618
    Rebate800OrdinaryScanReads614To616.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads616To618

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads618To620

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage619

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23639,.truncation 4⟩, ⟨28142,.truncation 2⟩, ⟨31719,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25923,.truncation 3⟩, ⟨30300,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23621,.truncation 4⟩, ⟨27681,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32519,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25623,.truncation 3⟩, ⟨25923,.neighbor⟩, ⟨29899,.truncation 1⟩, ⟨30300,.neighbor⟩, ⟨30360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23603,.truncation 4⟩, ⟨27681,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33319,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25622,.truncation 3⟩, ⟨25923,.neighbor⟩, ⟨29899,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23586,.truncation 4⟩, ⟨27681,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25609,.truncation 3⟩, ⟨25610,.neighbor⟩, ⟨25611,.truncation 3⟩, ⟨25923,.neighbor⟩, ⟨29899,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage619

namespace Stage620

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23654,.truncation 4⟩, ⟨28140,.truncation 2⟩, ⟨31718,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25920,.truncation 3⟩, ⟨30298,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23645,.truncation 4⟩, ⟨27678,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32518,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25618,.truncation 3⟩, ⟨25619,.neighbor⟩, ⟨25621,.truncation 3⟩, ⟨25920,.neighbor⟩, ⟨29897,.truncation 1⟩, ⟨30298,.neighbor⟩, ⟨30359,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23634,.truncation 4⟩, ⟨27678,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33318,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25618,.truncation 3⟩, ⟨25619,.neighbor⟩, ⟨25620,.truncation 3⟩, ⟨25920,.neighbor⟩, ⟨29897,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23622,.truncation 4⟩, ⟨27678,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25607,.truncation 3⟩, ⟨25608,.neighbor⟩, ⟨25609,.truncation 3⟩, ⟨25920,.neighbor⟩, ⟨29897,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage620

private def plans : List Plan := [⟨Stage619.overrides,Stage619.pieces⟩, ⟨Stage620.overrides,Stage620.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 620 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2219 (ordinaryHeadBands% 2219,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 618 Rebate800OrdinaryScanReads616To618.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 618<headSlot k) (high : headSlot k≤620) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 619 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 620 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 619=2219 by decide +kernel] at lower
  rw [show firstHeadScore 620=2220 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2219≤k := lower.trans starts
  have beforeEnd : k<2228 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 618 620
    Rebate800OrdinaryScanReads616To618.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads618To620

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads620To622

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage621

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23663,.truncation 4⟩, ⟨28137,.truncation 2⟩, ⟨31717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25916,.truncation 3⟩, ⟨30296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23657,.truncation 4⟩, ⟨27675,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25614,.truncation 3⟩, ⟨25615,.neighbor⟩, ⟨25617,.truncation 3⟩, ⟨25916,.neighbor⟩, ⟨29895,.truncation 1⟩, ⟨30296,.neighbor⟩, ⟨30358,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23650,.truncation 4⟩, ⟨27675,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25614,.truncation 3⟩, ⟨25616,.neighbor⟩, ⟨25617,.truncation 3⟩, ⟨25916,.neighbor⟩, ⟨29895,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23643,.truncation 4⟩, ⟨27675,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25603,.truncation 3⟩, ⟨25916,.neighbor⟩, ⟨29895,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage621

namespace Stage622

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23640,.truncation 4⟩, ⟨28135,.truncation 2⟩, ⟨31716,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25913,.truncation 3⟩, ⟨30294,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23630,.truncation 4⟩, ⟨27672,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32516,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25612,.truncation 3⟩, ⟨25913,.neighbor⟩, ⟨29893,.truncation 1⟩, ⟨30294,.neighbor⟩, ⟨30356,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23616,.truncation 4⟩, ⟨27672,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33316,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25611,.truncation 3⟩, ⟨25913,.neighbor⟩, ⟨29893,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23602,.truncation 4⟩, ⟨27672,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25601,.truncation 3⟩, ⟨25913,.neighbor⟩, ⟨29893,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage622

private def plans : List Plan := [⟨Stage621.overrides,Stage621.pieces⟩, ⟨Stage622.overrides,Stage622.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 622 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2221 (ordinaryHeadBands% 2221,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 620 Rebate800OrdinaryScanReads618To620.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 620<headSlot k) (high : headSlot k≤622) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 621 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 622 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 621=2221 by decide +kernel] at lower
  rw [show firstHeadScore 622=2222 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2221≤k := lower.trans starts
  have beforeEnd : k<2230 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 620 622
    Rebate800OrdinaryScanReads618To620.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads620To622

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads622To624

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage623

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23624,.truncation 4⟩, ⟨28133,.truncation 2⟩, ⟨31715,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25910,.truncation 3⟩, ⟨30292,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23607,.truncation 4⟩, ⟨27669,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32515,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25609,.truncation 3⟩, ⟨25610,.neighbor⟩, ⟨25611,.truncation 3⟩, ⟨25910,.neighbor⟩, ⟨29892,.truncation 1⟩, ⟨30292,.neighbor⟩, ⟨30355,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23590,.truncation 4⟩, ⟨27669,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33315,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25609,.truncation 3⟩, ⟨25610,.neighbor⟩, ⟨25611,.truncation 3⟩, ⟨25910,.neighbor⟩, ⟨29892,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23573,.truncation 4⟩, ⟨27669,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25599,.truncation 3⟩, ⟨25600,.neighbor⟩, ⟨25601,.truncation 3⟩, ⟨25910,.neighbor⟩, ⟨29892,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage623

namespace Stage624

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23648,.truncation 4⟩, ⟨28130,.truncation 2⟩, ⟨31714,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25906,.truncation 3⟩, ⟨30290,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23640,.truncation 4⟩, ⟨27667,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32514,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25607,.truncation 3⟩, ⟨25608,.neighbor⟩, ⟨25609,.truncation 3⟩, ⟨25906,.neighbor⟩, ⟨29890,.truncation 1⟩, ⟨30290,.neighbor⟩, ⟨30354,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23633,.truncation 4⟩, ⟨27667,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33314,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25605,.truncation 3⟩, ⟨25606,.neighbor⟩, ⟨25607,.truncation 3⟩, ⟨25906,.neighbor⟩, ⟨29890,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23626,.truncation 4⟩, ⟨27667,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25597,.truncation 3⟩, ⟨25906,.neighbor⟩, ⟨29890,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage624

private def plans : List Plan := [⟨Stage623.overrides,Stage623.pieces⟩, ⟨Stage624.overrides,Stage624.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 624 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2223 (ordinaryHeadBands% 2223,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 622 Rebate800OrdinaryScanReads620To622.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 622<headSlot k) (high : headSlot k≤624) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 623 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 624 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 623=2223 by decide +kernel] at lower
  rw [show firstHeadScore 624=2224 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2223≤k := lower.trans starts
  have beforeEnd : k<2232 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 622 624
    Rebate800OrdinaryScanReads620To622.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads622To624

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads624To626

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage625

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23647,.truncation 4⟩, ⟨28128,.truncation 2⟩, ⟨31713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25903,.truncation 3⟩, ⟨30288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23641,.truncation 4⟩, ⟨27663,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25603,.truncation 3⟩, ⟨25903,.neighbor⟩, ⟨29887,.truncation 1⟩, ⟨30288,.neighbor⟩, ⟨30352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23635,.truncation 4⟩, ⟨27663,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25603,.truncation 3⟩, ⟨25903,.neighbor⟩, ⟨29887,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23628,.truncation 4⟩, ⟨27663,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25589,.truncation 3⟩, ⟨25903,.neighbor⟩, ⟨29887,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage625

namespace Stage626

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23629,.truncation 4⟩, ⟨28125,.truncation 2⟩, ⟨31712,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25900,.truncation 3⟩, ⟨30286,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23620,.truncation 4⟩, ⟨27660,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32512,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25601,.truncation 3⟩, ⟨25900,.neighbor⟩, ⟨29885,.truncation 1⟩, ⟨30286,.neighbor⟩, ⟨30351,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23611,.truncation 4⟩, ⟨27660,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33312,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25601,.truncation 3⟩, ⟨25900,.neighbor⟩, ⟨29885,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23599,.truncation 4⟩, ⟨27660,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25586,.truncation 3⟩, ⟨25900,.neighbor⟩, ⟨29885,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage626

private def plans : List Plan := [⟨Stage625.overrides,Stage625.pieces⟩, ⟨Stage626.overrides,Stage626.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 626 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2225 (ordinaryHeadBands% 2225,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 624 Rebate800OrdinaryScanReads622To624.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 624<headSlot k) (high : headSlot k≤626) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 625 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 626 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 625=2225 by decide +kernel] at lower
  rw [show firstHeadScore 626=2226 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2225≤k := lower.trans starts
  have beforeEnd : k<2234 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 624 626
    Rebate800OrdinaryScanReads622To624.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads624To626

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads626To628

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage627

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23635,.truncation 4⟩, ⟨28123,.truncation 2⟩, ⟨31711,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25896,.truncation 3⟩, ⟨30284,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23628,.truncation 4⟩, ⟨27657,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32511,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25597,.truncation 3⟩, ⟨25896,.neighbor⟩, ⟨29883,.truncation 1⟩, ⟨30284,.neighbor⟩, ⟨30349,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23621,.truncation 4⟩, ⟨27657,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33311,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25597,.truncation 3⟩, ⟨25896,.neighbor⟩, ⟨29883,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23614,.truncation 4⟩, ⟨27657,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25579,.truncation 3⟩, ⟨25580,.neighbor⟩, ⟨25581,.truncation 3⟩, ⟨25896,.neighbor⟩, ⟨29883,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage627

namespace Stage628

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23611,.truncation 4⟩, ⟨28120,.truncation 2⟩, ⟨31710,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25893,.truncation 3⟩, ⟨30282,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23600,.truncation 4⟩, ⟨27655,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32510,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25593,.truncation 3⟩, ⟨25596,.neighbor⟩, ⟨25597,.truncation 3⟩, ⟨25893,.neighbor⟩, ⟨29882,.truncation 1⟩, ⟨30282,.neighbor⟩, ⟨30348,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23584,.truncation 4⟩, ⟨27655,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33310,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25593,.truncation 3⟩, ⟨25893,.neighbor⟩, ⟨29882,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23570,.truncation 4⟩, ⟨27655,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25577,.truncation 3⟩, ⟨25580,.neighbor⟩, ⟨25581,.truncation 3⟩, ⟨25893,.neighbor⟩, ⟨29882,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage628

private def plans : List Plan := [⟨Stage627.overrides,Stage627.pieces⟩, ⟨Stage628.overrides,Stage628.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 628 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2227 (ordinaryHeadBands% 2227,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 626 Rebate800OrdinaryScanReads624To626.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 626<headSlot k) (high : headSlot k≤628) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 627 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 628 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 627=2227 by decide +kernel] at lower
  rw [show firstHeadScore 628=2228 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2227≤k := lower.trans starts
  have beforeEnd : k<2236 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 626 628
    Rebate800OrdinaryScanReads624To626.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads626To628

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads628To630

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage629

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23623,.truncation 4⟩, ⟨28118,.truncation 2⟩, ⟨31709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25889,.truncation 3⟩, ⟨30280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23615,.truncation 4⟩, ⟨27652,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25589,.truncation 3⟩, ⟨25889,.neighbor⟩, ⟨29880,.truncation 1⟩, ⟨30280,.neighbor⟩, ⟨30346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23607,.truncation 4⟩, ⟨27652,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25586,.truncation 3⟩, ⟨25587,.neighbor⟩, ⟨25589,.truncation 3⟩, ⟨25889,.neighbor⟩, ⟨29880,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23599,.truncation 4⟩, ⟨27652,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25575,.truncation 3⟩, ⟨25889,.neighbor⟩, ⟨29880,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage629

namespace Stage630

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23590,.truncation 4⟩, ⟨28116,.truncation 2⟩, ⟨31708,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25886,.truncation 3⟩, ⟨30278,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23571,.truncation 4⟩, ⟨27649,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32508,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25586,.truncation 3⟩, ⟨25886,.neighbor⟩, ⟨29878,.truncation 1⟩, ⟨30278,.neighbor⟩, ⟨30346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23553,.truncation 4⟩, ⟨27649,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33308,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25586,.truncation 3⟩, ⟨25886,.neighbor⟩, ⟨29878,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23535,.truncation 4⟩, ⟨27649,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25573,.truncation 3⟩, ⟨25574,.neighbor⟩, ⟨25575,.truncation 3⟩, ⟨25886,.neighbor⟩, ⟨29878,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage630

private def plans : List Plan := [⟨Stage629.overrides,Stage629.pieces⟩, ⟨Stage630.overrides,Stage630.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 630 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2229 (ordinaryHeadBands% 2229,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 628 Rebate800OrdinaryScanReads626To628.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 628<headSlot k) (high : headSlot k≤630) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 629 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 630 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 629=2229 by decide +kernel] at lower
  rw [show firstHeadScore 630=2230 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2229≤k := lower.trans starts
  have beforeEnd : k<2238 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 628 630
    Rebate800OrdinaryScanReads626To628.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads628To630

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads630To632

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage631

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23627,.truncation 4⟩, ⟨28114,.truncation 2⟩, ⟨31707,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25883,.truncation 3⟩, ⟨30276,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23621,.truncation 4⟩, ⟨27646,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32507,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25579,.truncation 3⟩, ⟨25580,.neighbor⟩, ⟨25581,.truncation 3⟩, ⟨25883,.neighbor⟩, ⟨29876,.truncation 1⟩, ⟨30276,.neighbor⟩, ⟨30344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23615,.truncation 4⟩, ⟨27646,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33307,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25577,.truncation 3⟩, ⟨25578,.neighbor⟩, ⟨25579,.truncation 3⟩, ⟨25580,.neighbor⟩, ⟨25581,.truncation 3⟩, ⟨25883,.neighbor⟩, ⟨29876,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23610,.truncation 4⟩, ⟨27646,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25569,.truncation 3⟩, ⟨25883,.neighbor⟩, ⟨29876,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage631

namespace Stage632

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23604,.truncation 4⟩, ⟨28111,.truncation 2⟩, ⟨31706,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25879,.truncation 3⟩, ⟨30274,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23595,.truncation 4⟩, ⟨27643,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32506,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25577,.truncation 3⟩, ⟨25879,.neighbor⟩, ⟨29874,.truncation 1⟩, ⟨30274,.neighbor⟩, ⟨30342,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23586,.truncation 4⟩, ⟨27643,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33306,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25577,.truncation 3⟩, ⟨25879,.neighbor⟩, ⟨29874,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23576,.truncation 4⟩, ⟨27643,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25562,.truncation 3⟩, ⟨25563,.neighbor⟩, ⟨25565,.truncation 3⟩, ⟨25879,.neighbor⟩, ⟨29874,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage632

private def plans : List Plan := [⟨Stage631.overrides,Stage631.pieces⟩, ⟨Stage632.overrides,Stage632.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 632 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2231 (ordinaryHeadBands% 2231,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 630 Rebate800OrdinaryScanReads628To630.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 630<headSlot k) (high : headSlot k≤632) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 631 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 632 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 631=2231 by decide +kernel] at lower
  rw [show firstHeadScore 632=2232 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2231≤k := lower.trans starts
  have beforeEnd : k<2240 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 630 632
    Rebate800OrdinaryScanReads628To630.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads630To632

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads632To634

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage633

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23589,.truncation 4⟩, ⟨28109,.truncation 2⟩, ⟨31705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25876,.truncation 3⟩, ⟨30272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23578,.truncation 4⟩, ⟨27640,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25575,.truncation 3⟩, ⟨25876,.neighbor⟩, ⟨29872,.truncation 1⟩, ⟨30272,.neighbor⟩, ⟨30341,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23564,.truncation 4⟩, ⟨27640,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25575,.truncation 3⟩, ⟨25876,.neighbor⟩, ⟨29872,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23549,.truncation 4⟩, ⟨27640,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25558,.truncation 3⟩, ⟨25559,.neighbor⟩, ⟨25561,.truncation 3⟩, ⟨25876,.neighbor⟩, ⟨29872,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage633

namespace Stage634

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23609,.truncation 4⟩, ⟨28106,.truncation 2⟩, ⟨31704,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25872,.truncation 3⟩, ⟨30270,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23603,.truncation 4⟩, ⟨27637,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32504,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25571,.truncation 3⟩, ⟨25572,.neighbor⟩, ⟨25573,.truncation 3⟩, ⟨25872,.neighbor⟩, ⟨29870,.truncation 1⟩, ⟨30270,.neighbor⟩, ⟨30340,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23596,.truncation 4⟩, ⟨27637,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33304,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25570,.truncation 3⟩, ⟨25572,.neighbor⟩, ⟨25573,.truncation 3⟩, ⟨25872,.neighbor⟩, ⟨29870,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23590,.truncation 4⟩, ⟨27637,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25554,.truncation 3⟩, ⟨25872,.neighbor⟩, ⟨29870,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage634

private def plans : List Plan := [⟨Stage633.overrides,Stage633.pieces⟩, ⟨Stage634.overrides,Stage634.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 634 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2233 (ordinaryHeadBands% 2233,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 632 Rebate800OrdinaryScanReads630To632.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 632<headSlot k) (high : headSlot k≤634) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 633 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 634 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 633=2233 by decide +kernel] at lower
  rw [show firstHeadScore 634=2234 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2233≤k := lower.trans starts
  have beforeEnd : k<2242 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 632 634
    Rebate800OrdinaryScanReads630To632.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads632To634

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads634To636

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage635

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23605,.truncation 4⟩, ⟨28104,.truncation 2⟩, ⟨31703,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25869,.truncation 3⟩, ⟨30268,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23599,.truncation 4⟩, ⟨27634,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32503,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25565,.truncation 3⟩, ⟨25566,.neighbor⟩, ⟨25568,.truncation 3⟩, ⟨25869,.neighbor⟩, ⟨29868,.truncation 1⟩, ⟨30268,.neighbor⟩, ⟨30338,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23593,.truncation 4⟩, ⟨27634,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33303,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25562,.truncation 3⟩, ⟨25563,.neighbor⟩, ⟨25565,.truncation 3⟩, ⟨25566,.neighbor⟩, ⟨25568,.truncation 3⟩, ⟨25869,.neighbor⟩, ⟨29868,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23587,.truncation 4⟩, ⟨27634,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25549,.truncation 3⟩, ⟨25551,.neighbor⟩, ⟨25552,.truncation 3⟩, ⟨25869,.neighbor⟩, ⟨29868,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage635

namespace Stage636

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23550,.truncation 4⟩, ⟨28102,.truncation 2⟩, ⟨31702,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25866,.truncation 3⟩, ⟨30266,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23529,.truncation 4⟩, ⟨27631,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32502,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25562,.truncation 3⟩, ⟨25563,.neighbor⟩, ⟨25565,.truncation 3⟩, ⟨25866,.neighbor⟩, ⟨29866,.truncation 1⟩, ⟨30266,.neighbor⟩, ⟨30337,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23508,.truncation 4⟩, ⟨27631,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33302,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25562,.truncation 3⟩, ⟨25563,.neighbor⟩, ⟨25565,.truncation 3⟩, ⟨25866,.neighbor⟩, ⟨29866,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23487,.truncation 4⟩, ⟨27631,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25549,.truncation 3⟩, ⟨25866,.neighbor⟩, ⟨29866,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage636

private def plans : List Plan := [⟨Stage635.overrides,Stage635.pieces⟩, ⟨Stage636.overrides,Stage636.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 636 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2235 (ordinaryHeadBands% 2235,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 634 Rebate800OrdinaryScanReads632To634.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 634<headSlot k) (high : headSlot k≤636) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 635 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 636 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 635=2235 by decide +kernel] at lower
  rw [show firstHeadScore 636=2236 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2235≤k := lower.trans starts
  have beforeEnd : k<2244 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 634 636
    Rebate800OrdinaryScanReads632To634.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads634To636

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads636To638

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage637

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23588,.truncation 4⟩, ⟨28099,.truncation 2⟩, ⟨31701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25862,.truncation 3⟩, ⟨30264,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23581,.truncation 4⟩, ⟨27628,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25556,.truncation 3⟩, ⟨25557,.neighbor⟩, ⟨25558,.truncation 3⟩, ⟨25559,.neighbor⟩, ⟨25560,.truncation 3⟩, ⟨25862,.neighbor⟩, ⟨29864,.truncation 1⟩, ⟨30264,.neighbor⟩, ⟨30336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23573,.truncation 4⟩, ⟨27628,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25556,.truncation 3⟩, ⟨25557,.neighbor⟩, ⟨25558,.truncation 3⟩, ⟨25862,.neighbor⟩, ⟨29864,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23565,.truncation 4⟩, ⟨27628,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25542,.truncation 3⟩, ⟨25543,.neighbor⟩, ⟨25546,.truncation 3⟩, ⟨25862,.neighbor⟩, ⟨29864,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage637

namespace Stage638

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23584,.truncation 4⟩, ⟨28097,.truncation 2⟩, ⟨31700,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25859,.truncation 3⟩, ⟨30262,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23575,.truncation 4⟩, ⟨27625,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32500,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25554,.truncation 3⟩, ⟨25859,.neighbor⟩, ⟨29862,.truncation 1⟩, ⟨30262,.neighbor⟩, ⟨30334,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23568,.truncation 4⟩, ⟨27625,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33300,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25554,.truncation 3⟩, ⟨25859,.neighbor⟩, ⟨29862,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23560,.truncation 4⟩, ⟨27625,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25542,.truncation 3⟩, ⟨25859,.neighbor⟩, ⟨29862,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage638

private def plans : List Plan := [⟨Stage637.overrides,Stage637.pieces⟩, ⟨Stage638.overrides,Stage638.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 638 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2237 (ordinaryHeadBands% 2237,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 636 Rebate800OrdinaryScanReads634To636.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 636<headSlot k) (high : headSlot k≤638) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 637 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 638 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 637=2237 by decide +kernel] at lower
  rw [show firstHeadScore 638=2238 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2237≤k := lower.trans starts
  have beforeEnd : k<2246 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 636 638
    Rebate800OrdinaryScanReads634To636.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads636To638

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads638To640

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage639

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23578,.truncation 4⟩, ⟨28095,.truncation 2⟩, ⟨31699,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25856,.truncation 3⟩, ⟨30260,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23570,.truncation 4⟩, ⟨27622,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32499,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25552,.truncation 3⟩, ⟨25553,.neighbor⟩, ⟨25554,.truncation 3⟩, ⟨25856,.neighbor⟩, ⟨29860,.truncation 1⟩, ⟨30260,.neighbor⟩, ⟨30333,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23562,.truncation 4⟩, ⟨27622,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33299,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25549,.truncation 3⟩, ⟨25551,.neighbor⟩, ⟨25552,.truncation 3⟩, ⟨25856,.neighbor⟩, ⟨29860,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23554,.truncation 4⟩, ⟨27622,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25538,.truncation 3⟩, ⟨25856,.neighbor⟩, ⟨29860,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage639

namespace Stage640

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23572,.truncation 4⟩, ⟨28092,.truncation 2⟩, ⟨31698,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25852,.truncation 3⟩, ⟨30258,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23563,.truncation 4⟩, ⟨27619,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32498,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25549,.truncation 3⟩, ⟨25852,.neighbor⟩, ⟨29858,.truncation 1⟩, ⟨30258,.neighbor⟩, ⟨30332,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23554,.truncation 4⟩, ⟨27619,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33298,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25546,.truncation 3⟩, ⟨25547,.neighbor⟩, ⟨25549,.truncation 3⟩, ⟨25852,.neighbor⟩, ⟨29858,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23546,.truncation 4⟩, ⟨27619,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25534,.truncation 3⟩, ⟨25537,.neighbor⟩, ⟨25538,.truncation 3⟩, ⟨25852,.neighbor⟩, ⟨29858,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage640

private def plans : List Plan := [⟨Stage639.overrides,Stage639.pieces⟩, ⟨Stage640.overrides,Stage640.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 640 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2239 (ordinaryHeadBands% 2239,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 638 Rebate800OrdinaryScanReads636To638.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 638<headSlot k) (high : headSlot k≤640) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 639 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 640 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 639=2239 by decide +kernel] at lower
  rw [show firstHeadScore 640=2240 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2239≤k := lower.trans starts
  have beforeEnd : k<2248 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 638 640
    Rebate800OrdinaryScanReads636To638.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads638To640

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads640To642

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage641

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23578,.truncation 4⟩, ⟨28090,.truncation 2⟩, ⟨31697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25849,.truncation 3⟩, ⟨30256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23572,.truncation 4⟩, ⟨27616,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25542,.truncation 3⟩, ⟨25543,.neighbor⟩, ⟨25544,.truncation 3⟩, ⟨25545,.neighbor⟩, ⟨25546,.truncation 3⟩, ⟨25849,.neighbor⟩, ⟨29856,.truncation 1⟩, ⟨30256,.neighbor⟩, ⟨30330,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23565,.truncation 4⟩, ⟨27616,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25542,.truncation 3⟩, ⟨25543,.neighbor⟩, ⟨25544,.truncation 3⟩, ⟨25545,.neighbor⟩, ⟨25546,.truncation 3⟩, ⟨25849,.neighbor⟩, ⟨29856,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23559,.truncation 4⟩, ⟨27616,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25531,.truncation 3⟩, ⟨25532,.neighbor⟩, ⟨25534,.truncation 3⟩, ⟨25849,.neighbor⟩, ⟨29856,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage641

namespace Stage642

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23563,.truncation 4⟩, ⟨28088,.truncation 2⟩, ⟨31696,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25846,.truncation 3⟩, ⟨30254,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23554,.truncation 4⟩, ⟨27613,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32496,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25539,.truncation 3⟩, ⟨25541,.neighbor⟩, ⟨25542,.truncation 3⟩, ⟨25846,.neighbor⟩, ⟨29854,.truncation 1⟩, ⟨30254,.neighbor⟩, ⟨30329,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23546,.truncation 4⟩, ⟨27613,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33296,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25538,.truncation 3⟩, ⟨25846,.neighbor⟩, ⟨29854,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23538,.truncation 4⟩, ⟨27613,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25526,.truncation 3⟩, ⟨25527,.neighbor⟩, ⟨25528,.truncation 3⟩, ⟨25529,.neighbor⟩, ⟨25530,.truncation 3⟩, ⟨25846,.neighbor⟩, ⟨29854,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage642

private def plans : List Plan := [⟨Stage641.overrides,Stage641.pieces⟩, ⟨Stage642.overrides,Stage642.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 642 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2241 (ordinaryHeadBands% 2241,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 640 Rebate800OrdinaryScanReads638To640.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 640<headSlot k) (high : headSlot k≤642) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 641 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 642 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 641=2241 by decide +kernel] at lower
  rw [show firstHeadScore 642=2242 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2241≤k := lower.trans starts
  have beforeEnd : k<2250 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 640 642
    Rebate800OrdinaryScanReads638To640.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads640To642

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads642To644

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage643

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23545,.truncation 4⟩, ⟨28085,.truncation 2⟩, ⟨31695,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25842,.truncation 3⟩, ⟨30252,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23534,.truncation 4⟩, ⟨27610,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32495,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25538,.truncation 3⟩, ⟨25842,.neighbor⟩, ⟨29852,.truncation 1⟩, ⟨30252,.neighbor⟩, ⟨30328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23523,.truncation 4⟩, ⟨27610,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33295,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25536,.truncation 3⟩, ⟨25537,.neighbor⟩, ⟨25538,.truncation 3⟩, ⟨25842,.neighbor⟩, ⟨29852,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23508,.truncation 4⟩, ⟨27610,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25526,.truncation 3⟩, ⟨25842,.neighbor⟩, ⟨29852,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage643

namespace Stage644

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23556,.truncation 4⟩, ⟨28083,.truncation 2⟩, ⟨31694,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25839,.truncation 3⟩, ⟨30250,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23548,.truncation 4⟩, ⟨27607,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32494,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25534,.truncation 3⟩, ⟨25537,.neighbor⟩, ⟨25538,.truncation 3⟩, ⟨25839,.neighbor⟩, ⟨29850,.truncation 1⟩, ⟨30250,.neighbor⟩, ⟨30326,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23540,.truncation 4⟩, ⟨27607,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33294,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25534,.truncation 3⟩, ⟨25537,.neighbor⟩, ⟨25538,.truncation 3⟩, ⟨25839,.neighbor⟩, ⟨29850,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23531,.truncation 4⟩, ⟨27607,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25523,.truncation 3⟩, ⟨25524,.neighbor⟩, ⟨25526,.truncation 3⟩, ⟨25839,.neighbor⟩, ⟨29850,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage644

private def plans : List Plan := [⟨Stage643.overrides,Stage643.pieces⟩, ⟨Stage644.overrides,Stage644.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 644 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2243 (ordinaryHeadBands% 2243,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 642 Rebate800OrdinaryScanReads640To642.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 642<headSlot k) (high : headSlot k≤644) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 643 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 644 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 643=2243 by decide +kernel] at lower
  rw [show firstHeadScore 644=2244 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2243≤k := lower.trans starts
  have beforeEnd : k<2252 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 642 644
    Rebate800OrdinaryScanReads640To642.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads642To644

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads644To646

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage645

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23548,.truncation 4⟩, ⟨28081,.truncation 2⟩, ⟨31693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25836,.truncation 3⟩, ⟨30248,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23539,.truncation 4⟩, ⟨27604,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25531,.truncation 3⟩, ⟨25532,.neighbor⟩, ⟨25534,.truncation 3⟩, ⟨25836,.neighbor⟩, ⟨29848,.truncation 1⟩, ⟨30248,.neighbor⟩, ⟨30325,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23530,.truncation 4⟩, ⟨27604,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25531,.truncation 3⟩, ⟨25532,.neighbor⟩, ⟨25534,.truncation 3⟩, ⟨25836,.neighbor⟩, ⟨29848,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23521,.truncation 4⟩, ⟨27604,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25519,.truncation 3⟩, ⟨25520,.neighbor⟩, ⟨25522,.truncation 3⟩, ⟨25836,.neighbor⟩, ⟨29848,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage645

namespace Stage646

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23539,.truncation 4⟩, ⟨28078,.truncation 2⟩, ⟨31692,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25832,.truncation 3⟩, ⟨30246,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23530,.truncation 4⟩, ⟨27601,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32492,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25530,.truncation 3⟩, ⟨25832,.neighbor⟩, ⟨29846,.truncation 1⟩, ⟨30246,.neighbor⟩, ⟨30324,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23520,.truncation 4⟩, ⟨27601,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33292,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25528,.truncation 3⟩, ⟨25529,.neighbor⟩, ⟨25530,.truncation 3⟩, ⟨25832,.neighbor⟩, ⟨29846,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23510,.truncation 4⟩, ⟨27601,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25517,.truncation 3⟩, ⟨25832,.neighbor⟩, ⟨29846,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage646

private def plans : List Plan := [⟨Stage645.overrides,Stage645.pieces⟩, ⟨Stage646.overrides,Stage646.pieces⟩]

def packed := Rebate800OrdinaryBoundary646.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2245 (ordinaryHeadBands% 2245,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 644 Rebate800OrdinaryScanReads642To644.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 644<headSlot k) (high : headSlot k≤646) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 645 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 646 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 645=2245 by decide +kernel] at lower
  rw [show firstHeadScore 646=2246 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2245≤k := lower.trans starts
  have beforeEnd : k<2254 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 644 646
    Rebate800OrdinaryScanReads642To644.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads644To646

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch614To646

theorem certified : Rebate800StageReads.CertifiedBlock 25000 614 646 Rebate800OrdinaryBoundary614.packed Rebate800OrdinaryBoundary646.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads614To616.block).append Rebate800OrdinaryScanReads616To618.block).append Rebate800OrdinaryScanReads618To620.block).append Rebate800OrdinaryScanReads620To622.block).append Rebate800OrdinaryScanReads622To624.block).append Rebate800OrdinaryScanReads624To626.block).append Rebate800OrdinaryScanReads626To628.block).append Rebate800OrdinaryScanReads628To630.block).append Rebate800OrdinaryScanReads630To632.block).append Rebate800OrdinaryScanReads632To634.block).append Rebate800OrdinaryScanReads634To636.block).append Rebate800OrdinaryScanReads636To638.block).append Rebate800OrdinaryScanReads638To640.block).append Rebate800OrdinaryScanReads640To642.block).append Rebate800OrdinaryScanReads642To644.block).append Rebate800OrdinaryScanReads644To646.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch614To646
