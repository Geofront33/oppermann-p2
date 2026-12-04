import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary646
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary678

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads646To648

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage647

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23542,.truncation 4⟩, ⟨28076,.truncation 2⟩, ⟨31691,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25829,.truncation 3⟩, ⟨30244,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23534,.truncation 4⟩, ⟨27598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32491,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25526,.truncation 3⟩, ⟨25527,.neighbor⟩, ⟨25528,.truncation 3⟩, ⟨25829,.neighbor⟩, ⟨29844,.truncation 1⟩, ⟨30244,.neighbor⟩, ⟨30322,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23526,.truncation 4⟩, ⟨27598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33291,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25526,.truncation 3⟩, ⟨25829,.neighbor⟩, ⟨29844,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23517,.truncation 4⟩, ⟨27598,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25511,.truncation 3⟩, ⟨25513,.neighbor⟩, ⟨25514,.truncation 3⟩, ⟨25829,.neighbor⟩, ⟨29844,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage647

namespace Stage648

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23542,.truncation 4⟩, ⟨28074,.truncation 2⟩, ⟨31690,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25826,.truncation 3⟩, ⟨30242,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23535,.truncation 4⟩, ⟨27595,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32490,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25526,.truncation 3⟩, ⟨25826,.neighbor⟩, ⟨29842,.truncation 1⟩, ⟨30242,.neighbor⟩, ⟨30321,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23528,.truncation 4⟩, ⟨27595,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33290,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25523,.truncation 3⟩, ⟨25524,.neighbor⟩, ⟨25526,.truncation 3⟩, ⟨25826,.neighbor⟩, ⟨29842,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23520,.truncation 4⟩, ⟨27595,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25506,.truncation 3⟩, ⟨25508,.neighbor⟩, ⟨25509,.truncation 3⟩, ⟨25826,.neighbor⟩, ⟨29842,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage648

private def plans : List Plan := [⟨Stage647.overrides,Stage647.pieces⟩, ⟨Stage648.overrides,Stage648.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 648 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2247 (ordinaryHeadBands% 2247,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 646 Rebate800OrdinaryBoundary646.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 646<headSlot k) (high : headSlot k≤648) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 647 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 648 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 647=2247 by decide +kernel] at lower
  rw [show firstHeadScore 648=2248 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2247≤k := lower.trans starts
  have beforeEnd : k<2256 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 646 648
    Rebate800OrdinaryBoundary646.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads646To648

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads648To650

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage649

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23520,.truncation 4⟩, ⟨28071,.truncation 2⟩, ⟨31689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25822,.truncation 3⟩, ⟨30240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23509,.truncation 4⟩, ⟨27592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25522,.truncation 3⟩, ⟨25822,.neighbor⟩, ⟨29840,.truncation 1⟩, ⟨30240,.neighbor⟩, ⟨30320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23497,.truncation 4⟩, ⟨27592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25519,.truncation 3⟩, ⟨25520,.neighbor⟩, ⟨25522,.truncation 3⟩, ⟨25822,.neighbor⟩, ⟨29840,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23484,.truncation 4⟩, ⟨27592,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25502,.truncation 3⟩, ⟨25503,.neighbor⟩, ⟨25506,.truncation 3⟩, ⟨25822,.neighbor⟩, ⟨29840,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage649

namespace Stage650

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23527,.truncation 4⟩, ⟨28069,.truncation 2⟩, ⟨31688,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25819,.truncation 3⟩, ⟨30238,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23518,.truncation 4⟩, ⟨27589,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32488,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25518,.truncation 3⟩, ⟨25819,.neighbor⟩, ⟨29838,.truncation 1⟩, ⟨30238,.neighbor⟩, ⟨30318,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23510,.truncation 4⟩, ⟨27589,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33288,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25517,.truncation 3⟩, ⟨25819,.neighbor⟩, ⟨29838,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23501,.truncation 4⟩, ⟨27589,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25498,.truncation 3⟩, ⟨25499,.neighbor⟩, ⟨25501,.truncation 3⟩, ⟨25505,.neighbor⟩, ⟨25506,.truncation 3⟩, ⟨25819,.neighbor⟩, ⟨29838,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage650

private def plans : List Plan := [⟨Stage649.overrides,Stage649.pieces⟩, ⟨Stage650.overrides,Stage650.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 650 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2249 (ordinaryHeadBands% 2249,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 648 Rebate800OrdinaryScanReads646To648.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 648<headSlot k) (high : headSlot k≤650) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 649 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 650 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 649=2249 by decide +kernel] at lower
  rw [show firstHeadScore 650=2250 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2249≤k := lower.trans starts
  have beforeEnd : k<2258 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 648 650
    Rebate800OrdinaryScanReads646To648.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads648To650

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads650To652

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage651

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23525,.truncation 4⟩, ⟨28067,.truncation 2⟩, ⟨31687,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25816,.truncation 3⟩, ⟨30236,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23517,.truncation 4⟩, ⟨27586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32487,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25511,.truncation 3⟩, ⟨25512,.neighbor⟩, ⟨25514,.truncation 3⟩, ⟨25816,.neighbor⟩, ⟨29836,.truncation 1⟩, ⟨30236,.neighbor⟩, ⟨30317,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23509,.truncation 4⟩, ⟨27586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33287,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25511,.truncation 3⟩, ⟨25513,.neighbor⟩, ⟨25514,.truncation 3⟩, ⟨25816,.neighbor⟩, ⟨29836,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23500,.truncation 4⟩, ⟨27586,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25494,.truncation 3⟩, ⟨25495,.neighbor⟩, ⟨25496,.truncation 3⟩, ⟨25497,.neighbor⟩, ⟨25498,.truncation 3⟩, ⟨25816,.neighbor⟩, ⟨29836,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage651

namespace Stage652

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23521,.truncation 4⟩, ⟨28064,.truncation 2⟩, ⟨31686,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25812,.truncation 3⟩, ⟨30234,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23513,.truncation 4⟩, ⟨27583,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32486,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25506,.truncation 3⟩, ⟨25507,.neighbor⟩, ⟨25509,.truncation 3⟩, ⟨25812,.neighbor⟩, ⟨29834,.truncation 1⟩, ⟨30234,.neighbor⟩, ⟨30315,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23505,.truncation 4⟩, ⟨27583,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33286,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25506,.truncation 3⟩, ⟨25507,.neighbor⟩, ⟨25509,.truncation 3⟩, ⟨25812,.neighbor⟩, ⟨29834,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23497,.truncation 4⟩, ⟨27583,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25492,.truncation 3⟩, ⟨25812,.neighbor⟩, ⟨29834,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage652

private def plans : List Plan := [⟨Stage651.overrides,Stage651.pieces⟩, ⟨Stage652.overrides,Stage652.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 652 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2251 (ordinaryHeadBands% 2251,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 650 Rebate800OrdinaryScanReads648To650.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 650<headSlot k) (high : headSlot k≤652) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 651 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 652 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 651=2251 by decide +kernel] at lower
  rw [show firstHeadScore 652=2252 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2251≤k := lower.trans starts
  have beforeEnd : k<2260 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 650 652
    Rebate800OrdinaryScanReads648To650.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads650To652

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads652To654

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage653

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23515,.truncation 4⟩, ⟨28061,.truncation 2⟩, ⟨31685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25809,.truncation 3⟩, ⟨30232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23506,.truncation 4⟩, ⟨27580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25502,.truncation 3⟩, ⟨25503,.neighbor⟩, ⟨25506,.truncation 3⟩, ⟨25809,.neighbor⟩, ⟨29832,.truncation 1⟩, ⟨30232,.neighbor⟩, ⟨30314,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23497,.truncation 4⟩, ⟨27580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25502,.truncation 3⟩, ⟨25503,.neighbor⟩, ⟨25506,.truncation 3⟩, ⟨25809,.neighbor⟩, ⟨29832,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23489,.truncation 4⟩, ⟨27580,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25488,.truncation 3⟩, ⟨25489,.neighbor⟩, ⟨25490,.truncation 3⟩, ⟨25809,.neighbor⟩, ⟨29832,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage653

namespace Stage654

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23507,.truncation 4⟩, ⟨28059,.truncation 2⟩, ⟨31684,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25805,.truncation 3⟩, ⟨30230,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23498,.truncation 4⟩, ⟨27577,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32484,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25501,.truncation 3⟩, ⟨25505,.neighbor⟩, ⟨25506,.truncation 3⟩, ⟨25805,.neighbor⟩, ⟨29830,.truncation 1⟩, ⟨30230,.neighbor⟩, ⟨30312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23488,.truncation 4⟩, ⟨27577,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33284,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25498,.truncation 3⟩, ⟨25499,.neighbor⟩, ⟨25501,.truncation 3⟩, ⟨25505,.neighbor⟩, ⟨25506,.truncation 3⟩, ⟨25805,.neighbor⟩, ⟨29830,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23479,.truncation 4⟩, ⟨27577,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25486,.truncation 3⟩, ⟨25805,.neighbor⟩, ⟨29830,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage654

private def plans : List Plan := [⟨Stage653.overrides,Stage653.pieces⟩, ⟨Stage654.overrides,Stage654.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 654 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2253 (ordinaryHeadBands% 2253,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 652 Rebate800OrdinaryScanReads650To652.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 652<headSlot k) (high : headSlot k≤654) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 653 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 654 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 653=2253 by decide +kernel] at lower
  rw [show firstHeadScore 654=2254 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2253≤k := lower.trans starts
  have beforeEnd : k<2262 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 652 654
    Rebate800OrdinaryScanReads650To652.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads652To654

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads654To656

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage655

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23495,.truncation 4⟩, ⟨28057,.truncation 2⟩, ⟨31683,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25802,.truncation 3⟩, ⟨30228,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23484,.truncation 4⟩, ⟨27574,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32483,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25498,.truncation 3⟩, ⟨25802,.neighbor⟩, ⟨29828,.truncation 1⟩, ⟨30228,.neighbor⟩, ⟨30311,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23473,.truncation 4⟩, ⟨27574,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33283,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25498,.truncation 3⟩, ⟨25802,.neighbor⟩, ⟨29828,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23461,.truncation 4⟩, ⟨27574,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25482,.truncation 3⟩, ⟨25484,.neighbor⟩, ⟨25486,.truncation 3⟩, ⟨25802,.neighbor⟩, ⟨29828,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage655

namespace Stage656

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23509,.truncation 4⟩, ⟨28054,.truncation 2⟩, ⟨31682,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25799,.truncation 3⟩, ⟨30226,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23502,.truncation 4⟩, ⟨27571,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32482,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25493,.truncation 3⟩, ⟨25495,.neighbor⟩, ⟨25496,.truncation 3⟩, ⟨25497,.neighbor⟩, ⟨25498,.truncation 3⟩, ⟨25799,.neighbor⟩, ⟨29826,.truncation 1⟩, ⟨30226,.neighbor⟩, ⟨30310,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23494,.truncation 4⟩, ⟨27571,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33282,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25492,.truncation 3⟩, ⟨25799,.neighbor⟩, ⟨29826,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23487,.truncation 4⟩, ⟨27571,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25480,.truncation 3⟩, ⟨25799,.neighbor⟩, ⟨29826,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage656

private def plans : List Plan := [⟨Stage655.overrides,Stage655.pieces⟩, ⟨Stage656.overrides,Stage656.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 656 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2255 (ordinaryHeadBands% 2255,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 654 Rebate800OrdinaryScanReads652To654.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 654<headSlot k) (high : headSlot k≤656) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 655 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 656 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 655=2255 by decide +kernel] at lower
  rw [show firstHeadScore 656=2256 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2255≤k := lower.trans starts
  have beforeEnd : k<2264 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 654 656
    Rebate800OrdinaryScanReads652To654.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads654To656

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads656To658

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage657

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23480,.truncation 4⟩, ⟨28052,.truncation 2⟩, ⟨31681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25795,.truncation 3⟩, ⟨30224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23468,.truncation 4⟩, ⟨27568,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25490,.truncation 3⟩, ⟨25795,.neighbor⟩, ⟨29825,.truncation 1⟩, ⟨30224,.neighbor⟩, ⟨30309,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23456,.truncation 4⟩, ⟨27568,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25490,.truncation 3⟩, ⟨25795,.neighbor⟩, ⟨29825,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23441,.truncation 4⟩, ⟨27568,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25474,.truncation 3⟩, ⟨25477,.neighbor⟩, ⟨25478,.truncation 3⟩, ⟨25795,.neighbor⟩, ⟨29825,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage657

namespace Stage658

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23485,.truncation 4⟩, ⟨28050,.truncation 2⟩, ⟨31680,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25792,.truncation 3⟩, ⟨30222,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23474,.truncation 4⟩, ⟨27566,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32480,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25488,.truncation 3⟩, ⟨25489,.neighbor⟩, ⟨25490,.truncation 3⟩, ⟨25792,.neighbor⟩, ⟨29823,.truncation 1⟩, ⟨30222,.neighbor⟩, ⟨30307,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23464,.truncation 4⟩, ⟨27566,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33280,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25486,.truncation 3⟩, ⟨25489,.neighbor⟩, ⟨25490,.truncation 3⟩, ⟨25792,.neighbor⟩, ⟨29823,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23454,.truncation 4⟩, ⟨27566,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25474,.truncation 3⟩, ⟨25792,.neighbor⟩, ⟨29823,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage658

private def plans : List Plan := [⟨Stage657.overrides,Stage657.pieces⟩, ⟨Stage658.overrides,Stage658.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 658 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2257 (ordinaryHeadBands% 2257,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 656 Rebate800OrdinaryScanReads654To656.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 656<headSlot k) (high : headSlot k≤658) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 657 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 658 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 657=2257 by decide +kernel] at lower
  rw [show firstHeadScore 658=2258 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2257≤k := lower.trans starts
  have beforeEnd : k<2266 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 656 658
    Rebate800OrdinaryScanReads654To656.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads656To658

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads658To660

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage659

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23489,.truncation 4⟩, ⟨28048,.truncation 2⟩, ⟨31679,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25789,.truncation 3⟩, ⟨30220,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23481,.truncation 4⟩, ⟨27563,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32479,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25486,.truncation 3⟩, ⟨25789,.neighbor⟩, ⟨29821,.truncation 1⟩, ⟨30220,.neighbor⟩, ⟨30306,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23472,.truncation 4⟩, ⟨27563,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33279,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25486,.truncation 3⟩, ⟨25789,.neighbor⟩, ⟨29821,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23463,.truncation 4⟩, ⟨27563,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25470,.truncation 3⟩, ⟨25789,.neighbor⟩, ⟨29821,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage659

namespace Stage660

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23490,.truncation 4⟩, ⟨28045,.truncation 2⟩, ⟨31678,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25785,.truncation 3⟩, ⟨30218,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23483,.truncation 4⟩, ⟨27560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32478,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25480,.truncation 3⟩, ⟨25785,.neighbor⟩, ⟨29819,.truncation 1⟩, ⟨30218,.neighbor⟩, ⟨30304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23476,.truncation 4⟩, ⟨27560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33278,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25480,.truncation 3⟩, ⟨25785,.neighbor⟩, ⟨29819,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23468,.truncation 4⟩, ⟨27560,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25462,.truncation 3⟩, ⟨25463,.neighbor⟩, ⟨25464,.truncation 3⟩, ⟨25465,.neighbor⟩, ⟨25467,.truncation 3⟩, ⟨25785,.neighbor⟩, ⟨29819,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage660

private def plans : List Plan := [⟨Stage659.overrides,Stage659.pieces⟩, ⟨Stage660.overrides,Stage660.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 660 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2259 (ordinaryHeadBands% 2259,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 658 Rebate800OrdinaryScanReads656To658.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 658<headSlot k) (high : headSlot k≤660) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 659 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 660 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 659=2259 by decide +kernel] at lower
  rw [show firstHeadScore 660=2260 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2259≤k := lower.trans starts
  have beforeEnd : k<2268 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 658 660
    Rebate800OrdinaryScanReads656To658.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads658To660

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads660To662

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage661

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23481,.truncation 4⟩, ⟨28043,.truncation 2⟩, ⟨31677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25782,.truncation 3⟩, ⟨30216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23473,.truncation 4⟩, ⟨27557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25474,.truncation 3⟩, ⟨25475,.neighbor⟩, ⟨25476,.truncation 3⟩, ⟨25477,.neighbor⟩, ⟨25478,.truncation 3⟩, ⟨25479,.neighbor⟩, ⟨25480,.truncation 3⟩, ⟨25782,.neighbor⟩, ⟨29817,.truncation 1⟩, ⟨30216,.neighbor⟩, ⟨30303,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23465,.truncation 4⟩, ⟨27557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25474,.truncation 3⟩, ⟨25477,.neighbor⟩, ⟨25478,.truncation 3⟩, ⟨25782,.neighbor⟩, ⟨29817,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23457,.truncation 4⟩, ⟨27557,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25455,.truncation 3⟩, ⟨25456,.neighbor⟩, ⟨25460,.truncation 3⟩, ⟨25463,.neighbor⟩, ⟨25464,.truncation 3⟩, ⟨25782,.neighbor⟩, ⟨29817,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage661

namespace Stage662

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23476,.truncation 4⟩, ⟨28040,.truncation 2⟩, ⟨31676,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25778,.truncation 3⟩, ⟨30214,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23468,.truncation 4⟩, ⟨27554,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32476,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25474,.truncation 3⟩, ⟨25778,.neighbor⟩, ⟨29815,.truncation 1⟩, ⟨30214,.neighbor⟩, ⟨30302,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23460,.truncation 4⟩, ⟨27554,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33276,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25474,.truncation 3⟩, ⟨25778,.neighbor⟩, ⟨29815,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23451,.truncation 4⟩, ⟨27554,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25455,.truncation 3⟩, ⟨25778,.neighbor⟩, ⟨29815,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage662

private def plans : List Plan := [⟨Stage661.overrides,Stage661.pieces⟩, ⟨Stage662.overrides,Stage662.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 662 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2261 (ordinaryHeadBands% 2261,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 660 Rebate800OrdinaryScanReads658To660.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 660<headSlot k) (high : headSlot k≤662) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 661 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 662 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 661=2261 by decide +kernel] at lower
  rw [show firstHeadScore 662=2262 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2261≤k := lower.trans starts
  have beforeEnd : k<2270 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 660 662
    Rebate800OrdinaryScanReads658To660.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads660To662

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads662To664

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage663

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23474,.truncation 4⟩, ⟨28038,.truncation 2⟩, ⟨31675,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25775,.truncation 3⟩, ⟨30212,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23466,.truncation 4⟩, ⟨27551,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32475,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25470,.truncation 3⟩, ⟨25775,.neighbor⟩, ⟨29813,.truncation 1⟩, ⟨30212,.neighbor⟩, ⟨30300,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23458,.truncation 4⟩, ⟨27551,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33275,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25470,.truncation 3⟩, ⟨25775,.neighbor⟩, ⟨29813,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23449,.truncation 4⟩, ⟨27551,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25451,.truncation 3⟩, ⟨25452,.neighbor⟩, ⟨25453,.truncation 3⟩, ⟨25775,.neighbor⟩, ⟨29813,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage663

namespace Stage664

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23471,.truncation 4⟩, ⟨28036,.truncation 2⟩, ⟨31674,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25772,.truncation 3⟩, ⟨30210,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23464,.truncation 4⟩, ⟨27548,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32474,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25462,.truncation 3⟩, ⟨25463,.neighbor⟩, ⟨25464,.truncation 3⟩, ⟨25465,.neighbor⟩, ⟨25467,.truncation 3⟩, ⟨25772,.neighbor⟩, ⟨29810,.truncation 1⟩, ⟨30210,.neighbor⟩, ⟨30299,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23456,.truncation 4⟩, ⟨27548,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33274,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25462,.truncation 3⟩, ⟨25463,.neighbor⟩, ⟨25464,.truncation 3⟩, ⟨25465,.neighbor⟩, ⟨25467,.truncation 3⟩, ⟨25772,.neighbor⟩, ⟨29810,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23448,.truncation 4⟩, ⟨27548,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25445,.truncation 3⟩, ⟨25446,.neighbor⟩, ⟨25447,.truncation 3⟩, ⟨25772,.neighbor⟩, ⟨29810,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage664

private def plans : List Plan := [⟨Stage663.overrides,Stage663.pieces⟩, ⟨Stage664.overrides,Stage664.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 664 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2263 (ordinaryHeadBands% 2263,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 662 Rebate800OrdinaryScanReads660To662.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 662<headSlot k) (high : headSlot k≤664) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 663 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 664 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 663=2263 by decide +kernel] at lower
  rw [show firstHeadScore 664=2264 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2263≤k := lower.trans starts
  have beforeEnd : k<2272 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 662 664
    Rebate800OrdinaryScanReads660To662.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads662To664

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads664To666

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage665

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23461,.truncation 4⟩, ⟨28033,.truncation 2⟩, ⟨31673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25768,.truncation 3⟩, ⟨30208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23453,.truncation 4⟩, ⟨27544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25460,.truncation 3⟩, ⟨25461,.neighbor⟩, ⟨25462,.truncation 3⟩, ⟨25463,.neighbor⟩, ⟨25464,.truncation 3⟩, ⟨25768,.neighbor⟩, ⟨29808,.truncation 1⟩, ⟨30208,.neighbor⟩, ⟨30298,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23443,.truncation 4⟩, ⟨27544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25455,.truncation 3⟩, ⟨25456,.neighbor⟩, ⟨25460,.truncation 3⟩, ⟨25463,.neighbor⟩, ⟨25464,.truncation 3⟩, ⟨25768,.neighbor⟩, ⟨29808,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23435,.truncation 4⟩, ⟨27544,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25443,.truncation 3⟩, ⟨25768,.neighbor⟩, ⟨29808,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage665

namespace Stage666

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23447,.truncation 4⟩, ⟨28031,.truncation 2⟩, ⟨31672,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25765,.truncation 3⟩, ⟨30206,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23436,.truncation 4⟩, ⟨27542,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32472,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25455,.truncation 3⟩, ⟨25456,.neighbor⟩, ⟨25458,.truncation 3⟩, ⟨25765,.neighbor⟩, ⟨29807,.truncation 1⟩, ⟨30206,.neighbor⟩, ⟨30296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23424,.truncation 4⟩, ⟨27542,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33272,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25455,.truncation 3⟩, ⟨25765,.neighbor⟩, ⟨29807,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23414,.truncation 4⟩, ⟨27542,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25441,.truncation 3⟩, ⟨25765,.neighbor⟩, ⟨29807,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage666

private def plans : List Plan := [⟨Stage665.overrides,Stage665.pieces⟩, ⟨Stage666.overrides,Stage666.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 666 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2265 (ordinaryHeadBands% 2265,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 664 Rebate800OrdinaryScanReads662To664.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 664<headSlot k) (high : headSlot k≤666) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 665 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 666 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 665=2265 by decide +kernel] at lower
  rw [show firstHeadScore 666=2266 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2265≤k := lower.trans starts
  have beforeEnd : k<2274 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 664 666
    Rebate800OrdinaryScanReads662To664.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads664To666

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads666To668

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage667

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23451,.truncation 4⟩, ⟨28029,.truncation 2⟩, ⟨31671,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25762,.truncation 3⟩, ⟨30204,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23442,.truncation 4⟩, ⟨27539,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32471,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25454,.truncation 3⟩, ⟨25762,.neighbor⟩, ⟨29805,.truncation 1⟩, ⟨30204,.neighbor⟩, ⟨30295,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23433,.truncation 4⟩, ⟨27539,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33271,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25454,.truncation 3⟩, ⟨25762,.neighbor⟩, ⟨29805,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23423,.truncation 4⟩, ⟨27539,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25439,.truncation 3⟩, ⟨25762,.neighbor⟩, ⟨29805,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage667

namespace Stage668

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23438,.truncation 4⟩, ⟨28026,.truncation 2⟩, ⟨31670,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25758,.truncation 3⟩, ⟨30202,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23427,.truncation 4⟩, ⟨27536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32470,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25448,.truncation 3⟩, ⟨25449,.neighbor⟩, ⟨25451,.truncation 3⟩, ⟨25758,.neighbor⟩, ⟨29803,.truncation 1⟩, ⟨30202,.neighbor⟩, ⟨30294,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23416,.truncation 4⟩, ⟨27536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33270,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25448,.truncation 3⟩, ⟨25449,.neighbor⟩, ⟨25451,.truncation 3⟩, ⟨25758,.neighbor⟩, ⟨29803,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23405,.truncation 4⟩, ⟨27536,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25434,.truncation 3⟩, ⟨25758,.neighbor⟩, ⟨29803,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage668

private def plans : List Plan := [⟨Stage667.overrides,Stage667.pieces⟩, ⟨Stage668.overrides,Stage668.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 668 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2267 (ordinaryHeadBands% 2267,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 666 Rebate800OrdinaryScanReads664To666.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 666<headSlot k) (high : headSlot k≤668) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 667 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 668 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 667=2267 by decide +kernel] at lower
  rw [show firstHeadScore 668=2268 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2267≤k := lower.trans starts
  have beforeEnd : k<2276 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 666 668
    Rebate800OrdinaryScanReads664To666.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads666To668

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads668To670

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage669

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23435,.truncation 4⟩, ⟨28024,.truncation 2⟩, ⟨31669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25755,.truncation 3⟩, ⟨30200,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23424,.truncation 4⟩, ⟨27533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25445,.truncation 3⟩, ⟨25446,.neighbor⟩, ⟨25447,.truncation 3⟩, ⟨25755,.neighbor⟩, ⟨29801,.truncation 1⟩, ⟨30200,.neighbor⟩, ⟨30292,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23413,.truncation 4⟩, ⟨27533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25445,.truncation 3⟩, ⟨25755,.neighbor⟩, ⟨29801,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23403,.truncation 4⟩, ⟨27533,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25431,.truncation 3⟩, ⟨25432,.neighbor⟩, ⟨25434,.truncation 3⟩, ⟨25755,.neighbor⟩, ⟨29801,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage669

namespace Stage670

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23433,.truncation 4⟩, ⟨28022,.truncation 2⟩, ⟨31668,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25752,.truncation 3⟩, ⟨30198,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23422,.truncation 4⟩, ⟨27530,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32468,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25443,.truncation 3⟩, ⟨25444,.neighbor⟩, ⟨25445,.truncation 3⟩, ⟨25752,.neighbor⟩, ⟨29799,.truncation 1⟩, ⟨30198,.neighbor⟩, ⟨30291,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23412,.truncation 4⟩, ⟨27530,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33268,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25443,.truncation 3⟩, ⟨25752,.neighbor⟩, ⟨29799,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23402,.truncation 4⟩, ⟨27530,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25427,.truncation 3⟩, ⟨25428,.neighbor⟩, ⟨25431,.truncation 3⟩, ⟨25752,.neighbor⟩, ⟨29799,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage670

private def plans : List Plan := [⟨Stage669.overrides,Stage669.pieces⟩, ⟨Stage670.overrides,Stage670.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 670 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2269 (ordinaryHeadBands% 2269,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 668 Rebate800OrdinaryScanReads666To668.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 668<headSlot k) (high : headSlot k≤670) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 669 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 670 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 669=2269 by decide +kernel] at lower
  rw [show firstHeadScore 670=2270 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2269≤k := lower.trans starts
  have beforeEnd : k<2278 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 668 670
    Rebate800OrdinaryScanReads666To668.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads668To670

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads670To672

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage671

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23439,.truncation 4⟩, ⟨28019,.truncation 2⟩, ⟨31667,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25748,.truncation 3⟩, ⟨30196,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23431,.truncation 4⟩, ⟨27527,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32467,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25441,.truncation 3⟩, ⟨25748,.neighbor⟩, ⟨29797,.truncation 1⟩, ⟨30196,.neighbor⟩, ⟨30290,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23423,.truncation 4⟩, ⟨27527,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33267,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25439,.truncation 3⟩, ⟨25440,.neighbor⟩, ⟨25441,.truncation 3⟩, ⟨25748,.neighbor⟩, ⟨29797,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23415,.truncation 4⟩, ⟨27527,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25425,.truncation 3⟩, ⟨25426,.neighbor⟩, ⟨25427,.truncation 3⟩, ⟨25428,.neighbor⟩, ⟨25429,.truncation 3⟩, ⟨25748,.neighbor⟩, ⟨29797,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage671

namespace Stage672

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23438,.truncation 4⟩, ⟨28017,.truncation 2⟩, ⟨31666,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25745,.truncation 3⟩, ⟨30194,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23431,.truncation 4⟩, ⟨27524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32466,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25435,.truncation 3⟩, ⟨25437,.neighbor⟩, ⟨25438,.truncation 3⟩, ⟨25745,.neighbor⟩, ⟨29795,.truncation 1⟩, ⟨30194,.neighbor⟩, ⟨30288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23424,.truncation 4⟩, ⟨27524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33266,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25435,.truncation 3⟩, ⟨25745,.neighbor⟩, ⟨29795,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23416,.truncation 4⟩, ⟨27524,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25424,.truncation 3⟩, ⟨25745,.neighbor⟩, ⟨29795,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage672

private def plans : List Plan := [⟨Stage671.overrides,Stage671.pieces⟩, ⟨Stage672.overrides,Stage672.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 672 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2271 (ordinaryHeadBands% 2271,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 670 Rebate800OrdinaryScanReads668To670.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 670<headSlot k) (high : headSlot k≤672) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 671 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 672 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 671=2271 by decide +kernel] at lower
  rw [show firstHeadScore 672=2272 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2271≤k := lower.trans starts
  have beforeEnd : k<2280 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 670 672
    Rebate800OrdinaryScanReads668To670.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads670To672

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads672To674

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage673

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23423,.truncation 4⟩, ⟨28015,.truncation 2⟩, ⟨31665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25742,.truncation 3⟩, ⟨30192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23414,.truncation 4⟩, ⟨27521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25434,.truncation 3⟩, ⟨25742,.neighbor⟩, ⟨29793,.truncation 1⟩, ⟨30192,.neighbor⟩, ⟨30287,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23404,.truncation 4⟩, ⟨27521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25434,.truncation 3⟩, ⟨25742,.neighbor⟩, ⟨29793,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23395,.truncation 4⟩, ⟨27521,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25419,.truncation 3⟩, ⟨25422,.neighbor⟩, ⟨25423,.truncation 3⟩, ⟨25742,.neighbor⟩, ⟨29793,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage673

namespace Stage674

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23417,.truncation 4⟩, ⟨28012,.truncation 2⟩, ⟨31664,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25738,.truncation 3⟩, ⟨30190,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23406,.truncation 4⟩, ⟨27518,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32464,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25431,.truncation 3⟩, ⟨25738,.neighbor⟩, ⟨29791,.truncation 1⟩, ⟨30190,.neighbor⟩, ⟨30286,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23396,.truncation 4⟩, ⟨27518,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33264,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25431,.truncation 3⟩, ⟨25738,.neighbor⟩, ⟨29791,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23386,.truncation 4⟩, ⟨27518,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25416,.truncation 3⟩, ⟨25738,.neighbor⟩, ⟨29791,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage674

private def plans : List Plan := [⟨Stage673.overrides,Stage673.pieces⟩, ⟨Stage674.overrides,Stage674.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 674 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2273 (ordinaryHeadBands% 2273,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 672 Rebate800OrdinaryScanReads670To672.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 672<headSlot k) (high : headSlot k≤674) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 673 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 674 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 673=2273 by decide +kernel] at lower
  rw [show firstHeadScore 674=2274 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2273≤k := lower.trans starts
  have beforeEnd : k<2282 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 672 674
    Rebate800OrdinaryScanReads670To672.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads672To674

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads674To676

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage675

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23419,.truncation 4⟩, ⟨28010,.truncation 2⟩, ⟨31663,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25735,.truncation 3⟩, ⟨30188,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23410,.truncation 4⟩, ⟨27515,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32463,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25427,.truncation 3⟩, ⟨25428,.neighbor⟩, ⟨25431,.truncation 3⟩, ⟨25735,.neighbor⟩, ⟨29789,.truncation 1⟩, ⟨30188,.neighbor⟩, ⟨30284,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23401,.truncation 4⟩, ⟨27515,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33263,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25427,.truncation 3⟩, ⟨25428,.neighbor⟩, ⟨25431,.truncation 3⟩, ⟨25735,.neighbor⟩, ⟨29789,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23393,.truncation 4⟩, ⟨27515,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25411,.truncation 3⟩, ⟨25412,.neighbor⟩, ⟨25415,.truncation 3⟩, ⟨25735,.neighbor⟩, ⟨29789,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage675

namespace Stage676

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23415,.truncation 4⟩, ⟨28008,.truncation 2⟩, ⟨31662,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25732,.truncation 3⟩, ⟨30186,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23406,.truncation 4⟩, ⟨27512,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32462,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25424,.truncation 3⟩, ⟨25732,.neighbor⟩, ⟨29787,.truncation 1⟩, ⟨30186,.neighbor⟩, ⟨30283,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23398,.truncation 4⟩, ⟨27512,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33262,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25424,.truncation 3⟩, ⟨25732,.neighbor⟩, ⟨29787,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23389,.truncation 4⟩, ⟨27512,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25407,.truncation 3⟩, ⟨25408,.neighbor⟩, ⟨25410,.truncation 3⟩, ⟨25732,.neighbor⟩, ⟨29787,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage676

private def plans : List Plan := [⟨Stage675.overrides,Stage675.pieces⟩, ⟨Stage676.overrides,Stage676.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 676 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2275 (ordinaryHeadBands% 2275,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 674 Rebate800OrdinaryScanReads672To674.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 674<headSlot k) (high : headSlot k≤676) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 675 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 676 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 675=2275 by decide +kernel] at lower
  rw [show firstHeadScore 676=2276 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2275≤k := lower.trans starts
  have beforeEnd : k<2284 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 674 676
    Rebate800OrdinaryScanReads672To674.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads674To676

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads676To678

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage677

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23407,.truncation 4⟩, ⟨28005,.truncation 2⟩, ⟨31661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25728,.truncation 3⟩, ⟨30184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23398,.truncation 4⟩, ⟨27509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25420,.truncation 3⟩, ⟨25421,.neighbor⟩, ⟨25424,.truncation 3⟩, ⟨25728,.neighbor⟩, ⟨29785,.truncation 1⟩, ⟨30184,.neighbor⟩, ⟨30282,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23389,.truncation 4⟩, ⟨27509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25420,.truncation 3⟩, ⟨25421,.neighbor⟩, ⟨25423,.truncation 3⟩, ⟨25728,.neighbor⟩, ⟨29785,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23379,.truncation 4⟩, ⟨27509,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25404,.truncation 3⟩, ⟨25728,.neighbor⟩, ⟨29785,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage677

namespace Stage678

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23408,.truncation 4⟩, ⟨28003,.truncation 2⟩, ⟨31660,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25725,.truncation 3⟩, ⟨30182,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23400,.truncation 4⟩, ⟨27506,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32460,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25419,.truncation 3⟩, ⟨25725,.neighbor⟩, ⟨29783,.truncation 1⟩, ⟨30182,.neighbor⟩, ⟨30280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23392,.truncation 4⟩, ⟨27506,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33260,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25417,.truncation 3⟩, ⟨25725,.neighbor⟩, ⟨29783,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23384,.truncation 4⟩, ⟨27506,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨25399,.truncation 3⟩, ⟨25400,.neighbor⟩, ⟨25402,.truncation 3⟩, ⟨25725,.neighbor⟩, ⟨29783,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage678

private def plans : List Plan := [⟨Stage677.overrides,Stage677.pieces⟩, ⟨Stage678.overrides,Stage678.pieces⟩]

def packed := Rebate800OrdinaryBoundary678.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2277 (ordinaryHeadBands% 2277,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 676 Rebate800OrdinaryScanReads674To676.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 676<headSlot k) (high : headSlot k≤678) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 677 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 678 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 677=2277 by decide +kernel] at lower
  rw [show firstHeadScore 678=2278 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2277≤k := lower.trans starts
  have beforeEnd : k<2286 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 676 678
    Rebate800OrdinaryScanReads674To676.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads676To678

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch646To678

theorem certified : Rebate800StageReads.CertifiedBlock 25000 646 678 Rebate800OrdinaryBoundary646.packed Rebate800OrdinaryBoundary678.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads646To648.block).append Rebate800OrdinaryScanReads648To650.block).append Rebate800OrdinaryScanReads650To652.block).append Rebate800OrdinaryScanReads652To654.block).append Rebate800OrdinaryScanReads654To656.block).append Rebate800OrdinaryScanReads656To658.block).append Rebate800OrdinaryScanReads658To660.block).append Rebate800OrdinaryScanReads660To662.block).append Rebate800OrdinaryScanReads662To664.block).append Rebate800OrdinaryScanReads664To666.block).append Rebate800OrdinaryScanReads666To668.block).append Rebate800OrdinaryScanReads668To670.block).append Rebate800OrdinaryScanReads670To672.block).append Rebate800OrdinaryScanReads672To674.block).append Rebate800OrdinaryScanReads674To676.block).append Rebate800OrdinaryScanReads676To678.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch646To678
