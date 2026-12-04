import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary262
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary294

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads262To264

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage263

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25168,.truncation 4⟩, ⟨28928,.truncation 2⟩, ⟨32075,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27065,.truncation 3⟩, ⟨30790,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25161,.truncation 4⟩, ⟨28727,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32875,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26897,.truncation 3⟩, ⟨27065,.neighbor⟩, ⟨30589,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25154,.truncation 4⟩, ⟨28727,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33675,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26897,.truncation 3⟩, ⟨27065,.neighbor⟩, ⟨30589,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25147,.truncation 4⟩, ⟨28727,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26897,.truncation 3⟩, ⟨27065,.neighbor⟩, ⟨30589,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage263

namespace Stage264

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25181,.truncation 4⟩, ⟨28925,.truncation 2⟩, ⟨32074,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27062,.truncation 3⟩, ⟨30789,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25177,.truncation 4⟩, ⟨28724,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26893,.truncation 3⟩, ⟨27062,.neighbor⟩, ⟨30587,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25173,.truncation 4⟩, ⟨28724,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33674,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26893,.truncation 3⟩, ⟨27062,.neighbor⟩, ⟨30587,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25169,.truncation 4⟩, ⟨28724,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26889,.truncation 3⟩, ⟨27062,.neighbor⟩, ⟨30587,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage264

private def plans : List Plan := [⟨Stage263.overrides,Stage263.pieces⟩, ⟨Stage264.overrides,Stage264.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 264 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1863 (ordinaryHeadBands% 1863,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 262 Rebate800OrdinaryBoundary262.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 262<headSlot k) (high : headSlot k≤264) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 263 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 264 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 263=1863 by decide +kernel] at lower
  rw [show firstHeadScore 264=1864 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1863≤k := lower.trans starts
  have beforeEnd : k<1872 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 262 264
    Rebate800OrdinaryBoundary262.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads262To264

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads264To266

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage265

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25075,.truncation 4⟩, ⟨28923,.truncation 2⟩, ⟨32073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27059,.truncation 3⟩, ⟨30788,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25051,.truncation 4⟩, ⟨28721,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26891,.truncation 3⟩, ⟨26892,.neighbor⟩, ⟨26893,.truncation 3⟩, ⟨27059,.neighbor⟩, ⟨30586,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25027,.truncation 4⟩, ⟨28721,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26889,.truncation 3⟩, ⟨26890,.neighbor⟩, ⟨26891,.truncation 3⟩, ⟨26892,.neighbor⟩, ⟨26893,.truncation 3⟩, ⟨27059,.neighbor⟩, ⟨30586,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25003,.truncation 4⟩, ⟨28721,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26889,.truncation 3⟩, ⟨27059,.neighbor⟩, ⟨30586,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage265

namespace Stage266

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25154,.truncation 4⟩, ⟨28921,.truncation 2⟩, ⟨32072,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27055,.truncation 3⟩, ⟨30787,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25147,.truncation 4⟩, ⟨28719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32872,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26887,.truncation 3⟩, ⟨27055,.neighbor⟩, ⟨30584,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25139,.truncation 4⟩, ⟨28719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33672,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26887,.truncation 3⟩, ⟨27055,.neighbor⟩, ⟨30584,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25132,.truncation 4⟩, ⟨28719,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26885,.truncation 3⟩, ⟨27055,.neighbor⟩, ⟨30584,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage266

private def plans : List Plan := [⟨Stage265.overrides,Stage265.pieces⟩, ⟨Stage266.overrides,Stage266.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 266 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1865 (ordinaryHeadBands% 1865,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 264 Rebate800OrdinaryScanReads262To264.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 264<headSlot k) (high : headSlot k≤266) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 265 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 266 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 265=1865 by decide +kernel] at lower
  rw [show firstHeadScore 266=1866 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1865≤k := lower.trans starts
  have beforeEnd : k<1874 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 264 266
    Rebate800OrdinaryScanReads262To264.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads264To266

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads266To268

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage267

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25123,.truncation 4⟩, ⟨28919,.truncation 2⟩, ⟨32071,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27052,.truncation 3⟩, ⟨30786,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25110,.truncation 4⟩, ⟨28716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32871,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26885,.truncation 3⟩, ⟨27052,.neighbor⟩, ⟨30582,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25097,.truncation 4⟩, ⟨28716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33671,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26885,.truncation 3⟩, ⟨27052,.neighbor⟩, ⟨30582,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25084,.truncation 4⟩, ⟨28716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26881,.truncation 3⟩, ⟨27052,.neighbor⟩, ⟨30582,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage267

namespace Stage268

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25118,.truncation 4⟩, ⟨28917,.truncation 2⟩, ⟨32070,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27049,.truncation 3⟩, ⟨30785,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25104,.truncation 4⟩, ⟨28713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26881,.truncation 3⟩, ⟨27049,.neighbor⟩, ⟨30580,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25091,.truncation 4⟩, ⟨28713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33670,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26881,.truncation 3⟩, ⟨27049,.neighbor⟩, ⟨30580,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25078,.truncation 4⟩, ⟨28713,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26878,.truncation 3⟩, ⟨27049,.neighbor⟩, ⟨30580,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage268

private def plans : List Plan := [⟨Stage267.overrides,Stage267.pieces⟩, ⟨Stage268.overrides,Stage268.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 268 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1867 (ordinaryHeadBands% 1867,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 266 Rebate800OrdinaryScanReads264To266.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 266<headSlot k) (high : headSlot k≤268) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 267 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 268 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 267=1867 by decide +kernel] at lower
  rw [show firstHeadScore 268=1868 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1867≤k := lower.trans starts
  have beforeEnd : k<1876 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 266 268
    Rebate800OrdinaryScanReads264To266.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads266To268

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads268To270

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage269

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25140,.truncation 4⟩, ⟨28915,.truncation 2⟩, ⟨32069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27046,.truncation 3⟩, ⟨30784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25132,.truncation 4⟩, ⟨28711,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26878,.truncation 3⟩, ⟨27046,.neighbor⟩, ⟨30579,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25124,.truncation 4⟩, ⟨28711,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26878,.truncation 3⟩, ⟨27046,.neighbor⟩, ⟨30579,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25116,.truncation 4⟩, ⟨28711,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26878,.truncation 3⟩, ⟨27046,.neighbor⟩, ⟨30579,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage269

namespace Stage270

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25136,.truncation 4⟩, ⟨28913,.truncation 2⟩, ⟨32068,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27043,.truncation 3⟩, ⟨30783,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25128,.truncation 4⟩, ⟨28708,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32868,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26878,.truncation 3⟩, ⟨27043,.neighbor⟩, ⟨30577,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25120,.truncation 4⟩, ⟨28708,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33668,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26878,.truncation 3⟩, ⟨27043,.neighbor⟩, ⟨30577,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25111,.truncation 4⟩, ⟨28708,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26877,.truncation 3⟩, ⟨27043,.neighbor⟩, ⟨30577,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage270

private def plans : List Plan := [⟨Stage269.overrides,Stage269.pieces⟩, ⟨Stage270.overrides,Stage270.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 270 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1869 (ordinaryHeadBands% 1869,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 268 Rebate800OrdinaryScanReads266To268.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 268<headSlot k) (high : headSlot k≤270) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 269 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 270 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 269=1869 by decide +kernel] at lower
  rw [show firstHeadScore 270=1870 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1869≤k := lower.trans starts
  have beforeEnd : k<1878 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 268 270
    Rebate800OrdinaryScanReads266To268.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads268To270

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads270To272

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage271

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25119,.truncation 4⟩, ⟨28911,.truncation 2⟩, ⟨32067,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27040,.truncation 3⟩, ⟨30782,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25108,.truncation 4⟩, ⟨28705,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32867,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26877,.truncation 3⟩, ⟨27040,.neighbor⟩, ⟨30575,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25098,.truncation 4⟩, ⟨28705,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33667,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26877,.truncation 3⟩, ⟨27040,.neighbor⟩, ⟨30575,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25087,.truncation 4⟩, ⟨28705,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26873,.truncation 3⟩, ⟨27040,.neighbor⟩, ⟨30575,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage271

namespace Stage272

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25135,.truncation 4⟩, ⟨28909,.truncation 2⟩, ⟨32066,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27037,.truncation 3⟩, ⟨30781,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25128,.truncation 4⟩, ⟨28702,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26872,.truncation 3⟩, ⟨27037,.neighbor⟩, ⟨30573,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25121,.truncation 4⟩, ⟨28702,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33666,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26872,.truncation 3⟩, ⟨27037,.neighbor⟩, ⟨30573,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25115,.truncation 4⟩, ⟨28702,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26869,.truncation 3⟩, ⟨27037,.neighbor⟩, ⟨30573,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage272

private def plans : List Plan := [⟨Stage271.overrides,Stage271.pieces⟩, ⟨Stage272.overrides,Stage272.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 272 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1871 (ordinaryHeadBands% 1871,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 270 Rebate800OrdinaryScanReads268To270.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 270<headSlot k) (high : headSlot k≤272) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 271 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 272 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 271=1871 by decide +kernel] at lower
  rw [show firstHeadScore 272=1872 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1871≤k := lower.trans starts
  have beforeEnd : k<1880 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 270 272
    Rebate800OrdinaryScanReads268To270.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads270To272

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads272To274

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage273

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25109,.truncation 4⟩, ⟨28907,.truncation 2⟩, ⟨32065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27034,.truncation 3⟩, ⟨30780,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25098,.truncation 4⟩, ⟨28699,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26869,.truncation 3⟩, ⟨27034,.neighbor⟩, ⟨30571,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25087,.truncation 4⟩, ⟨28699,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26869,.truncation 3⟩, ⟨27034,.neighbor⟩, ⟨30571,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25076,.truncation 4⟩, ⟨28699,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26869,.truncation 3⟩, ⟨27034,.neighbor⟩, ⟨30571,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage273

namespace Stage274

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25117,.truncation 4⟩, ⟨28905,.truncation 2⟩, ⟨32064,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27031,.truncation 3⟩, ⟨30778,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25108,.truncation 4⟩, ⟨28696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32864,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26869,.truncation 3⟩, ⟨27031,.neighbor⟩, ⟨30569,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25100,.truncation 4⟩, ⟨28696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33664,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26869,.truncation 3⟩, ⟨27031,.neighbor⟩, ⟨30569,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25091,.truncation 4⟩, ⟨28696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26869,.truncation 3⟩, ⟨27031,.neighbor⟩, ⟨30569,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage274

private def plans : List Plan := [⟨Stage273.overrides,Stage273.pieces⟩, ⟨Stage274.overrides,Stage274.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 274 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1873 (ordinaryHeadBands% 1873,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 272 Rebate800OrdinaryScanReads270To272.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 272<headSlot k) (high : headSlot k≤274) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 273 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 274 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 273=1873 by decide +kernel] at lower
  rw [show firstHeadScore 274=1874 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1873≤k := lower.trans starts
  have beforeEnd : k<1882 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 272 274
    Rebate800OrdinaryScanReads270To272.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads272To274

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads274To276

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage275

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25132,.truncation 4⟩, ⟨28902,.truncation 2⟩, ⟨32063,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27028,.truncation 3⟩, ⟨30777,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25128,.truncation 4⟩, ⟨28693,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32863,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26862,.truncation 3⟩, ⟨26863,.neighbor⟩, ⟨26865,.truncation 3⟩, ⟨27028,.neighbor⟩, ⟨30567,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25123,.truncation 4⟩, ⟨28693,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33663,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26862,.truncation 3⟩, ⟨26863,.neighbor⟩, ⟨26865,.truncation 3⟩, ⟨27028,.neighbor⟩, ⟨30567,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25119,.truncation 4⟩, ⟨28693,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26861,.truncation 3⟩, ⟨27028,.neighbor⟩, ⟨30567,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage275

namespace Stage276

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25107,.truncation 4⟩, ⟨28900,.truncation 2⟩, ⟨32062,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27024,.truncation 3⟩, ⟨30776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25098,.truncation 4⟩, ⟨28690,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26861,.truncation 3⟩, ⟨27024,.neighbor⟩, ⟨30565,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25089,.truncation 4⟩, ⟨28690,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33662,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26861,.truncation 3⟩, ⟨27024,.neighbor⟩, ⟨30565,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25080,.truncation 4⟩, ⟨28690,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26861,.truncation 3⟩, ⟨27024,.neighbor⟩, ⟨30565,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage276

private def plans : List Plan := [⟨Stage275.overrides,Stage275.pieces⟩, ⟨Stage276.overrides,Stage276.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 276 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1875 (ordinaryHeadBands% 1875,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 274 Rebate800OrdinaryScanReads272To274.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 274<headSlot k) (high : headSlot k≤276) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 275 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 276 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 275=1875 by decide +kernel] at lower
  rw [show firstHeadScore 276=1876 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1875≤k := lower.trans starts
  have beforeEnd : k<1884 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 274 276
    Rebate800OrdinaryScanReads272To274.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads274To276

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads276To278

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage277

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25111,.truncation 4⟩, ⟨28898,.truncation 2⟩, ⟨32061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27021,.truncation 3⟩, ⟨30775,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25104,.truncation 4⟩, ⟨28687,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26861,.truncation 3⟩, ⟨27021,.neighbor⟩, ⟨30563,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25097,.truncation 4⟩, ⟨28687,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26861,.truncation 3⟩, ⟨27021,.neighbor⟩, ⟨30563,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25090,.truncation 4⟩, ⟨28687,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26853,.truncation 3⟩, ⟨26854,.neighbor⟩, ⟨26855,.truncation 3⟩, ⟨26856,.neighbor⟩, ⟨26858,.truncation 3⟩, ⟨27021,.neighbor⟩, ⟨30563,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage277

namespace Stage278

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25084,.truncation 4⟩, ⟨28896,.truncation 2⟩, ⟨32060,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27018,.truncation 3⟩, ⟨30774,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25072,.truncation 4⟩, ⟨28685,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32860,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26853,.truncation 3⟩, ⟨26854,.neighbor⟩, ⟨26855,.truncation 3⟩, ⟨27018,.neighbor⟩, ⟨30562,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25060,.truncation 4⟩, ⟨28685,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33660,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26853,.truncation 3⟩, ⟨26854,.neighbor⟩, ⟨26855,.truncation 3⟩, ⟨27018,.neighbor⟩, ⟨30562,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25048,.truncation 4⟩, ⟨28685,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26853,.truncation 3⟩, ⟨27018,.neighbor⟩, ⟨30562,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage278

private def plans : List Plan := [⟨Stage277.overrides,Stage277.pieces⟩, ⟨Stage278.overrides,Stage278.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 278 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1877 (ordinaryHeadBands% 1877,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 276 Rebate800OrdinaryScanReads274To276.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 276<headSlot k) (high : headSlot k≤278) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 277 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 278 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 277=1877 by decide +kernel] at lower
  rw [show firstHeadScore 278=1878 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1877≤k := lower.trans starts
  have beforeEnd : k<1886 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 276 278
    Rebate800OrdinaryScanReads274To276.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads276To278

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads278To280

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage279

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25109,.truncation 4⟩, ⟨28894,.truncation 2⟩, ⟨32059,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27015,.truncation 3⟩, ⟨30773,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25103,.truncation 4⟩, ⟨28682,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32859,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26849,.truncation 3⟩, ⟨27015,.neighbor⟩, ⟨30560,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25097,.truncation 4⟩, ⟨28682,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33659,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26849,.truncation 3⟩, ⟨27015,.neighbor⟩, ⟨30560,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25091,.truncation 4⟩, ⟨28682,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26846,.truncation 3⟩, ⟨27015,.neighbor⟩, ⟨30560,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage279

namespace Stage280

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25097,.truncation 4⟩, ⟨28892,.truncation 2⟩, ⟨32058,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27012,.truncation 3⟩, ⟨30771,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25089,.truncation 4⟩, ⟨28679,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26843,.truncation 3⟩, ⟨26845,.neighbor⟩, ⟨26846,.truncation 3⟩, ⟨27012,.neighbor⟩, ⟨30558,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25082,.truncation 4⟩, ⟨28679,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33658,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26843,.truncation 3⟩, ⟨26845,.neighbor⟩, ⟨26846,.truncation 3⟩, ⟨27012,.neighbor⟩, ⟨30558,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25074,.truncation 4⟩, ⟨28679,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26839,.truncation 3⟩, ⟨26840,.neighbor⟩, ⟨26842,.truncation 3⟩, ⟨27012,.neighbor⟩, ⟨30558,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage280

private def plans : List Plan := [⟨Stage279.overrides,Stage279.pieces⟩, ⟨Stage280.overrides,Stage280.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 280 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1879 (ordinaryHeadBands% 1879,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 278 Rebate800OrdinaryScanReads276To278.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 278<headSlot k) (high : headSlot k≤280) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 279 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 280 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 279=1879 by decide +kernel] at lower
  rw [show firstHeadScore 280=1880 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1879≤k := lower.trans starts
  have beforeEnd : k<1888 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 278 280
    Rebate800OrdinaryScanReads276To278.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads278To280

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads280To282

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage281

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25100,.truncation 4⟩, ⟨28890,.truncation 2⟩, ⟨32057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27009,.truncation 3⟩, ⟨30770,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25093,.truncation 4⟩, ⟨28676,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26838,.truncation 3⟩, ⟨27009,.neighbor⟩, ⟨30556,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25087,.truncation 4⟩, ⟨28676,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26838,.truncation 3⟩, ⟨27009,.neighbor⟩, ⟨30556,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25081,.truncation 4⟩, ⟨28676,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26835,.truncation 3⟩, ⟨27009,.neighbor⟩, ⟨30556,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage281

namespace Stage282

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25043,.truncation 4⟩, ⟨28888,.truncation 2⟩, ⟨32056,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27006,.truncation 3⟩, ⟨30769,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25027,.truncation 4⟩, ⟨28673,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32856,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26835,.truncation 3⟩, ⟨26836,.neighbor⟩, ⟨26837,.truncation 3⟩, ⟨27006,.neighbor⟩, ⟨30554,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25011,.truncation 4⟩, ⟨28673,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33656,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26835,.truncation 3⟩, ⟨26836,.neighbor⟩, ⟨26837,.truncation 3⟩, ⟨27006,.neighbor⟩, ⟨30554,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24995,.truncation 4⟩, ⟨28673,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26831,.truncation 3⟩, ⟨26832,.neighbor⟩, ⟨26833,.truncation 3⟩, ⟨26834,.neighbor⟩, ⟨26835,.truncation 3⟩, ⟨27006,.neighbor⟩, ⟨30554,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage282

private def plans : List Plan := [⟨Stage281.overrides,Stage281.pieces⟩, ⟨Stage282.overrides,Stage282.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 282 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1881 (ordinaryHeadBands% 1881,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 280 Rebate800OrdinaryScanReads278To280.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 280<headSlot k) (high : headSlot k≤282) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 281 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 282 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 281=1881 by decide +kernel] at lower
  rw [show firstHeadScore 282=1882 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1881≤k := lower.trans starts
  have beforeEnd : k<1890 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 280 282
    Rebate800OrdinaryScanReads278To280.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads280To282

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads282To284

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage283

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25104,.truncation 4⟩, ⟨28885,.truncation 2⟩, ⟨32055,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27002,.truncation 3⟩, ⟨30768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25100,.truncation 4⟩, ⟨28670,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32855,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26827,.truncation 3⟩, ⟨27002,.neighbor⟩, ⟨30552,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25097,.truncation 4⟩, ⟨28670,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33655,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26827,.truncation 3⟩, ⟨27002,.neighbor⟩, ⟨30552,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25093,.truncation 4⟩, ⟨28670,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26823,.truncation 3⟩, ⟨26825,.neighbor⟩, ⟨26826,.truncation 3⟩, ⟨27002,.neighbor⟩, ⟨30552,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage283

namespace Stage284

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25096,.truncation 4⟩, ⟨28883,.truncation 2⟩, ⟨32054,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26999,.truncation 3⟩, ⟨30766,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25091,.truncation 4⟩, ⟨28667,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26819,.truncation 3⟩, ⟨26999,.neighbor⟩, ⟨30549,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25087,.truncation 4⟩, ⟨28667,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33654,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26819,.truncation 3⟩, ⟨26999,.neighbor⟩, ⟨30549,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25082,.truncation 4⟩, ⟨28667,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26819,.truncation 3⟩, ⟨26999,.neighbor⟩, ⟨30549,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage284

private def plans : List Plan := [⟨Stage283.overrides,Stage283.pieces⟩, ⟨Stage284.overrides,Stage284.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 284 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1883 (ordinaryHeadBands% 1883,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 282 Rebate800OrdinaryScanReads280To282.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 282<headSlot k) (high : headSlot k≤284) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 283 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 284 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 283=1883 by decide +kernel] at lower
  rw [show firstHeadScore 284=1884 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1883≤k := lower.trans starts
  have beforeEnd : k<1892 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 282 284
    Rebate800OrdinaryScanReads280To282.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads282To284

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads284To286

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage285

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25086,.truncation 4⟩, ⟨28880,.truncation 2⟩, ⟨32053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26996,.truncation 3⟩, ⟨30765,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25081,.truncation 4⟩, ⟨28663,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26819,.truncation 3⟩, ⟨26996,.neighbor⟩, ⟨30547,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25075,.truncation 4⟩, ⟨28663,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26819,.truncation 3⟩, ⟨26996,.neighbor⟩, ⟨30547,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25070,.truncation 4⟩, ⟨28663,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26815,.truncation 3⟩, ⟨26996,.neighbor⟩, ⟨30547,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage285

namespace Stage286

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24938,.truncation 4⟩, ⟨28879,.truncation 2⟩, ⟨32052,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26993,.truncation 3⟩, ⟨30764,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24904,.truncation 4⟩, ⟨28661,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32852,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26818,.truncation 3⟩, ⟨26993,.neighbor⟩, ⟨30546,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24883,.truncation 4⟩, ⟨28661,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33652,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26818,.truncation 3⟩, ⟨26993,.neighbor⟩, ⟨30546,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24872,.truncation 4⟩, ⟨28661,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26815,.truncation 3⟩, ⟨26993,.neighbor⟩, ⟨30546,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage286

private def plans : List Plan := [⟨Stage285.overrides,Stage285.pieces⟩, ⟨Stage286.overrides,Stage286.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 286 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1885 (ordinaryHeadBands% 1885,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 284 Rebate800OrdinaryScanReads282To284.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 284<headSlot k) (high : headSlot k≤286) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 285 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 286 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 285=1885 by decide +kernel] at lower
  rw [show firstHeadScore 286=1886 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1885≤k := lower.trans starts
  have beforeEnd : k<1894 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 284 286
    Rebate800OrdinaryScanReads282To284.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads284To286

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads286To288

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage287

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25016,.truncation 4⟩, ⟨28877,.truncation 2⟩, ⟨32051,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26990,.truncation 3⟩, ⟨30764,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24998,.truncation 4⟩, ⟨28659,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32851,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26815,.truncation 3⟩, ⟨26990,.neighbor⟩, ⟨30545,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24981,.truncation 4⟩, ⟨28659,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33651,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26815,.truncation 3⟩, ⟨26990,.neighbor⟩, ⟨30545,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24964,.truncation 4⟩, ⟨28659,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26811,.truncation 3⟩, ⟨26812,.neighbor⟩, ⟨26813,.truncation 3⟩, ⟨26990,.neighbor⟩, ⟨30545,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage287

namespace Stage288

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25073,.truncation 4⟩, ⟨28875,.truncation 2⟩, ⟨32050,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26987,.truncation 3⟩, ⟨30762,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25068,.truncation 4⟩, ⟨28656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26809,.truncation 3⟩, ⟨26810,.neighbor⟩, ⟨26811,.truncation 3⟩, ⟨26987,.neighbor⟩, ⟨30543,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25062,.truncation 4⟩, ⟨28656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33650,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26809,.truncation 3⟩, ⟨26810,.neighbor⟩, ⟨26811,.truncation 3⟩, ⟨26987,.neighbor⟩, ⟨30543,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25056,.truncation 4⟩, ⟨28656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26807,.truncation 3⟩, ⟨26987,.neighbor⟩, ⟨30543,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage288

private def plans : List Plan := [⟨Stage287.overrides,Stage287.pieces⟩, ⟨Stage288.overrides,Stage288.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 288 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1887 (ordinaryHeadBands% 1887,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 286 Rebate800OrdinaryScanReads284To286.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 286<headSlot k) (high : headSlot k≤288) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 287 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 288 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 287=1887 by decide +kernel] at lower
  rw [show firstHeadScore 288=1888 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1887≤k := lower.trans starts
  have beforeEnd : k<1896 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 286 288
    Rebate800OrdinaryScanReads284To286.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads286To288

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads288To290

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage289

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25027,.truncation 4⟩, ⟨28873,.truncation 2⟩, ⟨32049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26984,.truncation 3⟩, ⟨30761,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25012,.truncation 4⟩, ⟨28653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26807,.truncation 3⟩, ⟨26984,.neighbor⟩, ⟨30541,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24999,.truncation 4⟩, ⟨28653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26807,.truncation 3⟩, ⟨26984,.neighbor⟩, ⟨30541,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24985,.truncation 4⟩, ⟨28653,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26804,.truncation 3⟩, ⟨26984,.neighbor⟩, ⟨30541,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage289

namespace Stage290

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25078,.truncation 4⟩, ⟨28870,.truncation 2⟩, ⟨32048,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26980,.truncation 3⟩, ⟨30760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25075,.truncation 4⟩, ⟨28650,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32848,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26796,.truncation 3⟩, ⟨26797,.neighbor⟩, ⟨26798,.truncation 3⟩, ⟨26980,.neighbor⟩, ⟨30538,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25072,.truncation 4⟩, ⟨28650,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33648,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26796,.truncation 3⟩, ⟨26797,.neighbor⟩, ⟨26798,.truncation 3⟩, ⟨26980,.neighbor⟩, ⟨30538,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25069,.truncation 4⟩, ⟨28650,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26796,.truncation 3⟩, ⟨26980,.neighbor⟩, ⟨30538,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage290

private def plans : List Plan := [⟨Stage289.overrides,Stage289.pieces⟩, ⟨Stage290.overrides,Stage290.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 290 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1889 (ordinaryHeadBands% 1889,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 288 Rebate800OrdinaryScanReads286To288.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 288<headSlot k) (high : headSlot k≤290) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 289 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 290 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 289=1889 by decide +kernel] at lower
  rw [show firstHeadScore 290=1890 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1889≤k := lower.trans starts
  have beforeEnd : k<1898 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 288 290
    Rebate800OrdinaryScanReads286To288.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads288To290

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads290To292

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage291

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25044,.truncation 4⟩, ⟨28868,.truncation 2⟩, ⟨32047,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26977,.truncation 3⟩, ⟨30759,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25035,.truncation 4⟩, ⟨28647,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32847,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26795,.truncation 3⟩, ⟨26977,.neighbor⟩, ⟨30537,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25026,.truncation 4⟩, ⟨28647,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33647,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26795,.truncation 3⟩, ⟨26977,.neighbor⟩, ⟨30537,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25017,.truncation 4⟩, ⟨28647,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26788,.truncation 3⟩, ⟨26789,.neighbor⟩, ⟨26792,.truncation 3⟩, ⟨26793,.neighbor⟩, ⟨26794,.truncation 3⟩, ⟨26977,.neighbor⟩, ⟨30537,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage291

namespace Stage292

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25039,.truncation 4⟩, ⟨28866,.truncation 2⟩, ⟨32046,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26974,.truncation 3⟩, ⟨30758,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25030,.truncation 4⟩, ⟨28644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26788,.truncation 3⟩, ⟨26789,.neighbor⟩, ⟨26791,.truncation 3⟩, ⟨26974,.neighbor⟩, ⟨30535,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25021,.truncation 4⟩, ⟨28644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33646,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26788,.truncation 3⟩, ⟨26789,.neighbor⟩, ⟨26791,.truncation 3⟩, ⟨26974,.neighbor⟩, ⟨30535,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25011,.truncation 4⟩, ⟨28644,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26788,.truncation 3⟩, ⟨26974,.neighbor⟩, ⟨30535,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage292

private def plans : List Plan := [⟨Stage291.overrides,Stage291.pieces⟩, ⟨Stage292.overrides,Stage292.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 292 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1891 (ordinaryHeadBands% 1891,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 290 Rebate800OrdinaryScanReads288To290.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 290<headSlot k) (high : headSlot k≤292) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 291 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 292 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 291=1891 by decide +kernel] at lower
  rw [show firstHeadScore 292=1892 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1891≤k := lower.trans starts
  have beforeEnd : k<1900 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 290 292
    Rebate800OrdinaryScanReads288To290.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads290To292

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads292To294

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage293

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25034,.truncation 4⟩, ⟨28864,.truncation 2⟩, ⟨32045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26971,.truncation 3⟩, ⟨30756,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25025,.truncation 4⟩, ⟨28641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26788,.truncation 3⟩, ⟨26971,.neighbor⟩, ⟨30533,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25015,.truncation 4⟩, ⟨28641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26788,.truncation 3⟩, ⟨26971,.neighbor⟩, ⟨30533,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25006,.truncation 4⟩, ⟨28641,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26788,.truncation 3⟩, ⟨26971,.neighbor⟩, ⟨30533,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage293

namespace Stage294

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25017,.truncation 4⟩, ⟨28862,.truncation 2⟩, ⟨32044,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26968,.truncation 3⟩, ⟨30755,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25005,.truncation 4⟩, ⟨28638,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32844,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26788,.truncation 3⟩, ⟨26968,.neighbor⟩, ⟨30531,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24993,.truncation 4⟩, ⟨28638,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33644,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26788,.truncation 3⟩, ⟨26968,.neighbor⟩, ⟨30531,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24981,.truncation 4⟩, ⟨28638,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26786,.truncation 3⟩, ⟨26787,.neighbor⟩, ⟨26788,.truncation 3⟩, ⟨26968,.neighbor⟩, ⟨30531,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage294

private def plans : List Plan := [⟨Stage293.overrides,Stage293.pieces⟩, ⟨Stage294.overrides,Stage294.pieces⟩]

def packed := Rebate800OrdinaryBoundary294.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1893 (ordinaryHeadBands% 1893,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 292 Rebate800OrdinaryScanReads290To292.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 292<headSlot k) (high : headSlot k≤294) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 293 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 294 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 293=1893 by decide +kernel] at lower
  rw [show firstHeadScore 294=1894 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1893≤k := lower.trans starts
  have beforeEnd : k<1902 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 292 294
    Rebate800OrdinaryScanReads290To292.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads292To294

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch262To294

theorem certified : Rebate800StageReads.CertifiedBlock 25000 262 294 Rebate800OrdinaryBoundary262.packed Rebate800OrdinaryBoundary294.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads262To264.block).append Rebate800OrdinaryScanReads264To266.block).append Rebate800OrdinaryScanReads266To268.block).append Rebate800OrdinaryScanReads268To270.block).append Rebate800OrdinaryScanReads270To272.block).append Rebate800OrdinaryScanReads272To274.block).append Rebate800OrdinaryScanReads274To276.block).append Rebate800OrdinaryScanReads276To278.block).append Rebate800OrdinaryScanReads278To280.block).append Rebate800OrdinaryScanReads280To282.block).append Rebate800OrdinaryScanReads282To284.block).append Rebate800OrdinaryScanReads284To286.block).append Rebate800OrdinaryScanReads286To288.block).append Rebate800OrdinaryScanReads288To290.block).append Rebate800OrdinaryScanReads290To292.block).append Rebate800OrdinaryScanReads292To294.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch262To294
