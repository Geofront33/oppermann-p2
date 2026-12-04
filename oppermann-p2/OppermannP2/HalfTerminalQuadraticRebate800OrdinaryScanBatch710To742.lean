import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary710
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary742

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads710To712

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage711

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23254,.truncation 4⟩, ⟨27925,.truncation 2⟩, ⟨31627,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25614,.truncation 3⟩, ⟨30116,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23244,.truncation 4⟩, ⟨27408,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32427,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25304,.truncation 3⟩, ⟨25307,.neighbor⟩, ⟨25308,.truncation 3⟩, ⟨25614,.neighbor⟩, ⟨29718,.truncation 1⟩, ⟨30116,.neighbor⟩, ⟨30236,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23233,.truncation 4⟩, ⟨27408,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33227,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25304,.truncation 3⟩, ⟨25614,.neighbor⟩, ⟨29718,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23223,.truncation 4⟩, ⟨27408,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34027,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25285,.truncation 3⟩, ⟨25286,.neighbor⟩, ⟨25288,.truncation 3⟩, ⟨25614,.neighbor⟩, ⟨29718,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage711

namespace Stage712

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23243,.truncation 4⟩, ⟨27923,.truncation 2⟩, ⟨31626,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25611,.truncation 3⟩, ⟨30114,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23231,.truncation 4⟩, ⟨27405,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32426,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25297,.truncation 3⟩, ⟨25298,.neighbor⟩, ⟨25300,.truncation 3⟩, ⟨25611,.neighbor⟩, ⟨29716,.truncation 1⟩, ⟨30114,.neighbor⟩, ⟨30234,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23219,.truncation 4⟩, ⟨27405,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33226,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25297,.truncation 3⟩, ⟨25298,.neighbor⟩, ⟨25300,.truncation 3⟩, ⟨25611,.neighbor⟩, ⟨29716,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23208,.truncation 4⟩, ⟨27405,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34026,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25284,.truncation 3⟩, ⟨25611,.neighbor⟩, ⟨29716,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage712

private def plans : List Plan := [⟨Stage711.overrides,Stage711.pieces⟩, ⟨Stage712.overrides,Stage712.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 712 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2311 (ordinaryHeadBands% 2311,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 710 Rebate800OrdinaryBoundary710.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 710<headSlot k) (high : headSlot k≤712) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 711 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 712 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 711=2311 by decide +kernel] at lower
  rw [show firstHeadScore 712=2312 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2311≤k := lower.trans starts
  have beforeEnd : k<2320 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 710 712
    Rebate800OrdinaryBoundary710.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads710To712

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads712To714

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage713

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23247,.truncation 4⟩, ⟨27921,.truncation 2⟩, ⟨31625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25608,.truncation 3⟩, ⟨30112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23238,.truncation 4⟩, ⟨27403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25297,.truncation 3⟩, ⟨25298,.neighbor⟩, ⟨25299,.truncation 3⟩, ⟨25608,.neighbor⟩, ⟨29715,.truncation 1⟩, ⟨30112,.neighbor⟩, ⟨30233,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23228,.truncation 4⟩, ⟨27403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25297,.truncation 3⟩, ⟨25298,.neighbor⟩, ⟨25299,.truncation 3⟩, ⟨25608,.neighbor⟩, ⟨29715,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23218,.truncation 4⟩, ⟨27403,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25283,.truncation 3⟩, ⟨25608,.neighbor⟩, ⟨29715,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage713

namespace Stage714

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23249,.truncation 4⟩, ⟨27918,.truncation 2⟩, ⟨31624,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25604,.truncation 3⟩, ⟨30110,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23240,.truncation 4⟩, ⟨27400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32424,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25296,.truncation 3⟩, ⟨25604,.neighbor⟩, ⟨29712,.truncation 1⟩, ⟨30110,.neighbor⟩, ⟨30232,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23232,.truncation 4⟩, ⟨27400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33224,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25296,.truncation 3⟩, ⟨25604,.neighbor⟩, ⟨29712,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23223,.truncation 4⟩, ⟨27400,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34024,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25279,.truncation 3⟩, ⟨25604,.neighbor⟩, ⟨29712,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage714

private def plans : List Plan := [⟨Stage713.overrides,Stage713.pieces⟩, ⟨Stage714.overrides,Stage714.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 714 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2313 (ordinaryHeadBands% 2313,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 712 Rebate800OrdinaryScanReads710To712.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 712<headSlot k) (high : headSlot k≤714) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 713 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 714 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 713=2313 by decide +kernel] at lower
  rw [show firstHeadScore 714=2314 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2313≤k := lower.trans starts
  have beforeEnd : k<2322 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 712 714
    Rebate800OrdinaryScanReads710To712.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads712To714

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads714To716

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage715

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23236,.truncation 4⟩, ⟨27916,.truncation 2⟩, ⟨31623,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25601,.truncation 3⟩, ⟨30108,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23226,.truncation 4⟩, ⟨27397,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32423,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25293,.truncation 3⟩, ⟨25294,.neighbor⟩, ⟨25295,.truncation 3⟩, ⟨25601,.neighbor⟩, ⟨29711,.truncation 1⟩, ⟨30108,.neighbor⟩, ⟨30230,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23215,.truncation 4⟩, ⟨27397,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33223,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25293,.truncation 3⟩, ⟨25601,.neighbor⟩, ⟨29711,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23205,.truncation 4⟩, ⟨27397,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34023,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25272,.truncation 3⟩, ⟨25273,.neighbor⟩, ⟨25275,.truncation 3⟩, ⟨25601,.neighbor⟩, ⟨29711,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage715

namespace Stage716

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23231,.truncation 4⟩, ⟨27914,.truncation 2⟩, ⟨31622,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25598,.truncation 3⟩, ⟨30106,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23220,.truncation 4⟩, ⟨27394,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32422,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25291,.truncation 3⟩, ⟨25598,.neighbor⟩, ⟨29709,.truncation 1⟩, ⟨30106,.neighbor⟩, ⟨30229,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23210,.truncation 4⟩, ⟨27394,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33222,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25288,.truncation 3⟩, ⟨25289,.neighbor⟩, ⟨25290,.truncation 3⟩, ⟨25598,.neighbor⟩, ⟨29709,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23199,.truncation 4⟩, ⟨27394,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34022,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25269,.truncation 3⟩, ⟨25598,.neighbor⟩, ⟨29709,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage716

private def plans : List Plan := [⟨Stage715.overrides,Stage715.pieces⟩, ⟨Stage716.overrides,Stage716.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 716 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2315 (ordinaryHeadBands% 2315,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 714 Rebate800OrdinaryScanReads712To714.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 714<headSlot k) (high : headSlot k≤716) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 715 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 716 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 715=2315 by decide +kernel] at lower
  rw [show firstHeadScore 716=2316 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2315≤k := lower.trans starts
  have beforeEnd : k<2324 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 714 716
    Rebate800OrdinaryScanReads712To714.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads714To716

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads716To718

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage717

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23233,.truncation 4⟩, ⟨27911,.truncation 2⟩, ⟨31621,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25594,.truncation 3⟩, ⟨30104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23223,.truncation 4⟩, ⟨27391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25285,.truncation 3⟩, ⟨25286,.neighbor⟩, ⟨25287,.truncation 3⟩, ⟨25594,.neighbor⟩, ⟨29707,.truncation 1⟩, ⟨30104,.neighbor⟩, ⟨30228,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23214,.truncation 4⟩, ⟨27391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25285,.truncation 3⟩, ⟨25286,.neighbor⟩, ⟨25287,.truncation 3⟩, ⟨25594,.neighbor⟩, ⟨29707,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23205,.truncation 4⟩, ⟨27391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25267,.truncation 3⟩, ⟨25268,.neighbor⟩, ⟨25269,.truncation 3⟩, ⟨25594,.neighbor⟩, ⟨29707,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage717

namespace Stage718

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23231,.truncation 4⟩, ⟨27909,.truncation 2⟩, ⟨31620,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25591,.truncation 3⟩, ⟨30102,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23222,.truncation 4⟩, ⟨27388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32420,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25283,.truncation 3⟩, ⟨25591,.neighbor⟩, ⟨29705,.truncation 1⟩, ⟨30102,.neighbor⟩, ⟨30226,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23213,.truncation 4⟩, ⟨27388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33220,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25283,.truncation 3⟩, ⟨25591,.neighbor⟩, ⟨29705,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23204,.truncation 4⟩, ⟨27388,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34020,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25258,.truncation 3⟩, ⟨25259,.neighbor⟩, ⟨25261,.truncation 3⟩, ⟨25263,.neighbor⟩, ⟨25264,.truncation 3⟩, ⟨25265,.neighbor⟩, ⟨25267,.truncation 3⟩, ⟨25591,.neighbor⟩, ⟨29705,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage718

private def plans : List Plan := [⟨Stage717.overrides,Stage717.pieces⟩, ⟨Stage718.overrides,Stage718.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 718 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2317 (ordinaryHeadBands% 2317,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 716 Rebate800OrdinaryScanReads714To716.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 716<headSlot k) (high : headSlot k≤718) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 717 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 718 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 717=2317 by decide +kernel] at lower
  rw [show firstHeadScore 718=2318 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2317≤k := lower.trans starts
  have beforeEnd : k<2326 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 716 718
    Rebate800OrdinaryScanReads714To716.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads716To718

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads718To720

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage719

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23216,.truncation 4⟩, ⟨27907,.truncation 2⟩, ⟨31619,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25588,.truncation 3⟩, ⟨30100,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23205,.truncation 4⟩, ⟨27385,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32419,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25279,.truncation 3⟩, ⟨25280,.neighbor⟩, ⟨25283,.truncation 3⟩, ⟨25588,.neighbor⟩, ⟨29703,.truncation 1⟩, ⟨30100,.neighbor⟩, ⟨30225,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23194,.truncation 4⟩, ⟨27385,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33219,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25279,.truncation 3⟩, ⟨25280,.neighbor⟩, ⟨25281,.truncation 3⟩, ⟨25588,.neighbor⟩, ⟨29703,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23183,.truncation 4⟩, ⟨27385,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34019,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25258,.truncation 3⟩, ⟨25588,.neighbor⟩, ⟨29703,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage719

namespace Stage720

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23225,.truncation 4⟩, ⟨27904,.truncation 2⟩, ⟨31618,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25584,.truncation 3⟩, ⟨30098,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23216,.truncation 4⟩, ⟨27382,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32418,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25275,.truncation 3⟩, ⟨25276,.neighbor⟩, ⟨25277,.truncation 3⟩, ⟨25584,.neighbor⟩, ⟨29701,.truncation 1⟩, ⟨30098,.neighbor⟩, ⟨30223,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23208,.truncation 4⟩, ⟨27382,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33218,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25275,.truncation 3⟩, ⟨25584,.neighbor⟩, ⟨29701,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23200,.truncation 4⟩, ⟨27382,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34018,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25255,.truncation 3⟩, ⟨25256,.neighbor⟩, ⟨25257,.truncation 3⟩, ⟨25584,.neighbor⟩, ⟨29701,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage720

private def plans : List Plan := [⟨Stage719.overrides,Stage719.pieces⟩, ⟨Stage720.overrides,Stage720.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 720 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2319 (ordinaryHeadBands% 2319,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 718 Rebate800OrdinaryScanReads716To718.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 718<headSlot k) (high : headSlot k≤720) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 719 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 720 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 719=2319 by decide +kernel] at lower
  rw [show firstHeadScore 720=2320 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2319≤k := lower.trans starts
  have beforeEnd : k<2328 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 718 720
    Rebate800OrdinaryScanReads716To718.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads718To720

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads720To722

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage721

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23201,.truncation 4⟩, ⟨27902,.truncation 2⟩, ⟨31617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25581,.truncation 3⟩, ⟨30096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23189,.truncation 4⟩, ⟨27379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25272,.truncation 3⟩, ⟨25273,.neighbor⟩, ⟨25274,.truncation 3⟩, ⟨25581,.neighbor⟩, ⟨29699,.truncation 1⟩, ⟨30096,.neighbor⟩, ⟨30222,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23177,.truncation 4⟩, ⟨27379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25270,.truncation 3⟩, ⟨25581,.neighbor⟩, ⟨29699,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23165,.truncation 4⟩, ⟨27379,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25254,.truncation 3⟩, ⟨25581,.neighbor⟩, ⟨29699,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage721

namespace Stage722

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23186,.truncation 4⟩, ⟨27900,.truncation 2⟩, ⟨31616,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25578,.truncation 3⟩, ⟨30094,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23172,.truncation 4⟩, ⟨27376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32416,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25269,.truncation 3⟩, ⟨25578,.neighbor⟩, ⟨29697,.truncation 1⟩, ⟨30094,.neighbor⟩, ⟨30221,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23157,.truncation 4⟩, ⟨27376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33216,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25269,.truncation 3⟩, ⟨25578,.neighbor⟩, ⟨29697,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23143,.truncation 4⟩, ⟨27376,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34016,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25252,.truncation 3⟩, ⟨25578,.neighbor⟩, ⟨29697,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage722

private def plans : List Plan := [⟨Stage721.overrides,Stage721.pieces⟩, ⟨Stage722.overrides,Stage722.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 722 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2321 (ordinaryHeadBands% 2321,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 720 Rebate800OrdinaryScanReads718To720.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 720<headSlot k) (high : headSlot k≤722) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 721 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 722 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 721=2321 by decide +kernel] at lower
  rw [show firstHeadScore 722=2322 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2321≤k := lower.trans starts
  have beforeEnd : k<2330 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 720 722
    Rebate800OrdinaryScanReads718To720.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads720To722

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads722To724

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage723

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23215,.truncation 4⟩, ⟨27897,.truncation 2⟩, ⟨31615,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25574,.truncation 3⟩, ⟨30092,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23207,.truncation 4⟩, ⟨27373,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32415,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25267,.truncation 3⟩, ⟨25574,.neighbor⟩, ⟨29695,.truncation 1⟩, ⟨30092,.neighbor⟩, ⟨30220,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23199,.truncation 4⟩, ⟨27373,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33215,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25267,.truncation 3⟩, ⟨25574,.neighbor⟩, ⟨29695,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23191,.truncation 4⟩, ⟨27373,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34015,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25247,.truncation 3⟩, ⟨25248,.neighbor⟩, ⟨25249,.truncation 3⟩, ⟨25574,.neighbor⟩, ⟨29695,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage723

namespace Stage724

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23197,.truncation 4⟩, ⟨27895,.truncation 2⟩, ⟨31614,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25571,.truncation 3⟩, ⟨30090,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23186,.truncation 4⟩, ⟨27370,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32414,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25258,.truncation 3⟩, ⟨25259,.neighbor⟩, ⟨25261,.truncation 3⟩, ⟨25263,.neighbor⟩, ⟨25264,.truncation 3⟩, ⟨25265,.neighbor⟩, ⟨25267,.truncation 3⟩, ⟨25571,.neighbor⟩, ⟨29693,.truncation 1⟩, ⟨30090,.neighbor⟩, ⟨30218,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23176,.truncation 4⟩, ⟨27370,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33214,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25258,.truncation 3⟩, ⟨25259,.neighbor⟩, ⟨25261,.truncation 3⟩, ⟨25263,.neighbor⟩, ⟨25264,.truncation 3⟩, ⟨25265,.neighbor⟩, ⟨25266,.truncation 3⟩, ⟨25571,.neighbor⟩, ⟨29693,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23166,.truncation 4⟩, ⟨27370,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34014,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25244,.truncation 3⟩, ⟨25571,.neighbor⟩, ⟨29693,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage724

private def plans : List Plan := [⟨Stage723.overrides,Stage723.pieces⟩, ⟨Stage724.overrides,Stage724.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 724 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2323 (ordinaryHeadBands% 2323,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 722 Rebate800OrdinaryScanReads720To722.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 722<headSlot k) (high : headSlot k≤724) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 723 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 724 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 723=2323 by decide +kernel] at lower
  rw [show firstHeadScore 724=2324 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2323≤k := lower.trans starts
  have beforeEnd : k<2332 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 722 724
    Rebate800OrdinaryScanReads720To722.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads722To724

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads724To726

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage725

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23185,.truncation 4⟩, ⟨27893,.truncation 2⟩, ⟨31613,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25568,.truncation 3⟩, ⟨30088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23173,.truncation 4⟩, ⟨27367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25258,.truncation 3⟩, ⟨25568,.neighbor⟩, ⟨29691,.truncation 1⟩, ⟨30088,.neighbor⟩, ⟨30217,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23161,.truncation 4⟩, ⟨27367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25258,.truncation 3⟩, ⟨25568,.neighbor⟩, ⟨29691,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23149,.truncation 4⟩, ⟨27367,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25242,.truncation 3⟩, ⟨25568,.neighbor⟩, ⟨29691,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage725

namespace Stage726

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23191,.truncation 4⟩, ⟨27890,.truncation 2⟩, ⟨31612,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25564,.truncation 3⟩, ⟨30086,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23182,.truncation 4⟩, ⟨27364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32412,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25255,.truncation 3⟩, ⟨25256,.neighbor⟩, ⟨25257,.truncation 3⟩, ⟨25564,.neighbor⟩, ⟨29689,.truncation 1⟩, ⟨30086,.neighbor⟩, ⟨30216,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23172,.truncation 4⟩, ⟨27364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33212,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25255,.truncation 3⟩, ⟨25256,.neighbor⟩, ⟨25257,.truncation 3⟩, ⟨25564,.neighbor⟩, ⟨29689,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23162,.truncation 4⟩, ⟨27364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34012,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25238,.truncation 3⟩, ⟨25564,.neighbor⟩, ⟨29689,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage726

private def plans : List Plan := [⟨Stage725.overrides,Stage725.pieces⟩, ⟨Stage726.overrides,Stage726.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 726 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2325 (ordinaryHeadBands% 2325,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 724 Rebate800OrdinaryScanReads722To724.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 724<headSlot k) (high : headSlot k≤726) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 725 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 726 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 725=2325 by decide +kernel] at lower
  rw [show firstHeadScore 726=2326 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2325≤k := lower.trans starts
  have beforeEnd : k<2334 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 724 726
    Rebate800OrdinaryScanReads722To724.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads724To726

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads726To728

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage727

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23185,.truncation 4⟩, ⟨27888,.truncation 2⟩, ⟨31611,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25561,.truncation 3⟩, ⟨30084,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23175,.truncation 4⟩, ⟨27361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32411,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25254,.truncation 3⟩, ⟨25561,.neighbor⟩, ⟨29687,.truncation 1⟩, ⟨30084,.neighbor⟩, ⟨30214,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23165,.truncation 4⟩, ⟨27361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33211,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25253,.truncation 3⟩, ⟨25561,.neighbor⟩, ⟨29687,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23155,.truncation 4⟩, ⟨27361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34011,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25233,.truncation 3⟩, ⟨25561,.neighbor⟩, ⟨29687,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage727

namespace Stage728

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23172,.truncation 4⟩, ⟨27886,.truncation 2⟩, ⟨31610,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25558,.truncation 3⟩, ⟨30082,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23160,.truncation 4⟩, ⟨27358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32410,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25252,.truncation 3⟩, ⟨25558,.neighbor⟩, ⟨29685,.truncation 1⟩, ⟨30082,.neighbor⟩, ⟨30213,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23148,.truncation 4⟩, ⟨27358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33210,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25249,.truncation 3⟩, ⟨25250,.neighbor⟩, ⟨25251,.truncation 3⟩, ⟨25558,.neighbor⟩, ⟨29685,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23136,.truncation 4⟩, ⟨27358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34010,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25233,.truncation 3⟩, ⟨25558,.neighbor⟩, ⟨29685,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage728

private def plans : List Plan := [⟨Stage727.overrides,Stage727.pieces⟩, ⟨Stage728.overrides,Stage728.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 728 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2327 (ordinaryHeadBands% 2327,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 726 Rebate800OrdinaryScanReads724To726.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 726<headSlot k) (high : headSlot k≤728) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 727 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 728 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 727=2327 by decide +kernel] at lower
  rw [show firstHeadScore 728=2328 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2327≤k := lower.trans starts
  have beforeEnd : k<2336 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 726 728
    Rebate800OrdinaryScanReads724To726.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads726To728

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads728To730

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage729

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23168,.truncation 4⟩, ⟨27883,.truncation 2⟩, ⟨31609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25554,.truncation 3⟩, ⟨30080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23157,.truncation 4⟩, ⟨27356,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25249,.truncation 3⟩, ⟨25250,.neighbor⟩, ⟨25251,.truncation 3⟩, ⟨25554,.neighbor⟩, ⟨29684,.truncation 1⟩, ⟨30080,.neighbor⟩, ⟨30212,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23145,.truncation 4⟩, ⟨27356,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25247,.truncation 3⟩, ⟨25248,.neighbor⟩, ⟨25249,.truncation 3⟩, ⟨25554,.neighbor⟩, ⟨29684,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23133,.truncation 4⟩, ⟨27356,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25229,.truncation 3⟩, ⟨25554,.neighbor⟩, ⟨29684,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage729

namespace Stage730

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23182,.truncation 4⟩, ⟨27881,.truncation 2⟩, ⟨31608,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25551,.truncation 3⟩, ⟨30078,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23174,.truncation 4⟩, ⟨27353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32408,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25245,.truncation 3⟩, ⟨25551,.neighbor⟩, ⟨29682,.truncation 1⟩, ⟨30078,.neighbor⟩, ⟨30210,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23166,.truncation 4⟩, ⟨27353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33208,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25244,.truncation 3⟩, ⟨25551,.neighbor⟩, ⟨29682,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23158,.truncation 4⟩, ⟨27353,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34008,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25229,.truncation 3⟩, ⟨25551,.neighbor⟩, ⟨29682,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage730

private def plans : List Plan := [⟨Stage729.overrides,Stage729.pieces⟩, ⟨Stage730.overrides,Stage730.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 730 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2329 (ordinaryHeadBands% 2329,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 728 Rebate800OrdinaryScanReads726To728.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 728<headSlot k) (high : headSlot k≤730) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 729 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 730 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 729=2329 by decide +kernel] at lower
  rw [show firstHeadScore 730=2330 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2329≤k := lower.trans starts
  have beforeEnd : k<2338 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 728 730
    Rebate800OrdinaryScanReads726To728.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads728To730

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads730To732

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage731

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23168,.truncation 4⟩, ⟨27879,.truncation 2⟩, ⟨31607,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25548,.truncation 3⟩, ⟨30076,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23158,.truncation 4⟩, ⟨27350,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32407,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25242,.truncation 3⟩, ⟨25548,.neighbor⟩, ⟨29680,.truncation 1⟩, ⟨30076,.neighbor⟩, ⟨30209,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23147,.truncation 4⟩, ⟨27350,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33207,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25242,.truncation 3⟩, ⟨25548,.neighbor⟩, ⟨29680,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23137,.truncation 4⟩, ⟨27350,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34007,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25222,.truncation 3⟩, ⟨25224,.neighbor⟩, ⟨25226,.truncation 3⟩, ⟨25548,.neighbor⟩, ⟨29680,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage731

namespace Stage732

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23176,.truncation 4⟩, ⟨27876,.truncation 2⟩, ⟨31606,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25544,.truncation 3⟩, ⟨30074,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23168,.truncation 4⟩, ⟨27346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32406,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25234,.truncation 3⟩, ⟨25235,.neighbor⟩, ⟨25237,.truncation 3⟩, ⟨25544,.neighbor⟩, ⟨29677,.truncation 1⟩, ⟨30074,.neighbor⟩, ⟨30208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23160,.truncation 4⟩, ⟨27346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33206,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25233,.truncation 3⟩, ⟨25235,.neighbor⟩, ⟨25237,.truncation 3⟩, ⟨25544,.neighbor⟩, ⟨29677,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23152,.truncation 4⟩, ⟨27346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34006,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25217,.truncation 3⟩, ⟨25218,.neighbor⟩, ⟨25221,.truncation 3⟩, ⟨25224,.neighbor⟩, ⟨25225,.truncation 3⟩, ⟨25544,.neighbor⟩, ⟨29677,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage732

private def plans : List Plan := [⟨Stage731.overrides,Stage731.pieces⟩, ⟨Stage732.overrides,Stage732.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 732 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2331 (ordinaryHeadBands% 2331,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 730 Rebate800OrdinaryScanReads728To730.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 730<headSlot k) (high : headSlot k≤732) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 731 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 732 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 731=2331 by decide +kernel] at lower
  rw [show firstHeadScore 732=2332 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2331≤k := lower.trans starts
  have beforeEnd : k<2340 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 730 732
    Rebate800OrdinaryScanReads728To730.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads730To732

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads732To734

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage733

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23161,.truncation 4⟩, ⟨27874,.truncation 2⟩, ⟨31605,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25541,.truncation 3⟩, ⟨30072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23151,.truncation 4⟩, ⟨27343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25233,.truncation 3⟩, ⟨25541,.neighbor⟩, ⟨29675,.truncation 1⟩, ⟨30072,.neighbor⟩, ⟨30206,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23142,.truncation 4⟩, ⟨27343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25233,.truncation 3⟩, ⟨25541,.neighbor⟩, ⟨29675,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23132,.truncation 4⟩, ⟨27343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25215,.truncation 3⟩, ⟨25216,.neighbor⟩, ⟨25217,.truncation 3⟩, ⟨25218,.neighbor⟩, ⟨25220,.truncation 3⟩, ⟨25541,.neighbor⟩, ⟨29675,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage733

namespace Stage734

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23150,.truncation 4⟩, ⟨27872,.truncation 2⟩, ⟨31604,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25538,.truncation 3⟩, ⟨30070,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23138,.truncation 4⟩, ⟨27340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32404,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25232,.truncation 3⟩, ⟨25538,.neighbor⟩, ⟨29674,.truncation 1⟩, ⟨30070,.neighbor⟩, ⟨30205,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23128,.truncation 4⟩, ⟨27340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33204,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25232,.truncation 3⟩, ⟨25538,.neighbor⟩, ⟨29674,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23116,.truncation 4⟩, ⟨27340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34004,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25213,.truncation 3⟩, ⟨25538,.neighbor⟩, ⟨29674,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage734

private def plans : List Plan := [⟨Stage733.overrides,Stage733.pieces⟩, ⟨Stage734.overrides,Stage734.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 734 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2333 (ordinaryHeadBands% 2333,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 732 Rebate800OrdinaryScanReads730To732.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 732<headSlot k) (high : headSlot k≤734) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 733 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 734 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 733=2333 by decide +kernel] at lower
  rw [show firstHeadScore 734=2334 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2333≤k := lower.trans starts
  have beforeEnd : k<2342 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 732 734
    Rebate800OrdinaryScanReads730To732.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads732To734

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads734To736

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage735

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23149,.truncation 4⟩, ⟨27869,.truncation 2⟩, ⟨31603,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25534,.truncation 3⟩, ⟨30068,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23139,.truncation 4⟩, ⟨27338,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32403,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25229,.truncation 3⟩, ⟨25534,.neighbor⟩, ⟨29672,.truncation 1⟩, ⟨30068,.neighbor⟩, ⟨30204,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23129,.truncation 4⟩, ⟨27338,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33203,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25229,.truncation 3⟩, ⟨25534,.neighbor⟩, ⟨29672,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23119,.truncation 4⟩, ⟨27338,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34003,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25209,.truncation 3⟩, ⟨25210,.neighbor⟩, ⟨25212,.truncation 3⟩, ⟨25534,.neighbor⟩, ⟨29672,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage735

namespace Stage736

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23140,.truncation 4⟩, ⟨27867,.truncation 2⟩, ⟨31602,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25531,.truncation 3⟩, ⟨30066,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23129,.truncation 4⟩, ⟨27335,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32402,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25229,.truncation 3⟩, ⟨25531,.neighbor⟩, ⟨29670,.truncation 1⟩, ⟨30066,.neighbor⟩, ⟨30202,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23118,.truncation 4⟩, ⟨27335,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33202,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25226,.truncation 3⟩, ⟨25227,.neighbor⟩, ⟨25228,.truncation 3⟩, ⟨25531,.neighbor⟩, ⟨29670,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23107,.truncation 4⟩, ⟨27335,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34002,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25206,.truncation 3⟩, ⟨25207,.neighbor⟩, ⟨25209,.truncation 3⟩, ⟨25531,.neighbor⟩, ⟨29670,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage736

private def plans : List Plan := [⟨Stage735.overrides,Stage735.pieces⟩, ⟨Stage736.overrides,Stage736.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 736 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2335 (ordinaryHeadBands% 2335,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 734 Rebate800OrdinaryScanReads732To734.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 734<headSlot k) (high : headSlot k≤736) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 735 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 736 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 735=2335 by decide +kernel] at lower
  rw [show firstHeadScore 736=2336 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2335≤k := lower.trans starts
  have beforeEnd : k<2344 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 734 736
    Rebate800OrdinaryScanReads732To734.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads734To736

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads736To738

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage737

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23145,.truncation 4⟩, ⟨27865,.truncation 2⟩, ⟨31601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25528,.truncation 3⟩, ⟨30064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23135,.truncation 4⟩, ⟨27332,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25221,.truncation 3⟩, ⟨25224,.neighbor⟩, ⟨25225,.truncation 3⟩, ⟨25528,.neighbor⟩, ⟨29668,.truncation 1⟩, ⟨30064,.neighbor⟩, ⟨30201,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23126,.truncation 4⟩, ⟨27332,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25221,.truncation 3⟩, ⟨25224,.neighbor⟩, ⟨25225,.truncation 3⟩, ⟨25528,.neighbor⟩, ⟨29668,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23117,.truncation 4⟩, ⟨27332,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25201,.truncation 3⟩, ⟨25202,.neighbor⟩, ⟨25203,.truncation 3⟩, ⟨25204,.neighbor⟩, ⟨25205,.truncation 3⟩, ⟨25528,.neighbor⟩, ⟨29668,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage737

namespace Stage738

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23142,.truncation 4⟩, ⟨27862,.truncation 2⟩, ⟨31600,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25524,.truncation 3⟩, ⟨30062,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23132,.truncation 4⟩, ⟨27329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32400,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25221,.truncation 3⟩, ⟨25224,.neighbor⟩, ⟨25225,.truncation 3⟩, ⟨25524,.neighbor⟩, ⟨29666,.truncation 1⟩, ⟨30062,.neighbor⟩, ⟨30199,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23123,.truncation 4⟩, ⟨27329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33200,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25217,.truncation 3⟩, ⟨25218,.neighbor⟩, ⟨25221,.truncation 3⟩, ⟨25524,.neighbor⟩, ⟨29666,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23114,.truncation 4⟩, ⟨27329,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34000,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25201,.truncation 3⟩, ⟨25524,.neighbor⟩, ⟨29666,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage738

private def plans : List Plan := [⟨Stage737.overrides,Stage737.pieces⟩, ⟨Stage738.overrides,Stage738.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 738 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2337 (ordinaryHeadBands% 2337,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 736 Rebate800OrdinaryScanReads734To736.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 736<headSlot k) (high : headSlot k≤738) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 737 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 738 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 737=2337 by decide +kernel] at lower
  rw [show firstHeadScore 738=2338 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2337≤k := lower.trans starts
  have beforeEnd : k<2346 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 736 738
    Rebate800OrdinaryScanReads734To736.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads736To738

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads738To740

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage739

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23135,.truncation 4⟩, ⟨27860,.truncation 2⟩, ⟨31599,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25521,.truncation 3⟩, ⟨30060,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23126,.truncation 4⟩, ⟨27326,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32399,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25217,.truncation 3⟩, ⟨25218,.neighbor⟩, ⟨25221,.truncation 3⟩, ⟨25521,.neighbor⟩, ⟨29664,.truncation 1⟩, ⟨30060,.neighbor⟩, ⟨30198,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23116,.truncation 4⟩, ⟨27326,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33199,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25215,.truncation 3⟩, ⟨25218,.neighbor⟩, ⟨25219,.truncation 3⟩, ⟨25521,.neighbor⟩, ⟨29664,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23107,.truncation 4⟩, ⟨27326,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33999,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25193,.truncation 3⟩, ⟨25196,.neighbor⟩, ⟨25197,.truncation 3⟩, ⟨25521,.neighbor⟩, ⟨29664,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage739

namespace Stage740

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23136,.truncation 4⟩, ⟨27857,.truncation 2⟩, ⟨31598,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25517,.truncation 3⟩, ⟨30058,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23128,.truncation 4⟩, ⟨27323,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32398,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25213,.truncation 3⟩, ⟨25517,.neighbor⟩, ⟨29662,.truncation 1⟩, ⟨30058,.neighbor⟩, ⟨30196,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23119,.truncation 4⟩, ⟨27323,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33198,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25213,.truncation 3⟩, ⟨25517,.neighbor⟩, ⟨29662,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23110,.truncation 4⟩, ⟨27323,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33998,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25186,.truncation 3⟩, ⟨25187,.neighbor⟩, ⟨25189,.truncation 3⟩, ⟨25192,.neighbor⟩, ⟨25193,.truncation 3⟩, ⟨25517,.neighbor⟩, ⟨29662,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage740

private def plans : List Plan := [⟨Stage739.overrides,Stage739.pieces⟩, ⟨Stage740.overrides,Stage740.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 740 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2339 (ordinaryHeadBands% 2339,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 738 Rebate800OrdinaryScanReads736To738.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 738<headSlot k) (high : headSlot k≤740) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 739 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 740 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 739=2339 by decide +kernel] at lower
  rw [show firstHeadScore 740=2340 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2339≤k := lower.trans starts
  have beforeEnd : k<2348 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 738 740
    Rebate800OrdinaryScanReads736To738.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads738To740

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads740To742

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage741

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23137,.truncation 4⟩, ⟨27855,.truncation 2⟩, ⟨31597,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25514,.truncation 3⟩, ⟨30056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23129,.truncation 4⟩, ⟨27320,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25209,.truncation 3⟩, ⟨25514,.neighbor⟩, ⟨29659,.truncation 1⟩, ⟨30056,.neighbor⟩, ⟨30195,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23121,.truncation 4⟩, ⟨27320,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25209,.truncation 3⟩, ⟨25514,.neighbor⟩, ⟨29659,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23114,.truncation 4⟩, ⟨27320,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25185,.truncation 3⟩, ⟨25514,.neighbor⟩, ⟨29659,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage741

namespace Stage742

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23117,.truncation 4⟩, ⟨27852,.truncation 2⟩, ⟨31596,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25510,.truncation 3⟩, ⟨30054,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23106,.truncation 4⟩, ⟨27317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32396,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25203,.truncation 3⟩, ⟨25204,.neighbor⟩, ⟨25205,.truncation 3⟩, ⟨25207,.neighbor⟩, ⟨25208,.truncation 3⟩, ⟨25510,.neighbor⟩, ⟨29658,.truncation 1⟩, ⟨30054,.neighbor⟩, ⟨30194,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23095,.truncation 4⟩, ⟨27317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33196,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25201,.truncation 3⟩, ⟨25202,.neighbor⟩, ⟨25203,.truncation 3⟩, ⟨25204,.neighbor⟩, ⟨25205,.truncation 3⟩, ⟨25510,.neighbor⟩, ⟨29658,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23084,.truncation 4⟩, ⟨27317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33996,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25181,.truncation 3⟩, ⟨25182,.neighbor⟩, ⟨25183,.truncation 3⟩, ⟨25510,.neighbor⟩, ⟨29658,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage742

private def plans : List Plan := [⟨Stage741.overrides,Stage741.pieces⟩, ⟨Stage742.overrides,Stage742.pieces⟩]

def packed := Rebate800OrdinaryBoundary742.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2341 (ordinaryHeadBands% 2341,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 740 Rebate800OrdinaryScanReads738To740.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 740<headSlot k) (high : headSlot k≤742) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 741 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 742 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 741=2341 by decide +kernel] at lower
  rw [show firstHeadScore 742=2342 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2341≤k := lower.trans starts
  have beforeEnd : k<2350 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 740 742
    Rebate800OrdinaryScanReads738To740.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads740To742

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch710To742

theorem certified : Rebate800StageReads.CertifiedBlock 25000 710 742 Rebate800OrdinaryBoundary710.packed Rebate800OrdinaryBoundary742.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads710To712.block).append Rebate800OrdinaryScanReads712To714.block).append Rebate800OrdinaryScanReads714To716.block).append Rebate800OrdinaryScanReads716To718.block).append Rebate800OrdinaryScanReads718To720.block).append Rebate800OrdinaryScanReads720To722.block).append Rebate800OrdinaryScanReads722To724.block).append Rebate800OrdinaryScanReads724To726.block).append Rebate800OrdinaryScanReads726To728.block).append Rebate800OrdinaryScanReads728To730.block).append Rebate800OrdinaryScanReads730To732.block).append Rebate800OrdinaryScanReads732To734.block).append Rebate800OrdinaryScanReads734To736.block).append Rebate800OrdinaryScanReads736To738.block).append Rebate800OrdinaryScanReads738To740.block).append Rebate800OrdinaryScanReads740To742.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch710To742
