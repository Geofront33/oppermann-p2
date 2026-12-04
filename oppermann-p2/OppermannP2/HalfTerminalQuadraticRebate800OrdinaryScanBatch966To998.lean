import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary966
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary998

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads966To968

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage967

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22123,.truncation 4⟩, ⟨27327,.truncation 2⟩, ⟨31371,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24760,.truncation 3⟩, ⟨29604,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22109,.truncation 4⟩, ⟨26648,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32171,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24483,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨24485,.truncation 3⟩, ⟨24760,.neighbor⟩, ⟨29214,.truncation 1⟩, ⟨29604,.neighbor⟩, ⟨29893,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22095,.truncation 4⟩, ⟨26648,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32971,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24483,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨24485,.truncation 3⟩, ⟨24760,.neighbor⟩, ⟨29214,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22081,.truncation 4⟩, ⟨26648,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33771,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24443,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨24446,.truncation 3⟩, ⟨24760,.neighbor⟩, ⟨29214,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage967

namespace Stage968

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22129,.truncation 4⟩, ⟨27324,.truncation 2⟩, ⟨31370,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24756,.truncation 3⟩, ⟨29602,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22117,.truncation 4⟩, ⟨26645,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32170,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24479,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24483,.truncation 3⟩, ⟨24484,.neighbor⟩, ⟨24485,.truncation 3⟩, ⟨24756,.neighbor⟩, ⟨29211,.truncation 1⟩, ⟨29602,.neighbor⟩, ⟨29892,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22105,.truncation 4⟩, ⟨26645,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32970,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24478,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24483,.truncation 3⟩, ⟨24756,.neighbor⟩, ⟨29211,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22093,.truncation 4⟩, ⟨26645,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24443,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨24445,.truncation 3⟩, ⟨24756,.neighbor⟩, ⟨29211,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage968

private def plans : List Plan := [⟨Stage967.overrides,Stage967.pieces⟩, ⟨Stage968.overrides,Stage968.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 968 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2567 (ordinaryHeadBands% 2567,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 966 Rebate800OrdinaryBoundary966.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 966<headSlot k) (high : headSlot k≤968) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 967 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 968 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 967=2567 by decide +kernel] at lower
  rw [show firstHeadScore 968=2568 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2567≤k := lower.trans starts
  have beforeEnd : k<2576 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 966 968
    Rebate800OrdinaryBoundary966.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads966To968

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads968To970

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage969

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22113,.truncation 4⟩, ⟨27322,.truncation 2⟩, ⟨31369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24753,.truncation 3⟩, ⟨29600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22099,.truncation 4⟩, ⟨26642,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24478,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24483,.truncation 3⟩, ⟨24753,.neighbor⟩, ⟨29210,.truncation 1⟩, ⟨29600,.neighbor⟩, ⟨29890,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22085,.truncation 4⟩, ⟨26642,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24472,.truncation 3⟩, ⟨24473,.neighbor⟩, ⟨24475,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24481,.truncation 3⟩, ⟨24753,.neighbor⟩, ⟨29210,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22071,.truncation 4⟩, ⟨26642,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24435,.truncation 3⟩, ⟨24436,.neighbor⟩, ⟨24437,.truncation 3⟩, ⟨24438,.neighbor⟩, ⟨24439,.truncation 3⟩, ⟨24753,.neighbor⟩, ⟨29210,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage969

namespace Stage970

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22118,.truncation 4⟩, ⟨27320,.truncation 2⟩, ⟨31368,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24750,.truncation 3⟩, ⟨29598,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22105,.truncation 4⟩, ⟨26639,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32168,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24472,.truncation 3⟩, ⟨24473,.neighbor⟩, ⟨24475,.truncation 3⟩, ⟨24480,.neighbor⟩, ⟨24481,.truncation 3⟩, ⟨24750,.neighbor⟩, ⟨29208,.truncation 1⟩, ⟨29598,.neighbor⟩, ⟨29889,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22093,.truncation 4⟩, ⟨26639,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32968,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24472,.truncation 3⟩, ⟨24473,.neighbor⟩, ⟨24474,.truncation 3⟩, ⟨24750,.neighbor⟩, ⟨29208,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22080,.truncation 4⟩, ⟨26639,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33768,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24432,.truncation 3⟩, ⟨24433,.neighbor⟩, ⟨24435,.truncation 3⟩, ⟨24438,.neighbor⟩, ⟨24439,.truncation 3⟩, ⟨24750,.neighbor⟩, ⟨29208,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage970

private def plans : List Plan := [⟨Stage969.overrides,Stage969.pieces⟩, ⟨Stage970.overrides,Stage970.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 970 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2569 (ordinaryHeadBands% 2569,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 968 Rebate800OrdinaryScanReads966To968.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 968<headSlot k) (high : headSlot k≤970) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 969 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 970 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 969=2569 by decide +kernel] at lower
  rw [show firstHeadScore 970=2570 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2569≤k := lower.trans starts
  have beforeEnd : k<2578 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 968 970
    Rebate800OrdinaryScanReads966To968.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads968To970

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads970To972

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage971

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22116,.truncation 4⟩, ⟨27317,.truncation 2⟩, ⟨31367,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24746,.truncation 3⟩, ⟨29596,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22105,.truncation 4⟩, ⟨26635,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32167,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24469,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨24472,.truncation 3⟩, ⟨24473,.neighbor⟩, ⟨24474,.truncation 3⟩, ⟨24746,.neighbor⟩, ⟨29205,.truncation 1⟩, ⟨29596,.neighbor⟩, ⟨29887,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22093,.truncation 4⟩, ⟨26635,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32967,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24467,.truncation 3⟩, ⟨24468,.neighbor⟩, ⟨24469,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨24472,.truncation 3⟩, ⟨24746,.neighbor⟩, ⟨29205,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22081,.truncation 4⟩, ⟨26635,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33767,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24425,.truncation 3⟩, ⟨24426,.neighbor⟩, ⟨24428,.truncation 3⟩, ⟨24430,.neighbor⟩, ⟨24431,.truncation 3⟩, ⟨24433,.neighbor⟩, ⟨24434,.truncation 3⟩, ⟨24746,.neighbor⟩, ⟨29205,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage971

namespace Stage972

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22102,.truncation 4⟩, ⟨27315,.truncation 2⟩, ⟨31366,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24743,.truncation 3⟩, ⟨29594,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22088,.truncation 4⟩, ⟨26632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32166,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24467,.truncation 3⟩, ⟨24470,.neighbor⟩, ⟨24471,.truncation 3⟩, ⟨24743,.neighbor⟩, ⟨29203,.truncation 1⟩, ⟨29594,.neighbor⟩, ⟨29886,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22074,.truncation 4⟩, ⟨26632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32966,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24464,.truncation 3⟩, ⟨24466,.neighbor⟩, ⟨24467,.truncation 3⟩, ⟨24743,.neighbor⟩, ⟨29203,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22061,.truncation 4⟩, ⟨26632,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24425,.truncation 3⟩, ⟨24426,.neighbor⟩, ⟨24428,.truncation 3⟩, ⟨24743,.neighbor⟩, ⟨29203,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage972

private def plans : List Plan := [⟨Stage971.overrides,Stage971.pieces⟩, ⟨Stage972.overrides,Stage972.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 972 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2571 (ordinaryHeadBands% 2571,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 970 Rebate800OrdinaryScanReads968To970.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 970<headSlot k) (high : headSlot k≤972) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 971 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 972 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 971=2571 by decide +kernel] at lower
  rw [show firstHeadScore 972=2572 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2571≤k := lower.trans starts
  have beforeEnd : k<2580 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 970 972
    Rebate800OrdinaryScanReads968To970.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads970To972

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads972To974

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage973

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22091,.truncation 4⟩, ⟨27313,.truncation 2⟩, ⟨31365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24740,.truncation 3⟩, ⟨29592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22075,.truncation 4⟩, ⟨26630,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24464,.truncation 3⟩, ⟨24466,.neighbor⟩, ⟨24467,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨29202,.truncation 1⟩, ⟨29592,.neighbor⟩, ⟨29885,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22060,.truncation 4⟩, ⟨26630,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24460,.truncation 3⟩, ⟨24461,.neighbor⟩, ⟨24463,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨29202,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22045,.truncation 4⟩, ⟨26630,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24419,.truncation 3⟩, ⟨24420,.neighbor⟩, ⟨24423,.truncation 3⟩, ⟨24424,.neighbor⟩, ⟨24425,.truncation 3⟩, ⟨24740,.neighbor⟩, ⟨29202,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage973

namespace Stage974

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22098,.truncation 4⟩, ⟨27310,.truncation 2⟩, ⟨31364,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24736,.truncation 3⟩, ⟨29590,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22084,.truncation 4⟩, ⟨26627,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32164,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24460,.truncation 3⟩, ⟨24461,.neighbor⟩, ⟨24463,.truncation 3⟩, ⟨24736,.neighbor⟩, ⟨29200,.truncation 1⟩, ⟨29590,.neighbor⟩, ⟨29884,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22072,.truncation 4⟩, ⟨26627,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32964,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24460,.truncation 3⟩, ⟨24461,.neighbor⟩, ⟨24463,.truncation 3⟩, ⟨24736,.neighbor⟩, ⟨29200,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22058,.truncation 4⟩, ⟨26627,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33764,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24419,.truncation 3⟩, ⟨24736,.neighbor⟩, ⟨29200,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage974

private def plans : List Plan := [⟨Stage973.overrides,Stage973.pieces⟩, ⟨Stage974.overrides,Stage974.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 974 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2573 (ordinaryHeadBands% 2573,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 972 Rebate800OrdinaryScanReads970To972.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 972<headSlot k) (high : headSlot k≤974) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 973 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 974 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 973=2573 by decide +kernel] at lower
  rw [show firstHeadScore 974=2574 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2573≤k := lower.trans starts
  have beforeEnd : k<2582 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 972 974
    Rebate800OrdinaryScanReads970To972.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads972To974

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads974To976

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage975

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22095,.truncation 4⟩, ⟨27308,.truncation 2⟩, ⟨31363,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24733,.truncation 3⟩, ⟨29588,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22082,.truncation 4⟩, ⟨26624,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32163,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24460,.truncation 3⟩, ⟨24461,.neighbor⟩, ⟨24463,.truncation 3⟩, ⟨24733,.neighbor⟩, ⟨29198,.truncation 1⟩, ⟨29588,.neighbor⟩, ⟨29882,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22069,.truncation 4⟩, ⟨26624,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32963,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24455,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨24459,.truncation 3⟩, ⟨24733,.neighbor⟩, ⟨29198,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22056,.truncation 4⟩, ⟨26624,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33763,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24413,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨24415,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨24419,.truncation 3⟩, ⟨24733,.neighbor⟩, ⟨29198,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage975

namespace Stage976

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22080,.truncation 4⟩, ⟨27306,.truncation 2⟩, ⟨31362,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24730,.truncation 3⟩, ⟨29586,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22064,.truncation 4⟩, ⟨26621,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32162,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24455,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨24459,.truncation 3⟩, ⟨24730,.neighbor⟩, ⟨29196,.truncation 1⟩, ⟨29586,.neighbor⟩, ⟨29881,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22050,.truncation 4⟩, ⟨26621,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32962,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24455,.truncation 3⟩, ⟨24457,.neighbor⟩, ⟨24458,.truncation 3⟩, ⟨24730,.neighbor⟩, ⟨29196,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22035,.truncation 4⟩, ⟨26621,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24411,.truncation 3⟩, ⟨24412,.neighbor⟩, ⟨24413,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨24415,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨24418,.truncation 3⟩, ⟨24730,.neighbor⟩, ⟨29196,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage976

private def plans : List Plan := [⟨Stage975.overrides,Stage975.pieces⟩, ⟨Stage976.overrides,Stage976.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 976 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2575 (ordinaryHeadBands% 2575,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 974 Rebate800OrdinaryScanReads972To974.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 974<headSlot k) (high : headSlot k≤976) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 975 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 976 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 975=2575 by decide +kernel] at lower
  rw [show firstHeadScore 976=2576 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2575≤k := lower.trans starts
  have beforeEnd : k<2584 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 974 976
    Rebate800OrdinaryScanReads972To974.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads974To976

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads976To978

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage977

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22077,.truncation 4⟩, ⟨27303,.truncation 2⟩, ⟨31361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24726,.truncation 3⟩, ⟨29584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22063,.truncation 4⟩, ⟨26618,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24455,.truncation 3⟩, ⟨24726,.neighbor⟩, ⟨29194,.truncation 1⟩, ⟨29584,.neighbor⟩, ⟨29880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22048,.truncation 4⟩, ⟨26618,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24448,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24454,.truncation 3⟩, ⟨24726,.neighbor⟩, ⟨29194,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22034,.truncation 4⟩, ⟨26618,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24407,.truncation 3⟩, ⟨24408,.neighbor⟩, ⟨24411,.truncation 3⟩, ⟨24726,.neighbor⟩, ⟨29194,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage977

namespace Stage978

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22077,.truncation 4⟩, ⟨27301,.truncation 2⟩, ⟨31360,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24723,.truncation 3⟩, ⟨29582,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22063,.truncation 4⟩, ⟨26615,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32160,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24448,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24454,.truncation 3⟩, ⟨24723,.neighbor⟩, ⟨29192,.truncation 1⟩, ⟨29582,.neighbor⟩, ⟨29878,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22050,.truncation 4⟩, ⟨26615,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32960,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24447,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24453,.truncation 3⟩, ⟨24723,.neighbor⟩, ⟨29192,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22036,.truncation 4⟩, ⟨26615,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33760,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24407,.truncation 3⟩, ⟨24408,.neighbor⟩, ⟨24409,.truncation 3⟩, ⟨24723,.neighbor⟩, ⟨29192,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage978

private def plans : List Plan := [⟨Stage977.overrides,Stage977.pieces⟩, ⟨Stage978.overrides,Stage978.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 978 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2577 (ordinaryHeadBands% 2577,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 976 Rebate800OrdinaryScanReads974To976.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 976<headSlot k) (high : headSlot k≤978) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 977 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 978 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 977=2577 by decide +kernel] at lower
  rw [show firstHeadScore 978=2578 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2577≤k := lower.trans starts
  have beforeEnd : k<2586 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 976 978
    Rebate800OrdinaryScanReads974To976.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads976To978

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads978To980

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage979

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22079,.truncation 4⟩, ⟨27299,.truncation 2⟩, ⟨31359,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24720,.truncation 3⟩, ⟨29580,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22066,.truncation 4⟩, ⟨26612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32159,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24447,.truncation 3⟩, ⟨24450,.neighbor⟩, ⟨24451,.truncation 3⟩, ⟨24452,.neighbor⟩, ⟨24453,.truncation 3⟩, ⟨24720,.neighbor⟩, ⟨29190,.truncation 1⟩, ⟨29580,.neighbor⟩, ⟨29877,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22054,.truncation 4⟩, ⟨26612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32959,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24443,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨24446,.truncation 3⟩, ⟨24720,.neighbor⟩, ⟨29190,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22041,.truncation 4⟩, ⟨26612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33759,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24403,.truncation 3⟩, ⟨24405,.neighbor⟩, ⟨24407,.truncation 3⟩, ⟨24720,.neighbor⟩, ⟨29190,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage979

namespace Stage980

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22077,.truncation 4⟩, ⟨27296,.truncation 2⟩, ⟨31358,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24716,.truncation 3⟩, ⟨29578,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22065,.truncation 4⟩, ⟨26609,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32158,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24443,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨24445,.truncation 3⟩, ⟨24716,.neighbor⟩, ⟨29188,.truncation 1⟩, ⟨29578,.neighbor⟩, ⟨29876,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22053,.truncation 4⟩, ⟨26609,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32958,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24443,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨24445,.truncation 3⟩, ⟨24716,.neighbor⟩, ⟨29188,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22041,.truncation 4⟩, ⟨26609,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24401,.truncation 3⟩, ⟨24405,.neighbor⟩, ⟨24406,.truncation 3⟩, ⟨24716,.neighbor⟩, ⟨29188,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage980

private def plans : List Plan := [⟨Stage979.overrides,Stage979.pieces⟩, ⟨Stage980.overrides,Stage980.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 980 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2579 (ordinaryHeadBands% 2579,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 978 Rebate800OrdinaryScanReads976To978.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 978<headSlot k) (high : headSlot k≤980) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 979 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 980 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 979=2579 by decide +kernel] at lower
  rw [show firstHeadScore 980=2580 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2579≤k := lower.trans starts
  have beforeEnd : k<2588 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 978 980
    Rebate800OrdinaryScanReads976To978.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads978To980

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads980To982

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage981

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22061,.truncation 4⟩, ⟨27294,.truncation 2⟩, ⟨31357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24713,.truncation 3⟩, ⟨29576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22047,.truncation 4⟩, ⟨26606,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24443,.truncation 3⟩, ⟨24444,.neighbor⟩, ⟨24445,.truncation 3⟩, ⟨24713,.neighbor⟩, ⟨29186,.truncation 1⟩, ⟨29576,.neighbor⟩, ⟨29874,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22033,.truncation 4⟩, ⟨26606,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24435,.truncation 3⟩, ⟨24436,.neighbor⟩, ⟨24437,.truncation 3⟩, ⟨24438,.neighbor⟩, ⟨24439,.truncation 3⟩, ⟨24442,.neighbor⟩, ⟨24443,.truncation 3⟩, ⟨24713,.neighbor⟩, ⟨29186,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22019,.truncation 4⟩, ⟨26606,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24397,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24400,.truncation 3⟩, ⟨24713,.neighbor⟩, ⟨29186,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage981

namespace Stage982

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22069,.truncation 4⟩, ⟨27292,.truncation 2⟩, ⟨31356,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24710,.truncation 3⟩, ⟨29574,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22057,.truncation 4⟩, ⟨26603,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32156,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24435,.truncation 3⟩, ⟨24438,.neighbor⟩, ⟨24439,.truncation 3⟩, ⟨24710,.neighbor⟩, ⟨29184,.truncation 1⟩, ⟨29574,.neighbor⟩, ⟨29873,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22046,.truncation 4⟩, ⟨26603,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32956,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24432,.truncation 3⟩, ⟨24433,.neighbor⟩, ⟨24435,.truncation 3⟩, ⟨24438,.neighbor⟩, ⟨24439,.truncation 3⟩, ⟨24710,.neighbor⟩, ⟨29184,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22034,.truncation 4⟩, ⟨26603,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33756,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24396,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24399,.truncation 3⟩, ⟨24710,.neighbor⟩, ⟨29184,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage982

private def plans : List Plan := [⟨Stage981.overrides,Stage981.pieces⟩, ⟨Stage982.overrides,Stage982.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 982 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2581 (ordinaryHeadBands% 2581,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 980 Rebate800OrdinaryScanReads978To980.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 980<headSlot k) (high : headSlot k≤982) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 981 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 982 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 981=2581 by decide +kernel] at lower
  rw [show firstHeadScore 982=2582 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2581≤k := lower.trans starts
  have beforeEnd : k<2590 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 980 982
    Rebate800OrdinaryScanReads978To980.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads980To982

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads982To984

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage983

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22056,.truncation 4⟩, ⟨27289,.truncation 2⟩, ⟨31355,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24706,.truncation 3⟩, ⟨29572,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22043,.truncation 4⟩, ⟨26600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32155,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24432,.truncation 3⟩, ⟨24433,.neighbor⟩, ⟨24435,.truncation 3⟩, ⟨24438,.neighbor⟩, ⟨24439,.truncation 3⟩, ⟨24706,.neighbor⟩, ⟨29182,.truncation 1⟩, ⟨29572,.neighbor⟩, ⟨29872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22029,.truncation 4⟩, ⟨26600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32955,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24428,.truncation 3⟩, ⟨24430,.neighbor⟩, ⟨24431,.truncation 3⟩, ⟨24433,.neighbor⟩, ⟨24435,.truncation 3⟩, ⟨24706,.neighbor⟩, ⟨29182,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22015,.truncation 4⟩, ⟨26600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33755,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24396,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24399,.truncation 3⟩, ⟨24706,.neighbor⟩, ⟨29182,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage983

namespace Stage984

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22056,.truncation 4⟩, ⟨27287,.truncation 2⟩, ⟨31354,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24703,.truncation 3⟩, ⟨29570,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22043,.truncation 4⟩, ⟨26597,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32154,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24425,.truncation 3⟩, ⟨24426,.neighbor⟩, ⟨24428,.truncation 3⟩, ⟨24430,.neighbor⟩, ⟨24431,.truncation 3⟩, ⟨24433,.neighbor⟩, ⟨24435,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨29180,.truncation 1⟩, ⟨29570,.neighbor⟩, ⟨29870,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22031,.truncation 4⟩, ⟨26597,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32954,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24425,.truncation 3⟩, ⟨24426,.neighbor⟩, ⟨24428,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨29180,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22018,.truncation 4⟩, ⟨26597,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24391,.truncation 3⟩, ⟨24392,.neighbor⟩, ⟨24393,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨24395,.truncation 3⟩, ⟨24703,.neighbor⟩, ⟨29180,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage984

private def plans : List Plan := [⟨Stage983.overrides,Stage983.pieces⟩, ⟨Stage984.overrides,Stage984.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 984 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2583 (ordinaryHeadBands% 2583,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 982 Rebate800OrdinaryScanReads980To982.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 982<headSlot k) (high : headSlot k≤984) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 983 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 984 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 983=2583 by decide +kernel] at lower
  rw [show firstHeadScore 984=2584 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2583≤k := lower.trans starts
  have beforeEnd : k<2592 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 982 984
    Rebate800OrdinaryScanReads980To982.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads982To984

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads984To986

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage985

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22040,.truncation 4⟩, ⟨27285,.truncation 2⟩, ⟨31353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24700,.truncation 3⟩, ⟨29568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22025,.truncation 4⟩, ⟨26594,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24425,.truncation 3⟩, ⟨24426,.neighbor⟩, ⟨24428,.truncation 3⟩, ⟨24700,.neighbor⟩, ⟨29178,.truncation 1⟩, ⟨29568,.neighbor⟩, ⟨29869,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22010,.truncation 4⟩, ⟨26594,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24419,.truncation 3⟩, ⟨24420,.neighbor⟩, ⟨24423,.truncation 3⟩, ⟨24424,.neighbor⟩, ⟨24425,.truncation 3⟩, ⟨24700,.neighbor⟩, ⟨29178,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21996,.truncation 4⟩, ⟨26594,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24390,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨24395,.truncation 3⟩, ⟨24700,.neighbor⟩, ⟨29178,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage985

namespace Stage986

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22033,.truncation 4⟩, ⟨27282,.truncation 2⟩, ⟨31352,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24696,.truncation 3⟩, ⟨29566,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22017,.truncation 4⟩, ⟨26591,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32152,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24419,.truncation 3⟩, ⟨24420,.neighbor⟩, ⟨24423,.truncation 3⟩, ⟨24424,.neighbor⟩, ⟨24425,.truncation 3⟩, ⟨24696,.neighbor⟩, ⟨29176,.truncation 1⟩, ⟨29566,.neighbor⟩, ⟨29868,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22002,.truncation 4⟩, ⟨26591,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32952,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24419,.truncation 3⟩, ⟨24420,.neighbor⟩, ⟨24423,.truncation 3⟩, ⟨24696,.neighbor⟩, ⟨29176,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21987,.truncation 4⟩, ⟨26591,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33752,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24382,.truncation 3⟩, ⟨24383,.neighbor⟩, ⟨24385,.truncation 3⟩, ⟨24386,.neighbor⟩, ⟨24387,.truncation 3⟩, ⟨24696,.neighbor⟩, ⟨29176,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage986

private def plans : List Plan := [⟨Stage985.overrides,Stage985.pieces⟩, ⟨Stage986.overrides,Stage986.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 986 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2585 (ordinaryHeadBands% 2585,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 984 Rebate800OrdinaryScanReads982To984.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 984<headSlot k) (high : headSlot k≤986) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 985 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 986 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 985=2585 by decide +kernel] at lower
  rw [show firstHeadScore 986=2586 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2585≤k := lower.trans starts
  have beforeEnd : k<2594 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 984 986
    Rebate800OrdinaryScanReads982To984.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads984To986

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads986To988

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage987

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22039,.truncation 4⟩, ⟨27280,.truncation 2⟩, ⟨31351,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24693,.truncation 3⟩, ⟨29564,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22025,.truncation 4⟩, ⟨26588,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32151,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24419,.truncation 3⟩, ⟨24421,.neighbor⟩, ⟨24423,.truncation 3⟩, ⟨24693,.neighbor⟩, ⟨29174,.truncation 1⟩, ⟨29564,.neighbor⟩, ⟨29866,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22011,.truncation 4⟩, ⟨26588,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32951,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24419,.truncation 3⟩, ⟨24693,.neighbor⟩, ⟨29174,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21998,.truncation 4⟩, ⟨26588,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33751,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24382,.truncation 3⟩, ⟨24383,.neighbor⟩, ⟨24384,.truncation 3⟩, ⟨24693,.neighbor⟩, ⟨29174,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage987

namespace Stage988

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22036,.truncation 4⟩, ⟨27278,.truncation 2⟩, ⟨31350,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24690,.truncation 3⟩, ⟨29562,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22024,.truncation 4⟩, ⟨26585,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32150,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24416,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨24419,.truncation 3⟩, ⟨24690,.neighbor⟩, ⟨29172,.truncation 1⟩, ⟨29562,.neighbor⟩, ⟨29865,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22010,.truncation 4⟩, ⟨26585,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32950,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24413,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨24415,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨24418,.truncation 3⟩, ⟨24690,.neighbor⟩, ⟨29172,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21997,.truncation 4⟩, ⟨26585,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24372,.truncation 3⟩, ⟨24373,.neighbor⟩, ⟨24376,.truncation 3⟩, ⟨24377,.neighbor⟩, ⟨24379,.truncation 3⟩, ⟨24690,.neighbor⟩, ⟨29172,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage988

private def plans : List Plan := [⟨Stage987.overrides,Stage987.pieces⟩, ⟨Stage988.overrides,Stage988.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 988 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2587 (ordinaryHeadBands% 2587,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 986 Rebate800OrdinaryScanReads984To986.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 986<headSlot k) (high : headSlot k≤988) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 987 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 988 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 987=2587 by decide +kernel] at lower
  rw [show firstHeadScore 988=2588 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2587≤k := lower.trans starts
  have beforeEnd : k<2596 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 986 988
    Rebate800OrdinaryScanReads984To986.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads986To988

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads988To990

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage989

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22027,.truncation 4⟩, ⟨27275,.truncation 2⟩, ⟨31349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24686,.truncation 3⟩, ⟨29560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22013,.truncation 4⟩, ⟨26582,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24413,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨24415,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨24418,.truncation 3⟩, ⟨24686,.neighbor⟩, ⟨29170,.truncation 1⟩, ⟨29560,.neighbor⟩, ⟨29864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21999,.truncation 4⟩, ⟨26582,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24411,.truncation 3⟩, ⟨24412,.neighbor⟩, ⟨24413,.truncation 3⟩, ⟨24686,.neighbor⟩, ⟨29170,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21986,.truncation 4⟩, ⟨26582,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24372,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨24375,.truncation 3⟩, ⟨24686,.neighbor⟩, ⟨29170,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage989

namespace Stage990

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22017,.truncation 4⟩, ⟨27273,.truncation 2⟩, ⟨31348,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24683,.truncation 3⟩, ⟨29558,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22001,.truncation 4⟩, ⟨26579,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32148,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24411,.truncation 3⟩, ⟨24412,.neighbor⟩, ⟨24413,.truncation 3⟩, ⟨24683,.neighbor⟩, ⟨29168,.truncation 1⟩, ⟨29558,.neighbor⟩, ⟨29862,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21986,.truncation 4⟩, ⟨26579,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32948,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24407,.truncation 3⟩, ⟨24408,.neighbor⟩, ⟨24411,.truncation 3⟩, ⟨24683,.neighbor⟩, ⟨29168,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21971,.truncation 4⟩, ⟨26579,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33748,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24366,.truncation 3⟩, ⟨24367,.neighbor⟩, ⟨24371,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨24375,.truncation 3⟩, ⟨24683,.neighbor⟩, ⟨29168,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage990

private def plans : List Plan := [⟨Stage989.overrides,Stage989.pieces⟩, ⟨Stage990.overrides,Stage990.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 990 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2589 (ordinaryHeadBands% 2589,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 988 Rebate800OrdinaryScanReads986To988.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 988<headSlot k) (high : headSlot k≤990) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 989 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 990 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 989=2589 by decide +kernel] at lower
  rw [show firstHeadScore 990=2590 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2589≤k := lower.trans starts
  have beforeEnd : k<2598 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 988 990
    Rebate800OrdinaryScanReads986To988.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads988To990

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads990To992

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage991

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22014,.truncation 4⟩, ⟨27271,.truncation 2⟩, ⟨31347,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24680,.truncation 3⟩, ⟨29556,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21999,.truncation 4⟩, ⟨26576,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32147,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24407,.truncation 3⟩, ⟨24408,.neighbor⟩, ⟨24411,.truncation 3⟩, ⟨24680,.neighbor⟩, ⟨29166,.truncation 1⟩, ⟨29556,.neighbor⟩, ⟨29861,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21984,.truncation 4⟩, ⟨26576,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32947,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24407,.truncation 3⟩, ⟨24408,.neighbor⟩, ⟨24409,.truncation 3⟩, ⟨24680,.neighbor⟩, ⟨29166,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21970,.truncation 4⟩, ⟨26576,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33747,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24364,.truncation 3⟩, ⟨24680,.neighbor⟩, ⟨29166,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage991

namespace Stage992

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22015,.truncation 4⟩, ⟨27268,.truncation 2⟩, ⟨31346,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24676,.truncation 3⟩, ⟨29554,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22002,.truncation 4⟩, ⟨26573,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32146,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24407,.truncation 3⟩, ⟨24676,.neighbor⟩, ⟨29164,.truncation 1⟩, ⟨29554,.neighbor⟩, ⟨29860,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21988,.truncation 4⟩, ⟨26573,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32946,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24403,.truncation 3⟩, ⟨24405,.neighbor⟩, ⟨24407,.truncation 3⟩, ⟨24676,.neighbor⟩, ⟨29164,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21974,.truncation 4⟩, ⟨26573,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24361,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24363,.truncation 3⟩, ⟨24676,.neighbor⟩, ⟨29164,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage992

private def plans : List Plan := [⟨Stage991.overrides,Stage991.pieces⟩, ⟨Stage992.overrides,Stage992.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 992 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2591 (ordinaryHeadBands% 2591,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 990 Rebate800OrdinaryScanReads988To990.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 990<headSlot k) (high : headSlot k≤992) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 991 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 992 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 991=2591 by decide +kernel] at lower
  rw [show firstHeadScore 992=2592 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2591≤k := lower.trans starts
  have beforeEnd : k<2600 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 990 992
    Rebate800OrdinaryScanReads988To990.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads990To992

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads992To994

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage993

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22007,.truncation 4⟩, ⟨27266,.truncation 2⟩, ⟨31345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24673,.truncation 3⟩, ⟨29552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21993,.truncation 4⟩, ⟨26570,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24403,.truncation 3⟩, ⟨24405,.neighbor⟩, ⟨24407,.truncation 3⟩, ⟨24673,.neighbor⟩, ⟨29162,.truncation 1⟩, ⟨29552,.neighbor⟩, ⟨29858,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21978,.truncation 4⟩, ⟨26570,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24401,.truncation 3⟩, ⟨24405,.neighbor⟩, ⟨24406,.truncation 3⟩, ⟨24673,.neighbor⟩, ⟨29162,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21964,.truncation 4⟩, ⟨26570,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24361,.truncation 3⟩, ⟨24362,.neighbor⟩, ⟨24363,.truncation 3⟩, ⟨24673,.neighbor⟩, ⟨29162,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage993

namespace Stage994

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22014,.truncation 4⟩, ⟨27264,.truncation 2⟩, ⟨31344,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24670,.truncation 3⟩, ⟨29550,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22002,.truncation 4⟩, ⟨26567,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32144,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24400,.truncation 3⟩, ⟨24670,.neighbor⟩, ⟨29160,.truncation 1⟩, ⟨29550,.neighbor⟩, ⟨29857,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21989,.truncation 4⟩, ⟨26567,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32944,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24397,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24400,.truncation 3⟩, ⟨24670,.neighbor⟩, ⟨29160,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21977,.truncation 4⟩, ⟨26567,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33744,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24356,.truncation 3⟩, ⟨24358,.neighbor⟩, ⟨24360,.truncation 3⟩, ⟨24670,.neighbor⟩, ⟨29160,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage994

private def plans : List Plan := [⟨Stage993.overrides,Stage993.pieces⟩, ⟨Stage994.overrides,Stage994.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 994 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2593 (ordinaryHeadBands% 2593,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 992 Rebate800OrdinaryScanReads990To992.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 992<headSlot k) (high : headSlot k≤994) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 993 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 994 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 993=2593 by decide +kernel] at lower
  rw [show firstHeadScore 994=2594 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2593≤k := lower.trans starts
  have beforeEnd : k<2602 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 992 994
    Rebate800OrdinaryScanReads990To992.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads992To994

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads994To996

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage995

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22005,.truncation 4⟩, ⟨27261,.truncation 2⟩, ⟨31343,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24666,.truncation 3⟩, ⟨29548,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21992,.truncation 4⟩, ⟨26564,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32143,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24397,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24400,.truncation 3⟩, ⟨24666,.neighbor⟩, ⟨29158,.truncation 1⟩, ⟨29548,.neighbor⟩, ⟨29856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21979,.truncation 4⟩, ⟨26564,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32943,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24396,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24399,.truncation 3⟩, ⟨24666,.neighbor⟩, ⟨29158,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21966,.truncation 4⟩, ⟨26564,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33743,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24353,.truncation 3⟩, ⟨24355,.neighbor⟩, ⟨24356,.truncation 3⟩, ⟨24666,.neighbor⟩, ⟨29158,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage995

namespace Stage996

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22001,.truncation 4⟩, ⟨27259,.truncation 2⟩, ⟨31342,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24663,.truncation 3⟩, ⟨29546,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21988,.truncation 4⟩, ⟨26561,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32142,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24396,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24399,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨29156,.truncation 1⟩, ⟨29546,.neighbor⟩, ⟨29854,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21975,.truncation 4⟩, ⟨26561,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32942,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24396,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24399,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨29156,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21962,.truncation 4⟩, ⟨26561,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24347,.truncation 3⟩, ⟨24350,.neighbor⟩, ⟨24352,.truncation 3⟩, ⟨24663,.neighbor⟩, ⟨29156,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage996

private def plans : List Plan := [⟨Stage995.overrides,Stage995.pieces⟩, ⟨Stage996.overrides,Stage996.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 996 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2595 (ordinaryHeadBands% 2595,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 994 Rebate800OrdinaryScanReads992To994.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 994<headSlot k) (high : headSlot k≤996) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 995 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 996 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 995=2595 by decide +kernel] at lower
  rw [show firstHeadScore 996=2596 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2595≤k := lower.trans starts
  have beforeEnd : k<2604 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 994 996
    Rebate800OrdinaryScanReads992To994.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads994To996

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads996To998

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage997

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21985,.truncation 4⟩, ⟨27257,.truncation 2⟩, ⟨31341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24660,.truncation 3⟩, ⟨29544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21969,.truncation 4⟩, ⟨26558,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24396,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨24399,.truncation 3⟩, ⟨24660,.neighbor⟩, ⟨29154,.truncation 1⟩, ⟨29544,.neighbor⟩, ⟨29853,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21954,.truncation 4⟩, ⟨26558,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24393,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨24395,.truncation 3⟩, ⟨24660,.neighbor⟩, ⟨29154,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21939,.truncation 4⟩, ⟨26558,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24347,.truncation 3⟩, ⟨24350,.neighbor⟩, ⟨24351,.truncation 3⟩, ⟨24660,.neighbor⟩, ⟨29154,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage997

namespace Stage998

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21995,.truncation 4⟩, ⟨27254,.truncation 2⟩, ⟨31340,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24656,.truncation 3⟩, ⟨29542,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21983,.truncation 4⟩, ⟨26555,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32140,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24391,.truncation 3⟩, ⟨24392,.neighbor⟩, ⟨24393,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨24395,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨29152,.truncation 1⟩, ⟨29542,.neighbor⟩, ⟨29852,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21970,.truncation 4⟩, ⟨26555,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32940,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24390,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨24395,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨29152,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21957,.truncation 4⟩, ⟨26555,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33740,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24341,.truncation 3⟩, ⟨24342,.neighbor⟩, ⟨24344,.truncation 3⟩, ⟨24345,.neighbor⟩, ⟨24346,.truncation 3⟩, ⟨24656,.neighbor⟩, ⟨29152,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage998

private def plans : List Plan := [⟨Stage997.overrides,Stage997.pieces⟩, ⟨Stage998.overrides,Stage998.pieces⟩]

def packed := Rebate800OrdinaryBoundary998.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2597 (ordinaryHeadBands% 2597,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 996 Rebate800OrdinaryScanReads994To996.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 996<headSlot k) (high : headSlot k≤998) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 997 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 998 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 997=2597 by decide +kernel] at lower
  rw [show firstHeadScore 998=2598 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2597≤k := lower.trans starts
  have beforeEnd : k<2606 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 996 998
    Rebate800OrdinaryScanReads994To996.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads996To998

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch966To998

theorem certified : Rebate800StageReads.CertifiedBlock 25000 966 998 Rebate800OrdinaryBoundary966.packed Rebate800OrdinaryBoundary998.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads966To968.block).append Rebate800OrdinaryScanReads968To970.block).append Rebate800OrdinaryScanReads970To972.block).append Rebate800OrdinaryScanReads972To974.block).append Rebate800OrdinaryScanReads974To976.block).append Rebate800OrdinaryScanReads976To978.block).append Rebate800OrdinaryScanReads978To980.block).append Rebate800OrdinaryScanReads980To982.block).append Rebate800OrdinaryScanReads982To984.block).append Rebate800OrdinaryScanReads984To986.block).append Rebate800OrdinaryScanReads986To988.block).append Rebate800OrdinaryScanReads988To990.block).append Rebate800OrdinaryScanReads990To992.block).append Rebate800OrdinaryScanReads992To994.block).append Rebate800OrdinaryScanReads994To996.block).append Rebate800OrdinaryScanReads996To998.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch966To998
