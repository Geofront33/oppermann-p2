import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch10To22
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads22To26

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage23

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26173,.truncation 4⟩, ⟨29449,.truncation 2⟩, ⟨32315,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27826,.truncation 3⟩, ⟨31072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26171,.truncation 4⟩, ⟨29432,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33115,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27813,.truncation 3⟩, ⟨27814,.neighbor⟩, ⟨27816,.truncation 3⟩, ⟨27826,.neighbor⟩, ⟨31054,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26170,.truncation 4⟩, ⟨29432,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33915,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27813,.truncation 3⟩, ⟨27814,.neighbor⟩, ⟨27816,.truncation 3⟩, ⟨27826,.neighbor⟩, ⟨31054,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26169,.truncation 4⟩, ⟨29432,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27813,.truncation 3⟩, ⟨27814,.neighbor⟩, ⟨27816,.truncation 3⟩, ⟨27826,.neighbor⟩, ⟨31054,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage23

namespace Stage24

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26181,.truncation 4⟩, ⟨29446,.truncation 2⟩, ⟨29447,.quadratic (2446071495039034)⟩, ⟨32314,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27823,.truncation 3⟩, ⟨31070,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26180,.truncation 4⟩, ⟨29429,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33114,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27805,.truncation 3⟩, ⟨27823,.neighbor⟩, ⟨31051,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26179,.truncation 4⟩, ⟨29429,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33914,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27805,.truncation 3⟩, ⟨27823,.neighbor⟩, ⟨31051,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26178,.truncation 4⟩, ⟨29429,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27805,.truncation 3⟩, ⟨27823,.neighbor⟩, ⟨31051,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage24

namespace Stage25

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29173,.truncation 3⟩, ⟨29444,.truncation 2⟩, ⟨29445,.quadratic (2446387619218600)⟩, ⟨32313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27820,.truncation 3⟩, ⟨31069,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29173,.truncation 3⟩, ⟨29426,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27805,.truncation 3⟩, ⟨27820,.neighbor⟩, ⟨31050,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29173,.truncation 3⟩, ⟨29426,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27805,.truncation 3⟩, ⟨27820,.neighbor⟩, ⟨31050,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29173,.truncation 3⟩, ⟨29426,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27805,.truncation 3⟩, ⟨27820,.neighbor⟩, ⟨31050,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage25

namespace Stage26

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26159,.truncation 4⟩, ⟨29442,.truncation 2⟩, ⟨32312,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27817,.truncation 3⟩, ⟨31068,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26157,.truncation 4⟩, ⟨29423,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33112,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27802,.truncation 3⟩, ⟨27803,.neighbor⟩, ⟨27804,.truncation 3⟩, ⟨27817,.neighbor⟩, ⟨31048,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26155,.truncation 4⟩, ⟨29423,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33912,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27802,.truncation 3⟩, ⟨27803,.neighbor⟩, ⟨27804,.truncation 3⟩, ⟨27817,.neighbor⟩, ⟨31048,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26154,.truncation 4⟩, ⟨29423,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27802,.truncation 3⟩, ⟨27803,.neighbor⟩, ⟨27804,.truncation 3⟩, ⟨27817,.neighbor⟩, ⟨31048,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage26

private def plans : List Plan := [⟨Stage23.overrides,Stage23.pieces⟩, ⟨Stage24.overrides,Stage24.pieces⟩, ⟨Stage25.overrides,Stage25.pieces⟩, ⟨Stage26.overrides,Stage26.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 26 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1623 (ordinaryHeadBands% 1623,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 22 Rebate800OrdinaryScanBatch10To22.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 26 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch10To22.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 22<k) (last : k≤26) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch10To22.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 22<headSlot k) (high : headSlot k≤26) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 23 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 26 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 23=1623 by decide +kernel] at lower
  rw [show firstHeadScore 26=1626 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1623≤k := lower.trans starts
  have beforeEnd : k<1634 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 23 27 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanBatch10To22.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads22To26

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads26To30

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage27

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26177,.truncation 4⟩, ⟨29440,.truncation 2⟩, ⟨32311,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27813,.truncation 3⟩, ⟨31066,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26175,.truncation 4⟩, ⟨29420,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33111,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27793,.truncation 3⟩, ⟨27813,.neighbor⟩, ⟨31045,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26173,.truncation 4⟩, ⟨29420,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33911,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27793,.truncation 3⟩, ⟨27813,.neighbor⟩, ⟨31045,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26171,.truncation 4⟩, ⟨29420,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27793,.truncation 3⟩, ⟨27813,.neighbor⟩, ⟨31045,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage27

namespace Stage28

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26148,.truncation 4⟩, ⟨29437,.truncation 2⟩, ⟨29438,.quadratic (2447494012494099)⟩, ⟨32310,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27810,.truncation 3⟩, ⟨31065,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26146,.truncation 4⟩, ⟨29416,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33110,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27793,.truncation 3⟩, ⟨27810,.neighbor⟩, ⟨31043,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26144,.truncation 4⟩, ⟨29416,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33910,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27793,.truncation 3⟩, ⟨27810,.neighbor⟩, ⟨31043,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26143,.truncation 4⟩, ⟨29416,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27793,.truncation 3⟩, ⟨27810,.neighbor⟩, ⟨31043,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage28

namespace Stage29

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29436,.truncation 2⟩, ⟨32309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30790,.truncation 2⟩, ⟨31064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29414,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30790,.truncation 2⟩, ⟨31042,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29414,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30790,.truncation 2⟩, ⟨31042,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29414,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30790,.truncation 2⟩, ⟨31042,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage29

namespace Stage30

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26154,.truncation 4⟩, ⟨29433,.truncation 2⟩, ⟨29434,.quadratic (2448125144763705)⟩, ⟨32308,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27804,.truncation 3⟩, ⟨31063,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26151,.truncation 4⟩, ⟨29411,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33108,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27782,.truncation 3⟩, ⟨27804,.neighbor⟩, ⟨31040,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26150,.truncation 4⟩, ⟨29411,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33908,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27782,.truncation 3⟩, ⟨27804,.neighbor⟩, ⟨31040,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26149,.truncation 4⟩, ⟨29411,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27782,.truncation 3⟩, ⟨27804,.neighbor⟩, ⟨31040,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage30

private def plans : List Plan := [⟨Stage27.overrides,Stage27.pieces⟩, ⟨Stage28.overrides,Stage28.pieces⟩, ⟨Stage29.overrides,Stage29.pieces⟩, ⟨Stage30.overrides,Stage30.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 30 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1627 (ordinaryHeadBands% 1627,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 26 Rebate800OrdinaryScanReads22To26.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 30 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads22To26.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 26<k) (last : k≤30) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads22To26.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 26<headSlot k) (high : headSlot k≤30) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 27 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 30 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 27=1627 by decide +kernel] at lower
  rw [show firstHeadScore 30=1630 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1627≤k := lower.trans starts
  have beforeEnd : k<1638 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 27 31 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads22To26.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads26To30

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads30To34

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage31

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26149,.truncation 4⟩, ⟨29431,.truncation 2⟩, ⟨32307,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27800,.truncation 3⟩, ⟨31062,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26146,.truncation 4⟩, ⟨29408,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33107,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27778,.truncation 3⟩, ⟨27800,.neighbor⟩, ⟨31037,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26145,.truncation 4⟩, ⟨29408,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33907,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27778,.truncation 3⟩, ⟨27800,.neighbor⟩, ⟨31037,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26143,.truncation 4⟩, ⟨29408,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27778,.truncation 3⟩, ⟨27800,.neighbor⟩, ⟨31037,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage31

namespace Stage32

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26144,.truncation 4⟩, ⟨29428,.truncation 2⟩, ⟨29429,.quadratic (2448912762210475)⟩, ⟨32306,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27797,.truncation 3⟩, ⟨31060,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26141,.truncation 4⟩, ⟨29405,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33106,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27773,.truncation 3⟩, ⟨27797,.neighbor⟩, ⟨31035,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26139,.truncation 4⟩, ⟨29405,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27773,.truncation 3⟩, ⟨27797,.neighbor⟩, ⟨31035,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26138,.truncation 4⟩, ⟨29405,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27773,.truncation 3⟩, ⟨27797,.neighbor⟩, ⟨31035,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage32

namespace Stage33

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26123,.truncation 4⟩, ⟨29426,.truncation 2⟩, ⟨29427,.quadratic (2449227056407757)⟩, ⟨32305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27794,.truncation 3⟩, ⟨31059,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26120,.truncation 4⟩, ⟨29401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27773,.truncation 3⟩, ⟨27794,.neighbor⟩, ⟨31033,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26118,.truncation 4⟩, ⟨29401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27773,.truncation 3⟩, ⟨27794,.neighbor⟩, ⟨31033,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26117,.truncation 4⟩, ⟨29401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27773,.truncation 3⟩, ⟨27794,.neighbor⟩, ⟨31033,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage33

namespace Stage34

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26118,.truncation 4⟩, ⟨29424,.truncation 2⟩, ⟨32304,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27791,.truncation 3⟩, ⟨31058,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26115,.truncation 4⟩, ⟨29399,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33104,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27769,.truncation 3⟩, ⟨27770,.neighbor⟩, ⟨27771,.truncation 3⟩, ⟨27791,.neighbor⟩, ⟨31031,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26113,.truncation 4⟩, ⟨29399,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33904,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27769,.truncation 3⟩, ⟨27770,.neighbor⟩, ⟨27771,.truncation 3⟩, ⟨27791,.neighbor⟩, ⟨31031,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26112,.truncation 4⟩, ⟨29399,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27769,.truncation 3⟩, ⟨27770,.neighbor⟩, ⟨27771,.truncation 3⟩, ⟨27791,.neighbor⟩, ⟨31031,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage34

private def plans : List Plan := [⟨Stage31.overrides,Stage31.pieces⟩, ⟨Stage32.overrides,Stage32.pieces⟩, ⟨Stage33.overrides,Stage33.pieces⟩, ⟨Stage34.overrides,Stage34.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 34 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1631 (ordinaryHeadBands% 1631,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 30 Rebate800OrdinaryScanReads26To30.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 34 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads26To30.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 30<k) (last : k≤34) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads26To30.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 30<headSlot k) (high : headSlot k≤34) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 31 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 34 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 31=1631 by decide +kernel] at lower
  rw [show firstHeadScore 34=1634 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1631≤k := lower.trans starts
  have beforeEnd : k<1642 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 31 35 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads26To30.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads30To34

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads34To38

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage35

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26147,.truncation 4⟩, ⟨29421,.truncation 2⟩, ⟨29422,.quadratic (2450012375807098)⟩, ⟨32303,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27787,.truncation 3⟩, ⟨31056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26145,.truncation 4⟩, ⟨29395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33103,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27761,.truncation 3⟩, ⟨27787,.neighbor⟩, ⟨31028,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26144,.truncation 4⟩, ⟨29395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33903,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27761,.truncation 3⟩, ⟨27787,.neighbor⟩, ⟨31028,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26142,.truncation 4⟩, ⟨29395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27761,.truncation 3⟩, ⟨27787,.neighbor⟩, ⟨31028,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage35

namespace Stage36

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26107,.truncation 4⟩, ⟨29419,.truncation 2⟩, ⟨32302,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27784,.truncation 3⟩, ⟨31055,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26104,.truncation 4⟩, ⟨29391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33102,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27761,.truncation 3⟩, ⟨27784,.neighbor⟩, ⟨31026,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26102,.truncation 4⟩, ⟨29391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27761,.truncation 3⟩, ⟨27784,.neighbor⟩, ⟨31026,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26100,.truncation 4⟩, ⟨29391,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27761,.truncation 3⟩, ⟨27784,.neighbor⟩, ⟨31026,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage36

namespace Stage37

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29137,.truncation 3⟩, ⟨29417,.truncation 2⟩, ⟨32301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27781,.truncation 3⟩, ⟨31054,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29137,.truncation 3⟩, ⟨29389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27761,.truncation 3⟩, ⟨27781,.neighbor⟩, ⟨31025,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29137,.truncation 3⟩, ⟨29389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27761,.truncation 3⟩, ⟨27781,.neighbor⟩, ⟨31025,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29137,.truncation 3⟩, ⟨29389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27761,.truncation 3⟩, ⟨27781,.neighbor⟩, ⟨31025,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage37

namespace Stage38

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29134,.truncation 3⟩, ⟨29415,.truncation 2⟩, ⟨29416,.quadratic (2450950947639015)⟩, ⟨32300,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27778,.truncation 3⟩, ⟨31053,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29134,.truncation 3⟩, ⟨29387,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33100,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27761,.truncation 3⟩, ⟨27778,.neighbor⟩, ⟨31024,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29134,.truncation 3⟩, ⟨29387,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33900,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27761,.truncation 3⟩, ⟨27778,.neighbor⟩, ⟨31024,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29134,.truncation 3⟩, ⟨29387,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27761,.truncation 3⟩, ⟨27778,.neighbor⟩, ⟨31024,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage38

private def plans : List Plan := [⟨Stage35.overrides,Stage35.pieces⟩, ⟨Stage36.overrides,Stage36.pieces⟩, ⟨Stage37.overrides,Stage37.pieces⟩, ⟨Stage38.overrides,Stage38.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 38 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1635 (ordinaryHeadBands% 1635,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 34 Rebate800OrdinaryScanReads30To34.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 38 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads30To34.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 34<k) (last : k≤38) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads30To34.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 34<headSlot k) (high : headSlot k≤38) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 35 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 38 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 35=1635 by decide +kernel] at lower
  rw [show firstHeadScore 38=1638 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1635≤k := lower.trans starts
  have beforeEnd : k<1646 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 35 39 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads30To34.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads34To38

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch22To38

noncomputable def packed := Rebate800OrdinaryScanReads34To38.packed

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 38 packed.read :=
  Rebate800OrdinaryScanReads34To38.state large fits band scope side

theorem covered : Rebate800StageReads.CoveredStages 25000 23 39 := (((Rebate800OrdinaryScanReads22To26.covered).append Rebate800OrdinaryScanReads26To30.covered).append Rebate800OrdinaryScanReads30To34.covered).append Rebate800OrdinaryScanReads34To38.covered

#print axioms covered

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch22To38
