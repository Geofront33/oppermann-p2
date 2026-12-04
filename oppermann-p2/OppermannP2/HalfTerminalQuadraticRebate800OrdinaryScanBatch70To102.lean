import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch38To70
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads70To74

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage71

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29345,.truncation 2⟩, ⟨32267,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30706,.truncation 2⟩, ⟨31015,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29291,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33067,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30706,.truncation 2⟩, ⟨30961,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29291,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33867,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30706,.truncation 2⟩, ⟨30961,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29291,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30706,.truncation 2⟩, ⟨30961,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage71

namespace Stage72

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25979,.truncation 4⟩, ⟨29342,.truncation 2⟩, ⟨29343,.quadratic (2462244169702204)⟩, ⟨32266,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27671,.truncation 3⟩, ⟨31014,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25974,.truncation 4⟩, ⟨29288,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33066,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27624,.truncation 3⟩, ⟨27671,.neighbor⟩, ⟨30959,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25970,.truncation 4⟩, ⟨29288,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27624,.truncation 3⟩, ⟨27671,.neighbor⟩, ⟨30959,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25966,.truncation 4⟩, ⟨29288,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27624,.truncation 3⟩, ⟨27671,.neighbor⟩, ⟨30959,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage72

namespace Stage73

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25953,.truncation 4⟩, ⟨29340,.truncation 2⟩, ⟨32265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27668,.truncation 3⟩, ⟨31013,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25945,.truncation 4⟩, ⟨29285,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27622,.truncation 3⟩, ⟨27623,.neighbor⟩, ⟨27624,.truncation 3⟩, ⟨27668,.neighbor⟩, ⟨30957,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25939,.truncation 4⟩, ⟨29285,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27622,.truncation 3⟩, ⟨27623,.neighbor⟩, ⟨27624,.truncation 3⟩, ⟨27668,.neighbor⟩, ⟨30957,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25936,.truncation 4⟩, ⟨29285,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27622,.truncation 3⟩, ⟨27623,.neighbor⟩, ⟨27624,.truncation 3⟩, ⟨27668,.neighbor⟩, ⟨30957,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage73

namespace Stage74

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25970,.truncation 4⟩, ⟨29338,.truncation 2⟩, ⟨32264,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27664,.truncation 3⟩, ⟨31012,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25965,.truncation 4⟩, ⟨29282,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33064,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27617,.truncation 3⟩, ⟨27664,.neighbor⟩, ⟨30955,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25961,.truncation 4⟩, ⟨29282,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33864,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27617,.truncation 3⟩, ⟨27664,.neighbor⟩, ⟨30955,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25956,.truncation 4⟩, ⟨29282,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27617,.truncation 3⟩, ⟨27664,.neighbor⟩, ⟨30955,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage74

private def plans : List Plan := [⟨Stage71.overrides,Stage71.pieces⟩, ⟨Stage72.overrides,Stage72.pieces⟩, ⟨Stage73.overrides,Stage73.pieces⟩, ⟨Stage74.overrides,Stage74.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 74 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1671 (ordinaryHeadBands% 1671,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 70 Rebate800OrdinaryScanBatch38To70.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 74 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch38To70.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 70<k) (last : k≤74) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch38To70.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 70<headSlot k) (high : headSlot k≤74) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 71 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 74 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 71=1671 by decide +kernel] at lower
  rw [show firstHeadScore 74=1674 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1671≤k := lower.trans starts
  have beforeEnd : k<1682 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 71 75 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanBatch38To70.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads70To74

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads74To78

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage75

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25965,.truncation 4⟩, ⟨29335,.truncation 2⟩, ⟨29336,.quadratic (2463313368932990)⟩, ⟨32263,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27661,.truncation 3⟩, ⟨31010,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25960,.truncation 4⟩, ⟨29279,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33063,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27609,.truncation 3⟩, ⟨27661,.neighbor⟩, ⟨30953,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25956,.truncation 4⟩, ⟨29279,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33863,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27609,.truncation 3⟩, ⟨27661,.neighbor⟩, ⟨30953,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25951,.truncation 4⟩, ⟨29279,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27609,.truncation 3⟩, ⟨27661,.neighbor⟩, ⟨30953,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage75

namespace Stage76

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25970,.truncation 4⟩, ⟨29333,.truncation 2⟩, ⟨32262,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27657,.truncation 3⟩, ⟨31009,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25967,.truncation 4⟩, ⟨29275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33062,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27601,.truncation 3⟩, ⟨27602,.neighbor⟩, ⟨27604,.truncation 3⟩, ⟨27657,.neighbor⟩, ⟨30950,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25964,.truncation 4⟩, ⟨29275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27601,.truncation 3⟩, ⟨27602,.neighbor⟩, ⟨27604,.truncation 3⟩, ⟨27657,.neighbor⟩, ⟨30950,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25961,.truncation 4⟩, ⟨29275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27601,.truncation 3⟩, ⟨27602,.neighbor⟩, ⟨27604,.truncation 3⟩, ⟨27657,.neighbor⟩, ⟨30950,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage76

namespace Stage77

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25933,.truncation 4⟩, ⟨29331,.truncation 2⟩, ⟨32261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27654,.truncation 3⟩, ⟨31007,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25924,.truncation 4⟩, ⟨29272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27600,.truncation 3⟩, ⟨27654,.neighbor⟩, ⟨30948,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25917,.truncation 4⟩, ⟨29272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27600,.truncation 3⟩, ⟨27654,.neighbor⟩, ⟨30948,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25915,.truncation 4⟩, ⟨29272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27600,.truncation 3⟩, ⟨27654,.neighbor⟩, ⟨30948,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage77

namespace Stage78

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25951,.truncation 4⟩, ⟨29328,.truncation 2⟩, ⟨29329,.quadratic (2464379138866136)⟩, ⟨32260,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27651,.truncation 3⟩, ⟨31006,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25946,.truncation 4⟩, ⟨29269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33060,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27600,.truncation 3⟩, ⟨27651,.neighbor⟩, ⟨30946,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25941,.truncation 4⟩, ⟨29269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33860,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27600,.truncation 3⟩, ⟨27651,.neighbor⟩, ⟨30946,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25936,.truncation 4⟩, ⟨29269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27600,.truncation 3⟩, ⟨27651,.neighbor⟩, ⟨30946,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage78

private def plans : List Plan := [⟨Stage75.overrides,Stage75.pieces⟩, ⟨Stage76.overrides,Stage76.pieces⟩, ⟨Stage77.overrides,Stage77.pieces⟩, ⟨Stage78.overrides,Stage78.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 78 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1675 (ordinaryHeadBands% 1675,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 74 Rebate800OrdinaryScanReads70To74.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 78 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads70To74.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 74<k) (last : k≤78) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads70To74.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 74<headSlot k) (high : headSlot k≤78) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 75 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 78 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 75=1675 by decide +kernel] at lower
  rw [show firstHeadScore 78=1678 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1675≤k := lower.trans starts
  have beforeEnd : k<1686 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 75 79 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads70To74.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads74To78

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads78To82

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage79

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25924,.truncation 4⟩, ⟨29326,.truncation 2⟩, ⟨32259,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27648,.truncation 3⟩, ⟨31005,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25914,.truncation 4⟩, ⟨29266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33059,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27597,.truncation 3⟩, ⟨27648,.neighbor⟩, ⟨30944,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25907,.truncation 4⟩, ⟨29266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33859,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27597,.truncation 3⟩, ⟨27648,.neighbor⟩, ⟨30944,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25904,.truncation 4⟩, ⟨29266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27597,.truncation 3⟩, ⟨27648,.neighbor⟩, ⟨30944,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage79

namespace Stage80

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25918,.truncation 4⟩, ⟨29324,.truncation 2⟩, ⟨32258,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27644,.truncation 3⟩, ⟨31004,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25908,.truncation 4⟩, ⟨29263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33058,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27594,.truncation 3⟩, ⟨27644,.neighbor⟩, ⟨30942,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25902,.truncation 4⟩, ⟨29263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27594,.truncation 3⟩, ⟨27644,.neighbor⟩, ⟨30942,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25899,.truncation 4⟩, ⟨29263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27593,.truncation 3⟩, ⟨27644,.neighbor⟩, ⟨30942,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage80

namespace Stage81

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25913,.truncation 4⟩, ⟨29322,.truncation 2⟩, ⟨32257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27641,.truncation 3⟩, ⟨31003,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25903,.truncation 4⟩, ⟨29260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27592,.truncation 3⟩, ⟨27641,.neighbor⟩, ⟨30940,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25897,.truncation 4⟩, ⟨29260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27592,.truncation 3⟩, ⟨27641,.neighbor⟩, ⟨30940,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25894,.truncation 4⟩, ⟨29260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27592,.truncation 3⟩, ⟨27641,.neighbor⟩, ⟨30940,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage81

namespace Stage82

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25933,.truncation 4⟩, ⟨29320,.truncation 2⟩, ⟨32256,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27638,.truncation 3⟩, ⟨31001,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25927,.truncation 4⟩, ⟨29257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33056,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27586,.truncation 3⟩, ⟨27638,.neighbor⟩, ⟨30938,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25922,.truncation 4⟩, ⟨29257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33856,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27586,.truncation 3⟩, ⟨27638,.neighbor⟩, ⟨30938,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25917,.truncation 4⟩, ⟨29257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27586,.truncation 3⟩, ⟨27638,.neighbor⟩, ⟨30938,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage82

private def plans : List Plan := [⟨Stage79.overrides,Stage79.pieces⟩, ⟨Stage80.overrides,Stage80.pieces⟩, ⟨Stage81.overrides,Stage81.pieces⟩, ⟨Stage82.overrides,Stage82.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 82 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1679 (ordinaryHeadBands% 1679,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 78 Rebate800OrdinaryScanReads74To78.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 82 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads74To78.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 78<k) (last : k≤82) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads74To78.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 78<headSlot k) (high : headSlot k≤82) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 79 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 82 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 79=1679 by decide +kernel] at lower
  rw [show firstHeadScore 82=1682 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1679≤k := lower.trans starts
  have beforeEnd : k<1690 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 79 83 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads74To78.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads78To82

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads82To86

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage83

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25904,.truncation 4⟩, ⟨29318,.truncation 2⟩, ⟨32255,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27635,.truncation 3⟩, ⟨31000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25893,.truncation 4⟩, ⟨29254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33055,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27584,.truncation 3⟩, ⟨27635,.neighbor⟩, ⟨30936,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25887,.truncation 4⟩, ⟨29254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33855,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27584,.truncation 3⟩, ⟨27635,.neighbor⟩, ⟨30936,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25884,.truncation 4⟩, ⟨29254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27584,.truncation 3⟩, ⟨27635,.neighbor⟩, ⟨30936,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage83

namespace Stage84

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25856,.truncation 4⟩, ⟨29316,.truncation 2⟩, ⟨32254,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27632,.truncation 3⟩, ⟨30999,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25849,.truncation 4⟩, ⟨29252,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33054,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27580,.truncation 3⟩, ⟨27632,.neighbor⟩, ⟨30935,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25844,.truncation 4⟩, ⟨29252,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27580,.truncation 3⟩, ⟨27632,.neighbor⟩, ⟨30935,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25841,.truncation 4⟩, ⟨29252,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27580,.truncation 3⟩, ⟨27632,.neighbor⟩, ⟨30935,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage84

namespace Stage85

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25919,.truncation 4⟩, ⟨29313,.truncation 2⟩, ⟨29314,.quadratic (2466653716767350)⟩, ⟨32253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27629,.truncation 3⟩, ⟨30998,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25914,.truncation 4⟩, ⟨29249,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27576,.truncation 3⟩, ⟨27629,.neighbor⟩, ⟨30933,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25908,.truncation 4⟩, ⟨29249,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27576,.truncation 3⟩, ⟨27629,.neighbor⟩, ⟨30933,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25903,.truncation 4⟩, ⟨29249,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27576,.truncation 3⟩, ⟨27629,.neighbor⟩, ⟨30933,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage85

namespace Stage86

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25925,.truncation 4⟩, ⟨29311,.truncation 2⟩, ⟨32252,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27625,.truncation 3⟩, ⟨30997,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25922,.truncation 4⟩, ⟨29246,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33052,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27565,.truncation 3⟩, ⟨27625,.neighbor⟩, ⟨30930,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25919,.truncation 4⟩, ⟨29246,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33852,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27565,.truncation 3⟩, ⟨27625,.neighbor⟩, ⟨30930,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25916,.truncation 4⟩, ⟨29246,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27565,.truncation 3⟩, ⟨27625,.neighbor⟩, ⟨30930,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage86

private def plans : List Plan := [⟨Stage83.overrides,Stage83.pieces⟩, ⟨Stage84.overrides,Stage84.pieces⟩, ⟨Stage85.overrides,Stage85.pieces⟩, ⟨Stage86.overrides,Stage86.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 86 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1683 (ordinaryHeadBands% 1683,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 82 Rebate800OrdinaryScanReads78To82.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 86 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads78To82.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 82<k) (last : k≤86) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads78To82.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 82<headSlot k) (high : headSlot k≤86) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 83 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 86 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 83=1683 by decide +kernel] at lower
  rw [show firstHeadScore 86=1686 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1683≤k := lower.trans starts
  have beforeEnd : k<1694 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 83 87 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads78To82.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads82To86

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads86To90

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage87

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25839,.truncation 4⟩, ⟨29309,.truncation 2⟩, ⟨32251,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27622,.truncation 3⟩, ⟨30996,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25832,.truncation 4⟩, ⟨29243,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33051,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27565,.truncation 3⟩, ⟨27622,.neighbor⟩, ⟨30929,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25827,.truncation 4⟩, ⟨29243,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33851,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27565,.truncation 3⟩, ⟨27622,.neighbor⟩, ⟨30929,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25824,.truncation 4⟩, ⟨29243,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27565,.truncation 3⟩, ⟨27622,.neighbor⟩, ⟨30929,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage87

namespace Stage88

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25905,.truncation 4⟩, ⟨29307,.truncation 2⟩, ⟨32250,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27619,.truncation 3⟩, ⟨30994,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25900,.truncation 4⟩, ⟨29240,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33050,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27561,.truncation 3⟩, ⟨27619,.neighbor⟩, ⟨30927,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25894,.truncation 4⟩, ⟨29240,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27561,.truncation 3⟩, ⟨27619,.neighbor⟩, ⟨30927,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25888,.truncation 4⟩, ⟨29240,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27560,.truncation 3⟩, ⟨27619,.neighbor⟩, ⟨30927,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage88

namespace Stage89

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25900,.truncation 4⟩, ⟨29304,.truncation 2⟩, ⟨29305,.quadratic (2468013260311057)⟩, ⟨32249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27616,.truncation 3⟩, ⟨30993,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25895,.truncation 4⟩, ⟨29237,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27560,.truncation 3⟩, ⟨27616,.neighbor⟩, ⟨30925,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25889,.truncation 4⟩, ⟨29237,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27560,.truncation 3⟩, ⟨27616,.neighbor⟩, ⟨30925,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25883,.truncation 4⟩, ⟨29237,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27560,.truncation 3⟩, ⟨27616,.neighbor⟩, ⟨30925,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage89

namespace Stage90

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25896,.truncation 4⟩, ⟨29302,.truncation 2⟩, ⟨32248,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27612,.truncation 3⟩, ⟨30992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25890,.truncation 4⟩, ⟨29234,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33048,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27553,.truncation 3⟩, ⟨27612,.neighbor⟩, ⟨30922,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25884,.truncation 4⟩, ⟨29234,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33848,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27553,.truncation 3⟩, ⟨27612,.neighbor⟩, ⟨30922,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25878,.truncation 4⟩, ⟨29234,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27553,.truncation 3⟩, ⟨27612,.neighbor⟩, ⟨30922,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage90

private def plans : List Plan := [⟨Stage87.overrides,Stage87.pieces⟩, ⟨Stage88.overrides,Stage88.pieces⟩, ⟨Stage89.overrides,Stage89.pieces⟩, ⟨Stage90.overrides,Stage90.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 90 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1687 (ordinaryHeadBands% 1687,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 86 Rebate800OrdinaryScanReads82To86.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 90 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads82To86.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 86<k) (last : k≤90) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads82To86.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 86<headSlot k) (high : headSlot k≤90) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 87 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 90 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 87=1687 by decide +kernel] at lower
  rw [show firstHeadScore 90=1690 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1687≤k := lower.trans starts
  have beforeEnd : k<1698 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 87 91 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads82To86.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads86To90

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads90To94

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage91

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25912,.truncation 4⟩, ⟨29299,.truncation 2⟩, ⟨29300,.quadratic (2468766622893061)⟩, ⟨32247,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27609,.truncation 3⟩, ⟨30990,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25911,.truncation 4⟩, ⟨29230,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33047,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27540,.truncation 3⟩, ⟨27609,.neighbor⟩, ⟨30919,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25909,.truncation 4⟩, ⟨29230,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33847,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27540,.truncation 3⟩, ⟨27609,.neighbor⟩, ⟨30919,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25908,.truncation 4⟩, ⟨29230,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27540,.truncation 3⟩, ⟨27609,.neighbor⟩, ⟨30919,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage91

namespace Stage92

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25857,.truncation 4⟩, ⟨29297,.truncation 2⟩, ⟨32246,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27605,.truncation 3⟩, ⟨30989,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25845,.truncation 4⟩, ⟨29227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33046,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27540,.truncation 3⟩, ⟨27605,.neighbor⟩, ⟨30918,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25840,.truncation 4⟩, ⟨29227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27540,.truncation 3⟩, ⟨27605,.neighbor⟩, ⟨30918,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25836,.truncation 4⟩, ⟨29227,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27540,.truncation 3⟩, ⟨27605,.neighbor⟩, ⟨30918,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage92

namespace Stage93

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨28969,.truncation 3⟩, ⟨29296,.truncation 2⟩, ⟨32245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27603,.truncation 3⟩, ⟨30988,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨28969,.truncation 3⟩, ⟨29224,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27540,.truncation 3⟩, ⟨27603,.neighbor⟩, ⟨30917,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28969,.truncation 3⟩, ⟨29224,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27540,.truncation 3⟩, ⟨27603,.neighbor⟩, ⟨30917,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨28969,.truncation 3⟩, ⟨29224,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27540,.truncation 3⟩, ⟨27603,.neighbor⟩, ⟨30917,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage93

namespace Stage94

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25889,.truncation 4⟩, ⟨29293,.truncation 2⟩, ⟨32244,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27599,.truncation 3⟩, ⟨30987,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25886,.truncation 4⟩, ⟨29222,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33044,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27540,.truncation 3⟩, ⟨27599,.neighbor⟩, ⟨30914,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25882,.truncation 4⟩, ⟨29222,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33844,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27540,.truncation 3⟩, ⟨27599,.neighbor⟩, ⟨30914,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25879,.truncation 4⟩, ⟨29222,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27540,.truncation 3⟩, ⟨27599,.neighbor⟩, ⟨30914,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage94

private def plans : List Plan := [⟨Stage91.overrides,Stage91.pieces⟩, ⟨Stage92.overrides,Stage92.pieces⟩, ⟨Stage93.overrides,Stage93.pieces⟩, ⟨Stage94.overrides,Stage94.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 94 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1691 (ordinaryHeadBands% 1691,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 90 Rebate800OrdinaryScanReads86To90.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 94 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads86To90.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 90<k) (last : k≤94) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads86To90.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 90<headSlot k) (high : headSlot k≤94) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 91 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 94 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 91=1691 by decide +kernel] at lower
  rw [show firstHeadScore 94=1694 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1691≤k := lower.trans starts
  have beforeEnd : k<1702 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 91 95 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads86To90.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads90To94

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads94To98

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage95

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25872,.truncation 4⟩, ⟨29291,.truncation 2⟩, ⟨32243,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27596,.truncation 3⟩, ⟨30986,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25866,.truncation 4⟩, ⟨29218,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33043,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27535,.truncation 3⟩, ⟨27596,.neighbor⟩, ⟨30912,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25859,.truncation 4⟩, ⟨29218,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33843,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27535,.truncation 3⟩, ⟨27596,.neighbor⟩, ⟨30912,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25853,.truncation 4⟩, ⟨29218,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27535,.truncation 3⟩, ⟨27596,.neighbor⟩, ⟨30912,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage95

namespace Stage96

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25837,.truncation 4⟩, ⟨29289,.truncation 2⟩, ⟨32242,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27593,.truncation 3⟩, ⟨30985,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25824,.truncation 4⟩, ⟨29215,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33042,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27529,.truncation 3⟩, ⟨27530,.neighbor⟩, ⟨27531,.truncation 3⟩, ⟨27534,.neighbor⟩, ⟨27535,.truncation 3⟩, ⟨27593,.neighbor⟩, ⟨30910,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25820,.truncation 4⟩, ⟨29215,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33842,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27529,.truncation 3⟩, ⟨27530,.neighbor⟩, ⟨27531,.truncation 3⟩, ⟨27534,.neighbor⟩, ⟨27535,.truncation 3⟩, ⟨27593,.neighbor⟩, ⟨30910,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25816,.truncation 4⟩, ⟨29215,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27529,.truncation 3⟩, ⟨27530,.neighbor⟩, ⟨27531,.truncation 3⟩, ⟨27593,.neighbor⟩, ⟨30910,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage96

namespace Stage97

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25876,.truncation 4⟩, ⟨29286,.truncation 2⟩, ⟨29287,.quadratic (2470717586848532)⟩, ⟨32241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27590,.truncation 3⟩, ⟨30983,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25872,.truncation 4⟩, ⟨29212,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27525,.truncation 3⟩, ⟨27526,.neighbor⟩, ⟨27528,.truncation 3⟩, ⟨27590,.neighbor⟩, ⟨30908,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25868,.truncation 4⟩, ⟨29212,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27525,.truncation 3⟩, ⟨27526,.neighbor⟩, ⟨27528,.truncation 3⟩, ⟨27590,.neighbor⟩, ⟨30908,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25865,.truncation 4⟩, ⟨29212,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27525,.truncation 3⟩, ⟨27527,.neighbor⟩, ⟨27528,.truncation 3⟩, ⟨27590,.neighbor⟩, ⟨30908,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage97

namespace Stage98

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25858,.truncation 4⟩, ⟨29284,.truncation 2⟩, ⟨32240,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27587,.truncation 3⟩, ⟨30982,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25851,.truncation 4⟩, ⟨29209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33040,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27524,.truncation 3⟩, ⟨27587,.neighbor⟩, ⟨30906,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25845,.truncation 4⟩, ⟨29209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33840,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27524,.truncation 3⟩, ⟨27587,.neighbor⟩, ⟨30906,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25838,.truncation 4⟩, ⟨29209,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27521,.truncation 3⟩, ⟨27522,.neighbor⟩, ⟨27524,.truncation 3⟩, ⟨27587,.neighbor⟩, ⟨30906,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage98

private def plans : List Plan := [⟨Stage95.overrides,Stage95.pieces⟩, ⟨Stage96.overrides,Stage96.pieces⟩, ⟨Stage97.overrides,Stage97.pieces⟩, ⟨Stage98.overrides,Stage98.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 98 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1695 (ordinaryHeadBands% 1695,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 94 Rebate800OrdinaryScanReads90To94.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 98 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads90To94.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 94<k) (last : k≤98) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads90To94.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 94<headSlot k) (high : headSlot k≤98) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 95 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 98 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 95=1695 by decide +kernel] at lower
  rw [show firstHeadScore 98=1698 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1695≤k := lower.trans starts
  have beforeEnd : k<1706 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 95 99 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads90To94.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads94To98

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads98To102

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage99

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25867,.truncation 4⟩, ⟨29282,.truncation 2⟩, ⟨32239,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27583,.truncation 3⟩, ⟨30980,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25863,.truncation 4⟩, ⟨29206,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33039,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27516,.truncation 3⟩, ⟨27583,.neighbor⟩, ⟨30904,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25859,.truncation 4⟩, ⟨29206,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33839,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27516,.truncation 3⟩, ⟨27583,.neighbor⟩, ⟨30904,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25855,.truncation 4⟩, ⟨29206,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27516,.truncation 3⟩, ⟨27583,.neighbor⟩, ⟨30904,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage99

namespace Stage100

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25848,.truncation 4⟩, ⟨29280,.truncation 2⟩, ⟨32238,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27580,.truncation 3⟩, ⟨30979,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25841,.truncation 4⟩, ⟨29203,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33038,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27512,.truncation 3⟩, ⟨27580,.neighbor⟩, ⟨30902,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25834,.truncation 4⟩, ⟨29203,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33838,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27512,.truncation 3⟩, ⟨27580,.neighbor⟩, ⟨30902,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25827,.truncation 4⟩, ⟨29203,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27512,.truncation 3⟩, ⟨27580,.neighbor⟩, ⟨30902,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage100

namespace Stage101

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25758,.truncation 4⟩, ⟨29278,.truncation 2⟩, ⟨32237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27577,.truncation 3⟩, ⟨30978,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25750,.truncation 4⟩, ⟨29200,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27512,.truncation 3⟩, ⟨27577,.neighbor⟩, ⟨30900,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25744,.truncation 4⟩, ⟨29200,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27512,.truncation 3⟩, ⟨27577,.neighbor⟩, ⟨30900,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25740,.truncation 4⟩, ⟨29200,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27512,.truncation 3⟩, ⟨27577,.neighbor⟩, ⟨30900,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage101

namespace Stage102

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨28942,.truncation 3⟩, ⟨29276,.truncation 2⟩, ⟨32236,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27574,.truncation 3⟩, ⟨30978,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨28942,.truncation 3⟩, ⟨29198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33036,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27512,.truncation 3⟩, ⟨27574,.neighbor⟩, ⟨30899,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨28942,.truncation 3⟩, ⟨29198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33836,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27512,.truncation 3⟩, ⟨27574,.neighbor⟩, ⟨30899,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨28942,.truncation 3⟩, ⟨29198,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27512,.truncation 3⟩, ⟨27574,.neighbor⟩, ⟨30899,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage102

private def plans : List Plan := [⟨Stage99.overrides,Stage99.pieces⟩, ⟨Stage100.overrides,Stage100.pieces⟩, ⟨Stage101.overrides,Stage101.pieces⟩, ⟨Stage102.overrides,Stage102.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 102 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1699 (ordinaryHeadBands% 1699,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 98 Rebate800OrdinaryScanReads94To98.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 102 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads94To98.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 98<k) (last : k≤102) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads94To98.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 98<headSlot k) (high : headSlot k≤102) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 99 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 102 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 99=1699 by decide +kernel] at lower
  rw [show firstHeadScore 102=1702 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1699≤k := lower.trans starts
  have beforeEnd : k<1710 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 99 103 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads94To98.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads98To102

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch70To102

noncomputable def packed := Rebate800OrdinaryScanReads98To102.packed

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 102 packed.read :=
  Rebate800OrdinaryScanReads98To102.state large fits band scope side

theorem covered : Rebate800StageReads.CoveredStages 25000 71 103 := (((((((Rebate800OrdinaryScanReads70To74.covered).append Rebate800OrdinaryScanReads74To78.covered).append Rebate800OrdinaryScanReads78To82.covered).append Rebate800OrdinaryScanReads82To86.covered).append Rebate800OrdinaryScanReads86To90.covered).append Rebate800OrdinaryScanReads90To94.covered).append Rebate800OrdinaryScanReads94To98.covered).append Rebate800OrdinaryScanReads98To102.covered

#print axioms covered

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch70To102
