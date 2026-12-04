import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch22To38
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads38To42

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage39

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26093,.truncation 4⟩, ⟨29413,.truncation 2⟩, ⟨29414,.quadratic (2451264021148445)⟩, ⟨32299,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27775,.truncation 3⟩, ⟨31052,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26090,.truncation 4⟩, ⟨29384,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33099,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27756,.truncation 3⟩, ⟨27759,.neighbor⟩, ⟨27760,.truncation 3⟩, ⟨27775,.neighbor⟩, ⟨31022,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26088,.truncation 4⟩, ⟨29384,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33899,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27756,.truncation 3⟩, ⟨27759,.neighbor⟩, ⟨27760,.truncation 3⟩, ⟨27775,.neighbor⟩, ⟨31022,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26086,.truncation 4⟩, ⟨29384,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27756,.truncation 3⟩, ⟨27759,.neighbor⟩, ⟨27760,.truncation 3⟩, ⟨27775,.neighbor⟩, ⟨31022,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage39

namespace Stage40

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26088,.truncation 4⟩, ⟨29411,.truncation 2⟩, ⟨32298,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27772,.truncation 3⟩, ⟨31051,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26085,.truncation 4⟩, ⟨29381,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33098,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27750,.truncation 3⟩, ⟨27751,.neighbor⟩, ⟨27752,.truncation 3⟩, ⟨27754,.neighbor⟩, ⟨27756,.truncation 3⟩, ⟨27772,.neighbor⟩, ⟨31020,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26082,.truncation 4⟩, ⟨29381,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27750,.truncation 3⟩, ⟨27751,.neighbor⟩, ⟨27752,.truncation 3⟩, ⟨27754,.neighbor⟩, ⟨27756,.truncation 3⟩, ⟨27772,.neighbor⟩, ⟨31020,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26081,.truncation 4⟩, ⟨29381,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27750,.truncation 3⟩, ⟨27751,.neighbor⟩, ⟨27752,.truncation 3⟩, ⟨27754,.neighbor⟩, ⟨27756,.truncation 3⟩, ⟨27772,.neighbor⟩, ⟨31020,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage40

namespace Stage41

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26103,.truncation 4⟩, ⟨29409,.truncation 2⟩, ⟨32297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27768,.truncation 3⟩, ⟨31050,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26098,.truncation 4⟩, ⟨29378,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27738,.truncation 3⟩, ⟨27739,.neighbor⟩, ⟨27742,.truncation 3⟩, ⟨27768,.neighbor⟩, ⟨31018,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26096,.truncation 4⟩, ⟨29378,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27738,.truncation 3⟩, ⟨27739,.neighbor⟩, ⟨27742,.truncation 3⟩, ⟨27768,.neighbor⟩, ⟨31018,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26094,.truncation 4⟩, ⟨29378,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27738,.truncation 3⟩, ⟨27739,.neighbor⟩, ⟨27742,.truncation 3⟩, ⟨27768,.neighbor⟩, ⟨31018,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage41

namespace Stage42

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26078,.truncation 4⟩, ⟨29407,.truncation 2⟩, ⟨32296,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27765,.truncation 3⟩, ⟨31049,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26075,.truncation 4⟩, ⟨29375,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33096,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27738,.truncation 3⟩, ⟨27765,.neighbor⟩, ⟨31016,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26072,.truncation 4⟩, ⟨29375,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33896,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27738,.truncation 3⟩, ⟨27765,.neighbor⟩, ⟨31016,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26070,.truncation 4⟩, ⟨29375,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27738,.truncation 3⟩, ⟨27765,.neighbor⟩, ⟨31016,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage42

private def plans : List Plan := [⟨Stage39.overrides,Stage39.pieces⟩, ⟨Stage40.overrides,Stage40.pieces⟩, ⟨Stage41.overrides,Stage41.pieces⟩, ⟨Stage42.overrides,Stage42.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 42 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1639 (ordinaryHeadBands% 1639,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 38 Rebate800OrdinaryScanBatch22To38.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 42 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch22To38.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 38<k) (last : k≤42) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanBatch22To38.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 38<headSlot k) (high : headSlot k≤42) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 39 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 42 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 39=1639 by decide +kernel] at lower
  rw [show firstHeadScore 42=1642 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1639≤k := lower.trans starts
  have beforeEnd : k<1650 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 39 43 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanBatch22To38.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads38To42

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads42To46

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage43

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26073,.truncation 4⟩, ⟨29405,.truncation 2⟩, ⟨32295,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27762,.truncation 3⟩, ⟨31047,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26069,.truncation 4⟩, ⟨29372,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33095,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27738,.truncation 3⟩, ⟨27762,.neighbor⟩, ⟨31014,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26067,.truncation 4⟩, ⟨29372,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33895,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27738,.truncation 3⟩, ⟨27762,.neighbor⟩, ⟨31014,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26065,.truncation 4⟩, ⟨29372,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27738,.truncation 3⟩, ⟨27762,.neighbor⟩, ⟨31014,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage43

namespace Stage44

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26090,.truncation 4⟩, ⟨29402,.truncation 2⟩, ⟨29403,.quadratic (2452981575950900)⟩, ⟨32294,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27759,.truncation 3⟩, ⟨31046,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26084,.truncation 4⟩, ⟨29369,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33094,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27730,.truncation 3⟩, ⟨27759,.neighbor⟩, ⟨31012,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26081,.truncation 4⟩, ⟨29369,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27730,.truncation 3⟩, ⟨27759,.neighbor⟩, ⟨31012,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26079,.truncation 4⟩, ⟨29369,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27730,.truncation 3⟩, ⟨27759,.neighbor⟩, ⟨31012,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage44

namespace Stage45

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨32338,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨31046,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨32403,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨31012,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨32403,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨31012,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨32403,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨31012,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage45

namespace Stage46

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29110,.truncation 3⟩, ⟨29399,.truncation 2⟩, ⟨32292,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27754,.truncation 3⟩, ⟨31045,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29110,.truncation 3⟩, ⟨29365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33092,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27730,.truncation 3⟩, ⟨27754,.neighbor⟩, ⟨31010,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29110,.truncation 3⟩, ⟨29365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33892,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27730,.truncation 3⟩, ⟨27754,.neighbor⟩, ⟨31010,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29110,.truncation 3⟩, ⟨29365,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27730,.truncation 3⟩, ⟨27754,.neighbor⟩, ⟨31010,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage46

private def plans : List Plan := [⟨Stage43.overrides,Stage43.pieces⟩, ⟨Stage44.overrides,Stage44.pieces⟩, ⟨Stage45.overrides,Stage45.pieces⟩, ⟨Stage46.overrides,Stage46.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 46 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1643 (ordinaryHeadBands% 1643,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 42 Rebate800OrdinaryScanReads38To42.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 46 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads38To42.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 42<k) (last : k≤46) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads38To42.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 42<headSlot k) (high : headSlot k≤46) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 43 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 46 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 43=1643 by decide +kernel] at lower
  rw [show firstHeadScore 46=1646 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1643≤k := lower.trans starts
  have beforeEnd : k<1654 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 43 47 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads38To42.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads42To46

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads46To50

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage47

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26054,.truncation 4⟩, ⟨29397,.truncation 2⟩, ⟨32291,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27751,.truncation 3⟩, ⟨31044,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26050,.truncation 4⟩, ⟨29363,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33091,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27726,.truncation 3⟩, ⟨27751,.neighbor⟩, ⟨31008,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26048,.truncation 4⟩, ⟨29363,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33891,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27726,.truncation 3⟩, ⟨27751,.neighbor⟩, ⟨31008,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26046,.truncation 4⟩, ⟨29363,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27726,.truncation 3⟩, ⟨27751,.neighbor⟩, ⟨31008,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage47

namespace Stage48

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26086,.truncation 4⟩, ⟨29395,.truncation 2⟩, ⟨32290,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27747,.truncation 3⟩, ⟨31042,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26083,.truncation 4⟩, ⟨29359,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33090,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27712,.truncation 3⟩, ⟨27747,.neighbor⟩, ⟨31006,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26080,.truncation 4⟩, ⟨29359,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27712,.truncation 3⟩, ⟨27747,.neighbor⟩, ⟨31006,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26077,.truncation 4⟩, ⟨29359,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27712,.truncation 3⟩, ⟨27747,.neighbor⟩, ⟨31006,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage48

namespace Stage49

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26087,.truncation 4⟩, ⟨29392,.truncation 2⟩, ⟨32289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27743,.truncation 3⟩, ⟨31041,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26086,.truncation 4⟩, ⟨29356,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27707,.truncation 3⟩, ⟨27743,.neighbor⟩, ⟨31003,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26084,.truncation 4⟩, ⟨29356,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27707,.truncation 3⟩, ⟨27743,.neighbor⟩, ⟨31003,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26082,.truncation 4⟩, ⟨29356,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27707,.truncation 3⟩, ⟨27743,.neighbor⟩, ⟨31003,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage49

namespace Stage50

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26083,.truncation 4⟩, ⟨29389,.truncation 2⟩, ⟨32288,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27740,.truncation 3⟩, ⟨31039,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26081,.truncation 4⟩, ⟨29352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33088,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27702,.truncation 3⟩, ⟨27740,.neighbor⟩, ⟨31000,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26079,.truncation 4⟩, ⟨29352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33888,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27702,.truncation 3⟩, ⟨27740,.neighbor⟩, ⟨31000,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26077,.truncation 4⟩, ⟨29352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27702,.truncation 3⟩, ⟨27740,.neighbor⟩, ⟨31000,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage50

private def plans : List Plan := [⟨Stage47.overrides,Stage47.pieces⟩, ⟨Stage48.overrides,Stage48.pieces⟩, ⟨Stage49.overrides,Stage49.pieces⟩, ⟨Stage50.overrides,Stage50.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 50 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1647 (ordinaryHeadBands% 1647,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 46 Rebate800OrdinaryScanReads42To46.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 50 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads42To46.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 46<k) (last : k≤50) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads42To46.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 46<headSlot k) (high : headSlot k≤50) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 47 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 50 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 47=1647 by decide +kernel] at lower
  rw [show firstHeadScore 50=1650 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1647≤k := lower.trans starts
  have beforeEnd : k<1658 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 47 51 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads42To46.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads46To50

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads50To54

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage51

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29095,.truncation 3⟩, ⟨29387,.truncation 2⟩, ⟨32287,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27737,.truncation 3⟩, ⟨31038,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29095,.truncation 3⟩, ⟨29348,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33087,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27702,.truncation 3⟩, ⟨27737,.neighbor⟩, ⟨30999,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29095,.truncation 3⟩, ⟨29348,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33887,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27702,.truncation 3⟩, ⟨27737,.neighbor⟩, ⟨30999,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29095,.truncation 3⟩, ⟨29348,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27702,.truncation 3⟩, ⟨27737,.neighbor⟩, ⟨30999,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage51

namespace Stage52

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26053,.truncation 4⟩, ⟨29385,.truncation 2⟩, ⟨32286,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27733,.truncation 3⟩, ⟨31037,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26046,.truncation 4⟩, ⟨29346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33086,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27702,.truncation 3⟩, ⟨27733,.neighbor⟩, ⟨30996,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26042,.truncation 4⟩, ⟨29346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27702,.truncation 3⟩, ⟨27733,.neighbor⟩, ⟨30996,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26040,.truncation 4⟩, ⟨29346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27702,.truncation 3⟩, ⟨27733,.neighbor⟩, ⟨30996,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage52

namespace Stage53

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26063,.truncation 4⟩, ⟨29383,.truncation 2⟩, ⟨32285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27730,.truncation 3⟩, ⟨31035,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26060,.truncation 4⟩, ⟨29342,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27690,.truncation 3⟩, ⟨27730,.neighbor⟩, ⟨30994,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26056,.truncation 4⟩, ⟨29342,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27690,.truncation 3⟩, ⟨27730,.neighbor⟩, ⟨30994,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26053,.truncation 4⟩, ⟨29342,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27690,.truncation 3⟩, ⟨27730,.neighbor⟩, ⟨30994,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage53

namespace Stage54

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26058,.truncation 4⟩, ⟨29380,.truncation 2⟩, ⟨32284,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27726,.truncation 3⟩, ⟨31034,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26055,.truncation 4⟩, ⟨29339,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33084,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27686,.truncation 3⟩, ⟨27726,.neighbor⟩, ⟨30991,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26051,.truncation 4⟩, ⟨29339,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33884,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27686,.truncation 3⟩, ⟨27726,.neighbor⟩, ⟨30991,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26048,.truncation 4⟩, ⟨29339,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27686,.truncation 3⟩, ⟨27726,.neighbor⟩, ⟨30991,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage54

private def plans : List Plan := [⟨Stage51.overrides,Stage51.pieces⟩, ⟨Stage52.overrides,Stage52.pieces⟩, ⟨Stage53.overrides,Stage53.pieces⟩, ⟨Stage54.overrides,Stage54.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 54 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1651 (ordinaryHeadBands% 1651,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 50 Rebate800OrdinaryScanReads46To50.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 54 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads46To50.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 50<k) (last : k≤54) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads46To50.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 50<headSlot k) (high : headSlot k≤54) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 51 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 54 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 51=1651 by decide +kernel] at lower
  rw [show firstHeadScore 54=1654 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1651≤k := lower.trans starts
  have beforeEnd : k<1662 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 51 55 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads46To50.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads50To54

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads54To58

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage55

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29378,.truncation 2⟩, ⟨29379,.quadratic (2456709263795991)⟩, ⟨32283,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨30738,.truncation 2⟩, ⟨31033,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29336,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33083,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨30738,.truncation 2⟩, ⟨30991,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29336,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33883,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨30738,.truncation 2⟩, ⟨30991,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29336,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨30738,.truncation 2⟩, ⟨30991,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage55

namespace Stage56

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26006,.truncation 4⟩, ⟨29376,.truncation 2⟩, ⟨29377,.quadratic (2457018264957250)⟩, ⟨32282,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27721,.truncation 3⟩, ⟨31032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26002,.truncation 4⟩, ⟨29334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33082,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27686,.truncation 3⟩, ⟨27721,.neighbor⟩, ⟨30989,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25999,.truncation 4⟩, ⟨29334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27686,.truncation 3⟩, ⟨27721,.neighbor⟩, ⟨30989,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25996,.truncation 4⟩, ⟨29334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27686,.truncation 3⟩, ⟨27721,.neighbor⟩, ⟨30989,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage56

namespace Stage57

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26045,.truncation 4⟩, ⟨29374,.truncation 2⟩, ⟨32281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27717,.truncation 3⟩, ⟨31031,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26042,.truncation 4⟩, ⟨29331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27677,.truncation 3⟩, ⟨27717,.neighbor⟩, ⟨30986,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26038,.truncation 4⟩, ⟨29331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27677,.truncation 3⟩, ⟨27717,.neighbor⟩, ⟨30986,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26035,.truncation 4⟩, ⟨29331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27677,.truncation 3⟩, ⟨27717,.neighbor⟩, ⟨30986,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage57

namespace Stage58

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25995,.truncation 4⟩, ⟨29372,.truncation 2⟩, ⟨32280,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27714,.truncation 3⟩, ⟨31030,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25991,.truncation 4⟩, ⟨29328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33080,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27675,.truncation 3⟩, ⟨27714,.neighbor⟩, ⟨30985,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25987,.truncation 4⟩, ⟨29328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33880,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27675,.truncation 3⟩, ⟨27714,.neighbor⟩, ⟨30985,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25985,.truncation 4⟩, ⟨29328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27675,.truncation 3⟩, ⟨27714,.neighbor⟩, ⟨30985,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage58

private def plans : List Plan := [⟨Stage55.overrides,Stage55.pieces⟩, ⟨Stage56.overrides,Stage56.pieces⟩, ⟨Stage57.overrides,Stage57.pieces⟩, ⟨Stage58.overrides,Stage58.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 58 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1655 (ordinaryHeadBands% 1655,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 54 Rebate800OrdinaryScanReads50To54.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 58 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads50To54.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 54<k) (last : k≤58) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads50To54.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 54<headSlot k) (high : headSlot k≤58) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 55 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 58 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 55=1655 by decide +kernel] at lower
  rw [show firstHeadScore 58=1658 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1655≤k := lower.trans starts
  have beforeEnd : k<1666 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 55 59 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads50To54.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads54To58

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads58To62

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage59

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26020,.truncation 4⟩, ⟨29370,.truncation 2⟩, ⟨32279,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27711,.truncation 3⟩, ⟨31028,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26013,.truncation 4⟩, ⟨29325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33079,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27675,.truncation 3⟩, ⟨27711,.neighbor⟩, ⟨30983,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26007,.truncation 4⟩, ⟨29325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33879,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27675,.truncation 3⟩, ⟨27711,.neighbor⟩, ⟨30983,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26005,.truncation 4⟩, ⟨29325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27675,.truncation 3⟩, ⟨27711,.neighbor⟩, ⟨30983,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage59

namespace Stage60

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29068,.truncation 3⟩, ⟨29368,.truncation 2⟩, ⟨32278,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27708,.truncation 3⟩, ⟨31028,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29068,.truncation 3⟩, ⟨29322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33078,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27675,.truncation 3⟩, ⟨27708,.neighbor⟩, ⟨30982,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29068,.truncation 3⟩, ⟨29322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27675,.truncation 3⟩, ⟨27708,.neighbor⟩, ⟨30982,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29068,.truncation 3⟩, ⟨29322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27675,.truncation 3⟩, ⟨27708,.neighbor⟩, ⟨30982,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage60

namespace Stage61

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25980,.truncation 4⟩, ⟨29366,.truncation 2⟩, ⟨32277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27705,.truncation 3⟩, ⟨31027,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25976,.truncation 4⟩, ⟨29320,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27674,.truncation 3⟩, ⟨27705,.neighbor⟩, ⟨30980,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25972,.truncation 4⟩, ⟨29320,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27674,.truncation 3⟩, ⟨27705,.neighbor⟩, ⟨30980,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25970,.truncation 4⟩, ⟨29320,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27674,.truncation 3⟩, ⟨27705,.neighbor⟩, ⟨30980,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage61

namespace Stage62

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26023,.truncation 4⟩, ⟨29364,.truncation 2⟩, ⟨32276,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27702,.truncation 3⟩, ⟨31025,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26019,.truncation 4⟩, ⟨29317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33076,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27659,.truncation 3⟩, ⟨27702,.neighbor⟩, ⟨30977,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26016,.truncation 4⟩, ⟨29317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33876,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27659,.truncation 3⟩, ⟨27702,.neighbor⟩, ⟨30977,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨26012,.truncation 4⟩, ⟨29317,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27659,.truncation 3⟩, ⟨27702,.neighbor⟩, ⟨30977,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage62

private def plans : List Plan := [⟨Stage59.overrides,Stage59.pieces⟩, ⟨Stage60.overrides,Stage60.pieces⟩, ⟨Stage61.overrides,Stage61.pieces⟩, ⟨Stage62.overrides,Stage62.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 62 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1659 (ordinaryHeadBands% 1659,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 58 Rebate800OrdinaryScanReads54To58.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 62 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads54To58.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 58<k) (last : k≤62) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads54To58.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 58<headSlot k) (high : headSlot k≤62) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 59 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 62 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 59=1659 by decide +kernel] at lower
  rw [show firstHeadScore 62=1662 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1659≤k := lower.trans starts
  have beforeEnd : k<1670 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 59 63 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads54To58.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads58To62

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads62To66

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage63

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25970,.truncation 4⟩, ⟨29362,.truncation 2⟩, ⟨32275,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27699,.truncation 3⟩, ⟨31024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25965,.truncation 4⟩, ⟨29314,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33075,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27657,.truncation 3⟩, ⟨27699,.neighbor⟩, ⟨30976,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25962,.truncation 4⟩, ⟨29314,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33875,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27657,.truncation 3⟩, ⟨27699,.neighbor⟩, ⟨30976,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25959,.truncation 4⟩, ⟨29314,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27657,.truncation 3⟩, ⟨27699,.neighbor⟩, ⟨30976,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage63

namespace Stage64

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25996,.truncation 4⟩, ⟨29359,.truncation 2⟩, ⟨29360,.quadratic (2459638662770211)⟩, ⟨32274,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27696,.truncation 3⟩, ⟨31023,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25989,.truncation 4⟩, ⟨29311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33074,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27656,.truncation 3⟩, ⟨27696,.neighbor⟩, ⟨30974,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25983,.truncation 4⟩, ⟨29311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27656,.truncation 3⟩, ⟨27696,.neighbor⟩, ⟨30974,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25981,.truncation 4⟩, ⟨29311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27656,.truncation 3⟩, ⟨27696,.neighbor⟩, ⟨30974,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage64

namespace Stage65

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25992,.truncation 4⟩, ⟨29357,.truncation 2⟩, ⟨32273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27693,.truncation 3⟩, ⟨31022,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25984,.truncation 4⟩, ⟨29308,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27654,.truncation 3⟩, ⟨27693,.neighbor⟩, ⟨30972,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25978,.truncation 4⟩, ⟨29308,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27654,.truncation 3⟩, ⟨27693,.neighbor⟩, ⟨30972,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25976,.truncation 4⟩, ⟨29308,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27654,.truncation 3⟩, ⟨27693,.neighbor⟩, ⟨30972,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage65

namespace Stage66

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25987,.truncation 4⟩, ⟨29355,.truncation 2⟩, ⟨32272,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27689,.truncation 3⟩, ⟨31021,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25979,.truncation 4⟩, ⟨29305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33072,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27648,.truncation 3⟩, ⟨27689,.neighbor⟩, ⟨30970,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25973,.truncation 4⟩, ⟨29305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33872,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27648,.truncation 3⟩, ⟨27689,.neighbor⟩, ⟨30970,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25971,.truncation 4⟩, ⟨29305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27648,.truncation 3⟩, ⟨27689,.neighbor⟩, ⟨30970,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage66

private def plans : List Plan := [⟨Stage63.overrides,Stage63.pieces⟩, ⟨Stage64.overrides,Stage64.pieces⟩, ⟨Stage65.overrides,Stage65.pieces⟩, ⟨Stage66.overrides,Stage66.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 66 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1663 (ordinaryHeadBands% 1663,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 62 Rebate800OrdinaryScanReads58To62.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 66 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads58To62.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 62<k) (last : k≤66) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads58To62.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 62<headSlot k) (high : headSlot k≤66) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 63 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 66 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 63=1663 by decide +kernel] at lower
  rw [show firstHeadScore 66=1666 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1663≤k := lower.trans starts
  have beforeEnd : k<1674 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 63 67 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads58To62.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads62To66

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads66To70

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage67

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨26001,.truncation 4⟩, ⟨29353,.truncation 2⟩, ⟨32271,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27686,.truncation 3⟩, ⟨31019,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25997,.truncation 4⟩, ⟨29302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33071,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27640,.truncation 3⟩, ⟨27686,.neighbor⟩, ⟨30968,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25993,.truncation 4⟩, ⟨29302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33871,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27640,.truncation 3⟩, ⟨27686,.neighbor⟩, ⟨30968,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25989,.truncation 4⟩, ⟨29302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27640,.truncation 3⟩, ⟨27686,.neighbor⟩, ⟨30968,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage67

namespace Stage68

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25943,.truncation 4⟩, ⟨29351,.truncation 2⟩, ⟨32270,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27683,.truncation 3⟩, ⟨31018,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25938,.truncation 4⟩, ⟨29299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33070,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27640,.truncation 3⟩, ⟨27683,.neighbor⟩, ⟨30966,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25934,.truncation 4⟩, ⟨29299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27640,.truncation 3⟩, ⟨27683,.neighbor⟩, ⟨30966,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25931,.truncation 4⟩, ⟨29299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27640,.truncation 3⟩, ⟨27683,.neighbor⟩, ⟨30966,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage68

namespace Stage69

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨29041,.truncation 3⟩, ⟨29349,.truncation 2⟩, ⟨32269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27680,.truncation 3⟩, ⟨31018,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨29041,.truncation 3⟩, ⟨29297,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27640,.truncation 3⟩, ⟨27680,.neighbor⟩, ⟨30965,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨29041,.truncation 3⟩, ⟨29297,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27640,.truncation 3⟩, ⟨27680,.neighbor⟩, ⟨30965,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨29041,.truncation 3⟩, ⟨29297,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27640,.truncation 3⟩, ⟨27680,.neighbor⟩, ⟨30965,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage69

namespace Stage70

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25996,.truncation 4⟩, ⟨29346,.truncation 2⟩, ⟨29347,.quadratic (2461632262307479)⟩, ⟨32268,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27677,.truncation 3⟩, ⟨31016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25994,.truncation 4⟩, ⟨29294,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33068,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27625,.truncation 3⟩, ⟨27677,.neighbor⟩, ⟨30962,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25991,.truncation 4⟩, ⟨29294,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33868,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27625,.truncation 3⟩, ⟨27677,.neighbor⟩, ⟨30962,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25989,.truncation 4⟩, ⟨29294,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27625,.truncation 3⟩, ⟨27677,.neighbor⟩, ⟨30962,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage70

private def plans : List Plan := [⟨Stage67.overrides,Stage67.pieces⟩, ⟨Stage68.overrides,Stage68.pieces⟩, ⟨Stage69.overrides,Stage69.pieces⟩, ⟨Stage70.overrides,Stage70.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 70 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩
abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1667 (ordinaryHeadBands% 1667,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 66 Rebate800OrdinaryScanReads62To66.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 70 endpoint.read :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads62To66.state large fits band scope side)).1

theorem checked_reads {n A lo hi k : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (first : 66<k) (last : k≤70) :
    ∃ state : PackedState, Rebate800Schedule.State n A lo k state.read ∧ reads k state=true :=
  (scanReads_sound checked large fits band scope side (Rebate800OrdinaryScanReads62To66.state large fits band scope side)).2 k first last

#print axioms checked_reads

open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 66<headSlot k) (high : headSlot k≤70) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 67 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 70 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 67=1667 by decide +kernel] at lower
  rw [show firstHeadScore 70=1670 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1667≤k := lower.trans starts
  have beforeEnd : k<1678 := by omega
  interval_cases k <;> decide +kernel

theorem covered : Rebate800StageReads.CoveredStages 25000 67 71 :=
  (Rebate800StageReads.certified_block Rebate800OrdinaryScanReads62To66.state checked
    coveredHead Rebate800StageReads.routing_checked).1

#print axioms covered

#print axioms checked
#print axioms state

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads66To70

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch38To70

noncomputable def packed := Rebate800OrdinaryScanReads66To70.packed

theorem state {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) : Rebate800Schedule.State n A lo 70 packed.read :=
  Rebate800OrdinaryScanReads66To70.state large fits band scope side

theorem covered : Rebate800StageReads.CoveredStages 25000 39 71 := (((((((Rebate800OrdinaryScanReads38To42.covered).append Rebate800OrdinaryScanReads42To46.covered).append Rebate800OrdinaryScanReads46To50.covered).append Rebate800OrdinaryScanReads50To54.covered).append Rebate800OrdinaryScanReads54To58.covered).append Rebate800OrdinaryScanReads58To62.covered).append Rebate800OrdinaryScanReads62To66.covered).append Rebate800OrdinaryScanReads66To70.covered

#print axioms covered

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch38To70
