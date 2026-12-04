import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary358
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary390

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads358To360

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage359

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24673,.truncation 4⟩, ⟨28721,.truncation 2⟩, ⟨31979,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26763,.truncation 3⟩, ⟨30680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24646,.truncation 4⟩, ⟨28448,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32779,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26549,.truncation 3⟩, ⟨26551,.neighbor⟩, ⟨26552,.truncation 3⟩, ⟨26763,.neighbor⟩, ⟨30407,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24620,.truncation 4⟩, ⟨28448,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33579,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26549,.truncation 3⟩, ⟨26551,.neighbor⟩, ⟨26552,.truncation 3⟩, ⟨26763,.neighbor⟩, ⟨30407,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24595,.truncation 4⟩, ⟨28448,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26546,.truncation 3⟩, ⟨26763,.neighbor⟩, ⟨30407,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage359

namespace Stage360

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24750,.truncation 4⟩, ⟨28719,.truncation 2⟩, ⟨31978,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26760,.truncation 3⟩, ⟨30679,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24739,.truncation 4⟩, ⟨28446,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26546,.truncation 3⟩, ⟨26760,.neighbor⟩, ⟨30405,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24728,.truncation 4⟩, ⟨28446,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33578,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26546,.truncation 3⟩, ⟨26760,.neighbor⟩, ⟨30405,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24718,.truncation 4⟩, ⟨28446,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26544,.truncation 3⟩, ⟨26760,.neighbor⟩, ⟨30405,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage360

private def plans : List Plan := [⟨Stage359.overrides,Stage359.pieces⟩, ⟨Stage360.overrides,Stage360.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 360 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1959 (ordinaryHeadBands% 1959,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 358 Rebate800OrdinaryBoundary358.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 358<headSlot k) (high : headSlot k≤360) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 359 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 360 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 359=1959 by decide +kernel] at lower
  rw [show firstHeadScore 360=1960 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1959≤k := lower.trans starts
  have beforeEnd : k<1968 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 358 360
    Rebate800OrdinaryBoundary358.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads358To360

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads360To362

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage361

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24768,.truncation 4⟩, ⟨28717,.truncation 2⟩, ⟨31977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26756,.truncation 3⟩, ⟨30678,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24762,.truncation 4⟩, ⟨28443,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26544,.truncation 3⟩, ⟨26756,.neighbor⟩, ⟨30403,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24756,.truncation 4⟩, ⟨28443,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26544,.truncation 3⟩, ⟨26756,.neighbor⟩, ⟨30403,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24750,.truncation 4⟩, ⟨28443,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26540,.truncation 3⟩, ⟨26756,.neighbor⟩, ⟨30403,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage361

namespace Stage362

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24740,.truncation 4⟩, ⟨28715,.truncation 2⟩, ⟨31976,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26753,.truncation 3⟩, ⟨30677,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24728,.truncation 4⟩, ⟨28440,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32776,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26541,.truncation 3⟩, ⟨26753,.neighbor⟩, ⟨30401,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24718,.truncation 4⟩, ⟨28440,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33576,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26541,.truncation 3⟩, ⟨26753,.neighbor⟩, ⟨30401,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24707,.truncation 4⟩, ⟨28440,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26536,.truncation 3⟩, ⟨26537,.neighbor⟩, ⟨26539,.truncation 3⟩, ⟨26753,.neighbor⟩, ⟨30401,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage362

private def plans : List Plan := [⟨Stage361.overrides,Stage361.pieces⟩, ⟨Stage362.overrides,Stage362.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 362 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1961 (ordinaryHeadBands% 1961,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 360 Rebate800OrdinaryScanReads358To360.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 360<headSlot k) (high : headSlot k≤362) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 361 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 362 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 361=1961 by decide +kernel] at lower
  rw [show firstHeadScore 362=1962 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1961≤k := lower.trans starts
  have beforeEnd : k<1970 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 360 362
    Rebate800OrdinaryScanReads358To360.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads360To362

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads362To364

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage363

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24765,.truncation 4⟩, ⟨28713,.truncation 2⟩, ⟨31975,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26750,.truncation 3⟩, ⟨30676,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24761,.truncation 4⟩, ⟨28437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32775,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26533,.truncation 3⟩, ⟨26750,.neighbor⟩, ⟨30399,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24756,.truncation 4⟩, ⟨28437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33575,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26533,.truncation 3⟩, ⟨26750,.neighbor⟩, ⟨30399,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24751,.truncation 4⟩, ⟨28437,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26529,.truncation 3⟩, ⟨26750,.neighbor⟩, ⟨30399,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage363

namespace Stage364

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24729,.truncation 4⟩, ⟨28711,.truncation 2⟩, ⟨31974,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26747,.truncation 3⟩, ⟨30674,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24718,.truncation 4⟩, ⟨28434,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26529,.truncation 3⟩, ⟨26747,.neighbor⟩, ⟨30397,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24707,.truncation 4⟩, ⟨28434,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33574,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26529,.truncation 3⟩, ⟨26747,.neighbor⟩, ⟨30397,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24696,.truncation 4⟩, ⟨28434,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26529,.truncation 3⟩, ⟨26747,.neighbor⟩, ⟨30397,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage364

private def plans : List Plan := [⟨Stage363.overrides,Stage363.pieces⟩, ⟨Stage364.overrides,Stage364.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 364 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1963 (ordinaryHeadBands% 1963,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 362 Rebate800OrdinaryScanReads360To362.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 362<headSlot k) (high : headSlot k≤364) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 363 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 364 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 363=1963 by decide +kernel] at lower
  rw [show firstHeadScore 364=1964 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1963≤k := lower.trans starts
  have beforeEnd : k<1972 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 362 364
    Rebate800OrdinaryScanReads360To362.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads362To364

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads364To366

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage365

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24753,.truncation 4⟩, ⟨28708,.truncation 2⟩, ⟨31973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26744,.truncation 3⟩, ⟨30673,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24747,.truncation 4⟩, ⟨28431,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26527,.truncation 3⟩, ⟨26744,.neighbor⟩, ⟨30395,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24742,.truncation 4⟩, ⟨28431,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26527,.truncation 3⟩, ⟨26744,.neighbor⟩, ⟨30395,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24736,.truncation 4⟩, ⟨28431,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26522,.truncation 3⟩, ⟨26744,.neighbor⟩, ⟨30395,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage365

namespace Stage366

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24751,.truncation 4⟩, ⟨28706,.truncation 2⟩, ⟨31972,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26740,.truncation 3⟩, ⟨30672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24746,.truncation 4⟩, ⟨28428,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32772,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26521,.truncation 3⟩, ⟨26740,.neighbor⟩, ⟨30392,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24741,.truncation 4⟩, ⟨28428,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33572,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26521,.truncation 3⟩, ⟨26740,.neighbor⟩, ⟨30392,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24736,.truncation 4⟩, ⟨28428,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26517,.truncation 3⟩, ⟨26518,.neighbor⟩, ⟨26519,.truncation 3⟩, ⟨26740,.neighbor⟩, ⟨30392,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage366

private def plans : List Plan := [⟨Stage365.overrides,Stage365.pieces⟩, ⟨Stage366.overrides,Stage366.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 366 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1965 (ordinaryHeadBands% 1965,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 364 Rebate800OrdinaryScanReads362To364.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 364<headSlot k) (high : headSlot k≤366) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 365 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 366 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 365=1965 by decide +kernel] at lower
  rw [show firstHeadScore 366=1966 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1965≤k := lower.trans starts
  have beforeEnd : k<1974 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 364 366
    Rebate800OrdinaryScanReads362To364.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads364To366

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads366To368

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage367

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24735,.truncation 4⟩, ⟨28704,.truncation 2⟩, ⟨31971,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26737,.truncation 3⟩, ⟨30671,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24727,.truncation 4⟩, ⟨28424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32771,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26517,.truncation 3⟩, ⟨26737,.neighbor⟩, ⟨30390,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24720,.truncation 4⟩, ⟨28424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33571,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26517,.truncation 3⟩, ⟨26737,.neighbor⟩, ⟨30390,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24712,.truncation 4⟩, ⟨28424,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26513,.truncation 3⟩, ⟨26737,.neighbor⟩, ⟨30390,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage367

namespace Stage368

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24749,.truncation 4⟩, ⟨28701,.truncation 2⟩, ⟨31970,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26734,.truncation 3⟩, ⟨30669,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24746,.truncation 4⟩, ⟨28421,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26509,.truncation 3⟩, ⟨26734,.neighbor⟩, ⟨30388,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24742,.truncation 4⟩, ⟨28421,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33570,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26509,.truncation 3⟩, ⟨26734,.neighbor⟩, ⟨30388,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24738,.truncation 4⟩, ⟨28421,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26505,.truncation 3⟩, ⟨26734,.neighbor⟩, ⟨30388,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage368

private def plans : List Plan := [⟨Stage367.overrides,Stage367.pieces⟩, ⟨Stage368.overrides,Stage368.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 368 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1967 (ordinaryHeadBands% 1967,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 366 Rebate800OrdinaryScanReads364To366.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 366<headSlot k) (high : headSlot k≤368) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 367 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 368 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 367=1967 by decide +kernel] at lower
  rw [show firstHeadScore 368=1968 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1967≤k := lower.trans starts
  have beforeEnd : k<1976 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 366 368
    Rebate800OrdinaryScanReads364To366.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads366To368

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads368To370

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage369

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24719,.truncation 4⟩, ⟨28699,.truncation 2⟩, ⟨31969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26730,.truncation 3⟩, ⟨30668,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24710,.truncation 4⟩, ⟨28418,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26506,.truncation 3⟩, ⟨26507,.neighbor⟩, ⟨26508,.truncation 3⟩, ⟨26730,.neighbor⟩, ⟨30386,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24701,.truncation 4⟩, ⟨28418,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26505,.truncation 3⟩, ⟨26507,.neighbor⟩, ⟨26508,.truncation 3⟩, ⟨26730,.neighbor⟩, ⟨30386,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24692,.truncation 4⟩, ⟨28418,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26504,.truncation 3⟩, ⟨26730,.neighbor⟩, ⟨30386,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage369

namespace Stage370

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24725,.truncation 4⟩, ⟨28697,.truncation 2⟩, ⟨31968,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26727,.truncation 3⟩, ⟨30667,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24718,.truncation 4⟩, ⟨28415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32768,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26502,.truncation 3⟩, ⟨26727,.neighbor⟩, ⟨30384,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24711,.truncation 4⟩, ⟨28415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33568,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26502,.truncation 3⟩, ⟨26727,.neighbor⟩, ⟨30384,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24704,.truncation 4⟩, ⟨28415,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26498,.truncation 3⟩, ⟨26499,.neighbor⟩, ⟨26500,.truncation 3⟩, ⟨26727,.neighbor⟩, ⟨30384,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage370

private def plans : List Plan := [⟨Stage369.overrides,Stage369.pieces⟩, ⟨Stage370.overrides,Stage370.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 370 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1969 (ordinaryHeadBands% 1969,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 368 Rebate800OrdinaryScanReads366To368.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 368<headSlot k) (high : headSlot k≤370) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 369 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 370 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 369=1969 by decide +kernel] at lower
  rw [show firstHeadScore 370=1970 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1969≤k := lower.trans starts
  have beforeEnd : k<1978 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 368 370
    Rebate800OrdinaryScanReads366To368.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads368To370

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads370To372

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage371

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24702,.truncation 4⟩, ⟨28695,.truncation 2⟩, ⟨31967,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26724,.truncation 3⟩, ⟨30666,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24691,.truncation 4⟩, ⟨28412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32767,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26500,.truncation 3⟩, ⟨26724,.neighbor⟩, ⟨30382,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24680,.truncation 4⟩, ⟨28412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33567,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26500,.truncation 3⟩, ⟨26724,.neighbor⟩, ⟨30382,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24670,.truncation 4⟩, ⟨28412,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26494,.truncation 3⟩, ⟨26495,.neighbor⟩, ⟨26497,.truncation 3⟩, ⟨26724,.neighbor⟩, ⟨30382,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage371

namespace Stage372

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24662,.truncation 4⟩, ⟨28693,.truncation 2⟩, ⟨31966,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26721,.truncation 3⟩, ⟨30665,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24644,.truncation 4⟩, ⟨28409,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26498,.truncation 3⟩, ⟨26721,.neighbor⟩, ⟨30381,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24627,.truncation 4⟩, ⟨28409,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33566,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26498,.truncation 3⟩, ⟨26721,.neighbor⟩, ⟨30381,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24609,.truncation 4⟩, ⟨28409,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26494,.truncation 3⟩, ⟨26721,.neighbor⟩, ⟨30381,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage372

private def plans : List Plan := [⟨Stage371.overrides,Stage371.pieces⟩, ⟨Stage372.overrides,Stage372.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 372 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1971 (ordinaryHeadBands% 1971,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 370 Rebate800OrdinaryScanReads368To370.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 370<headSlot k) (high : headSlot k≤372) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 371 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 372 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 371=1971 by decide +kernel] at lower
  rw [show firstHeadScore 372=1972 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1971≤k := lower.trans starts
  have beforeEnd : k<1980 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 370 372
    Rebate800OrdinaryScanReads368To370.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads370To372

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads372To374

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage373

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24711,.truncation 4⟩, ⟨28691,.truncation 2⟩, ⟨31965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26718,.truncation 3⟩, ⟨30664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24704,.truncation 4⟩, ⟨28407,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26494,.truncation 3⟩, ⟨26718,.neighbor⟩, ⟨30379,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24697,.truncation 4⟩, ⟨28407,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26494,.truncation 3⟩, ⟨26718,.neighbor⟩, ⟨30379,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24689,.truncation 4⟩, ⟨28407,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26489,.truncation 3⟩, ⟨26718,.neighbor⟩, ⟨30379,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage373

namespace Stage374

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24666,.truncation 4⟩, ⟨28689,.truncation 2⟩, ⟨31964,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26715,.truncation 3⟩, ⟨30663,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24650,.truncation 4⟩, ⟨28404,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32764,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26492,.truncation 3⟩, ⟨26715,.neighbor⟩, ⟨30377,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24635,.truncation 4⟩, ⟨28404,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33564,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26492,.truncation 3⟩, ⟨26715,.neighbor⟩, ⟨30377,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24620,.truncation 4⟩, ⟨28404,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26486,.truncation 3⟩, ⟨26487,.neighbor⟩, ⟨26488,.truncation 3⟩, ⟨26715,.neighbor⟩, ⟨30377,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage374

private def plans : List Plan := [⟨Stage373.overrides,Stage373.pieces⟩, ⟨Stage374.overrides,Stage374.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 374 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1973 (ordinaryHeadBands% 1973,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 372 Rebate800OrdinaryScanReads370To372.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 372<headSlot k) (high : headSlot k≤374) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 373 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 374 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 373=1973 by decide +kernel] at lower
  rw [show firstHeadScore 374=1974 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1973≤k := lower.trans starts
  have beforeEnd : k<1982 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 372 374
    Rebate800OrdinaryScanReads370To372.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads372To374

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads374To376

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage375

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24716,.truncation 4⟩, ⟨28687,.truncation 2⟩, ⟨31963,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26712,.truncation 3⟩, ⟨30661,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24711,.truncation 4⟩, ⟨28401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32763,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26485,.truncation 3⟩, ⟨26712,.neighbor⟩, ⟨30375,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24707,.truncation 4⟩, ⟨28401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33563,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26482,.truncation 3⟩, ⟨26483,.neighbor⟩, ⟨26485,.truncation 3⟩, ⟨26712,.neighbor⟩, ⟨30375,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24702,.truncation 4⟩, ⟨28401,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26479,.truncation 3⟩, ⟨26480,.neighbor⟩, ⟨26482,.truncation 3⟩, ⟨26712,.neighbor⟩, ⟨30375,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage375

namespace Stage376

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24677,.truncation 4⟩, ⟨28684,.truncation 2⟩, ⟨31962,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26709,.truncation 3⟩, ⟨30660,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24665,.truncation 4⟩, ⟨28398,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26482,.truncation 3⟩, ⟨26709,.neighbor⟩, ⟨30373,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24654,.truncation 4⟩, ⟨28398,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33562,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26482,.truncation 3⟩, ⟨26709,.neighbor⟩, ⟨30373,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24642,.truncation 4⟩, ⟨28398,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26476,.truncation 3⟩, ⟨26709,.neighbor⟩, ⟨30373,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage376

private def plans : List Plan := [⟨Stage375.overrides,Stage375.pieces⟩, ⟨Stage376.overrides,Stage376.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 376 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1975 (ordinaryHeadBands% 1975,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 374 Rebate800OrdinaryScanReads372To374.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 374<headSlot k) (high : headSlot k≤376) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 375 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 376 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 375=1975 by decide +kernel] at lower
  rw [show firstHeadScore 376=1976 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1975≤k := lower.trans starts
  have beforeEnd : k<1984 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 374 376
    Rebate800OrdinaryScanReads372To374.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads374To376

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads376To378

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage377

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24680,.truncation 4⟩, ⟨28682,.truncation 2⟩, ⟨31961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26705,.truncation 3⟩, ⟨30659,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24670,.truncation 4⟩, ⟨28395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26478,.truncation 3⟩, ⟨26705,.neighbor⟩, ⟨30371,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24660,.truncation 4⟩, ⟨28395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26478,.truncation 3⟩, ⟨26705,.neighbor⟩, ⟨30371,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24650,.truncation 4⟩, ⟨28395,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26475,.truncation 3⟩, ⟨26705,.neighbor⟩, ⟨30371,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage377

namespace Stage378

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24696,.truncation 4⟩, ⟨28680,.truncation 2⟩, ⟨31960,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26702,.truncation 3⟩, ⟨30658,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24690,.truncation 4⟩, ⟨28392,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32760,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26475,.truncation 3⟩, ⟨26702,.neighbor⟩, ⟨30369,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24684,.truncation 4⟩, ⟨28392,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33560,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26475,.truncation 3⟩, ⟨26702,.neighbor⟩, ⟨30369,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24678,.truncation 4⟩, ⟨28392,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26471,.truncation 3⟩, ⟨26472,.neighbor⟩, ⟨26473,.truncation 3⟩, ⟨26702,.neighbor⟩, ⟨30369,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage378

private def plans : List Plan := [⟨Stage377.overrides,Stage377.pieces⟩, ⟨Stage378.overrides,Stage378.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 378 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1977 (ordinaryHeadBands% 1977,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 376 Rebate800OrdinaryScanReads374To376.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 376<headSlot k) (high : headSlot k≤378) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 377 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 378 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 377=1977 by decide +kernel] at lower
  rw [show firstHeadScore 378=1978 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1977≤k := lower.trans starts
  have beforeEnd : k<1986 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 376 378
    Rebate800OrdinaryScanReads374To376.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads376To378

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads378To380

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage379

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24662,.truncation 4⟩, ⟨28678,.truncation 2⟩, ⟨31959,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26699,.truncation 3⟩, ⟨30657,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24650,.truncation 4⟩, ⟨28389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32759,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26474,.truncation 3⟩, ⟨26699,.neighbor⟩, ⟨30367,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24638,.truncation 4⟩, ⟨28389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33559,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26474,.truncation 3⟩, ⟨26699,.neighbor⟩, ⟨30367,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24626,.truncation 4⟩, ⟨28389,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26467,.truncation 3⟩, ⟨26469,.neighbor⟩, ⟨26470,.truncation 3⟩, ⟨26699,.neighbor⟩, ⟨30367,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage379

namespace Stage380

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24687,.truncation 4⟩, ⟨28676,.truncation 2⟩, ⟨31958,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26696,.truncation 3⟩, ⟨30656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24681,.truncation 4⟩, ⟨28386,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26467,.truncation 3⟩, ⟨26696,.neighbor⟩, ⟨30365,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24674,.truncation 4⟩, ⟨28386,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33558,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26467,.truncation 3⟩, ⟨26696,.neighbor⟩, ⟨30365,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24668,.truncation 4⟩, ⟨28386,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26465,.truncation 3⟩, ⟨26696,.neighbor⟩, ⟨30365,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage380

private def plans : List Plan := [⟨Stage379.overrides,Stage379.pieces⟩, ⟨Stage380.overrides,Stage380.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 380 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1979 (ordinaryHeadBands% 1979,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 378 Rebate800OrdinaryScanReads376To378.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 378<headSlot k) (high : headSlot k≤380) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 379 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 380 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 379=1979 by decide +kernel] at lower
  rw [show firstHeadScore 380=1980 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1979≤k := lower.trans starts
  have beforeEnd : k<1988 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 378 380
    Rebate800OrdinaryScanReads376To378.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads378To380

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads380To382

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage381

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24651,.truncation 4⟩, ⟨28674,.truncation 2⟩, ⟨31957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26693,.truncation 3⟩, ⟨30655,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24639,.truncation 4⟩, ⟨28383,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26466,.truncation 3⟩, ⟨26693,.neighbor⟩, ⟨30364,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24626,.truncation 4⟩, ⟨28383,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26466,.truncation 3⟩, ⟨26693,.neighbor⟩, ⟨30364,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24614,.truncation 4⟩, ⟨28383,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26462,.truncation 3⟩, ⟨26693,.neighbor⟩, ⟨30364,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage381

namespace Stage382

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24668,.truncation 4⟩, ⟨28672,.truncation 2⟩, ⟨31956,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26690,.truncation 3⟩, ⟨30653,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24660,.truncation 4⟩, ⟨28381,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32756,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26463,.truncation 3⟩, ⟨26690,.neighbor⟩, ⟨30362,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24651,.truncation 4⟩, ⟨28381,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33556,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26463,.truncation 3⟩, ⟨26690,.neighbor⟩, ⟨30362,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24643,.truncation 4⟩, ⟨28381,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26462,.truncation 3⟩, ⟨26690,.neighbor⟩, ⟨30362,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage382

private def plans : List Plan := [⟨Stage381.overrides,Stage381.pieces⟩, ⟨Stage382.overrides,Stage382.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 382 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1981 (ordinaryHeadBands% 1981,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 380 Rebate800OrdinaryScanReads378To380.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 380<headSlot k) (high : headSlot k≤382) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 381 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 382 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 381=1981 by decide +kernel] at lower
  rw [show firstHeadScore 382=1982 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1981≤k := lower.trans starts
  have beforeEnd : k<1990 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 380 382
    Rebate800OrdinaryScanReads378To380.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads380To382

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads382To384

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage383

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24616,.truncation 4⟩, ⟨28670,.truncation 2⟩, ⟨31955,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26687,.truncation 3⟩, ⟨30652,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24599,.truncation 4⟩, ⟨28378,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32755,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26462,.truncation 3⟩, ⟨26687,.neighbor⟩, ⟨30360,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24581,.truncation 4⟩, ⟨28378,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33555,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26462,.truncation 3⟩, ⟨26687,.neighbor⟩, ⟨30360,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24563,.truncation 4⟩, ⟨28378,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26461,.truncation 3⟩, ⟨26687,.neighbor⟩, ⟨30360,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage383

namespace Stage384

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24669,.truncation 4⟩, ⟨28667,.truncation 2⟩, ⟨31954,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26684,.truncation 3⟩, ⟨30651,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24662,.truncation 4⟩, ⟨28375,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26458,.truncation 3⟩, ⟨26684,.neighbor⟩, ⟨30358,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24655,.truncation 4⟩, ⟨28375,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33554,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26458,.truncation 3⟩, ⟨26684,.neighbor⟩, ⟨30358,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24648,.truncation 4⟩, ⟨28375,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26454,.truncation 3⟩, ⟨26457,.neighbor⟩, ⟨26458,.truncation 3⟩, ⟨26684,.neighbor⟩, ⟨30358,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage384

private def plans : List Plan := [⟨Stage383.overrides,Stage383.pieces⟩, ⟨Stage384.overrides,Stage384.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 384 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1983 (ordinaryHeadBands% 1983,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 382 Rebate800OrdinaryScanReads380To382.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 382<headSlot k) (high : headSlot k≤384) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 383 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 384 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 383=1983 by decide +kernel] at lower
  rw [show firstHeadScore 384=1984 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1983≤k := lower.trans starts
  have beforeEnd : k<1992 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 382 384
    Rebate800OrdinaryScanReads380To382.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads382To384

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads384To386

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage385

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24654,.truncation 4⟩, ⟨28665,.truncation 2⟩, ⟨31953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26680,.truncation 3⟩, ⟨30650,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24645,.truncation 4⟩, ⟨28372,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26455,.truncation 3⟩, ⟨26457,.neighbor⟩, ⟨26458,.truncation 3⟩, ⟨26680,.neighbor⟩, ⟨30356,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24636,.truncation 4⟩, ⟨28372,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26455,.truncation 3⟩, ⟨26457,.neighbor⟩, ⟨26458,.truncation 3⟩, ⟨26680,.neighbor⟩, ⟨30356,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24628,.truncation 4⟩, ⟨28372,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26454,.truncation 3⟩, ⟨26680,.neighbor⟩, ⟨30356,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage385

namespace Stage386

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24659,.truncation 4⟩, ⟨28663,.truncation 2⟩, ⟨31952,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26677,.truncation 3⟩, ⟨30649,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24652,.truncation 4⟩, ⟨28369,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32752,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26454,.truncation 3⟩, ⟨26677,.neighbor⟩, ⟨30354,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24645,.truncation 4⟩, ⟨28369,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33552,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26454,.truncation 3⟩, ⟨26677,.neighbor⟩, ⟨30354,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24638,.truncation 4⟩, ⟨28369,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26451,.truncation 3⟩, ⟨26452,.neighbor⟩, ⟨26454,.truncation 3⟩, ⟨26677,.neighbor⟩, ⟨30354,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage386

private def plans : List Plan := [⟨Stage385.overrides,Stage385.pieces⟩, ⟨Stage386.overrides,Stage386.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 386 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1985 (ordinaryHeadBands% 1985,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 384 Rebate800OrdinaryScanReads382To384.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 384<headSlot k) (high : headSlot k≤386) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 385 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 386 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 385=1985 by decide +kernel] at lower
  rw [show firstHeadScore 386=1986 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1985≤k := lower.trans starts
  have beforeEnd : k<1994 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 384 386
    Rebate800OrdinaryScanReads382To384.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads384To386

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads386To388

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage387

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24595,.truncation 4⟩, ⟨28661,.truncation 2⟩, ⟨31951,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26674,.truncation 3⟩, ⟨30648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24576,.truncation 4⟩, ⟨28366,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32751,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26454,.truncation 3⟩, ⟨26674,.neighbor⟩, ⟨30353,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24557,.truncation 4⟩, ⟨28366,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33551,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26454,.truncation 3⟩, ⟨26674,.neighbor⟩, ⟨30353,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24538,.truncation 4⟩, ⟨28366,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26450,.truncation 3⟩, ⟨26674,.neighbor⟩, ⟨30353,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage387

namespace Stage388

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24650,.truncation 4⟩, ⟨28659,.truncation 2⟩, ⟨31950,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26671,.truncation 3⟩, ⟨30647,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24643,.truncation 4⟩, ⟨28364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26450,.truncation 3⟩, ⟨26671,.neighbor⟩, ⟨30351,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24635,.truncation 4⟩, ⟨28364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33550,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26450,.truncation 3⟩, ⟨26671,.neighbor⟩, ⟨30351,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24628,.truncation 4⟩, ⟨28364,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26446,.truncation 3⟩, ⟨26671,.neighbor⟩, ⟨30351,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage388

private def plans : List Plan := [⟨Stage387.overrides,Stage387.pieces⟩, ⟨Stage388.overrides,Stage388.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 388 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1987 (ordinaryHeadBands% 1987,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 386 Rebate800OrdinaryScanReads384To386.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 386<headSlot k) (high : headSlot k≤388) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 387 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 388 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 387=1987 by decide +kernel] at lower
  rw [show firstHeadScore 388=1988 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1987≤k := lower.trans starts
  have beforeEnd : k<1996 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 386 388
    Rebate800OrdinaryScanReads384To386.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads386To388

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads388To390

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage389

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24645,.truncation 4⟩, ⟨28657,.truncation 2⟩, ⟨31949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26668,.truncation 3⟩, ⟨30646,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24638,.truncation 4⟩, ⟨28361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26446,.truncation 3⟩, ⟨26668,.neighbor⟩, ⟨30349,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24630,.truncation 4⟩, ⟨28361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26446,.truncation 3⟩, ⟨26668,.neighbor⟩, ⟨30349,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24623,.truncation 4⟩, ⟨28361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26442,.truncation 3⟩, ⟨26668,.neighbor⟩, ⟨30349,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage389

namespace Stage390

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24644,.truncation 4⟩, ⟨28655,.truncation 2⟩, ⟨31948,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26665,.truncation 3⟩, ⟨30644,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24638,.truncation 4⟩, ⟨28358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32748,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26441,.truncation 3⟩, ⟨26665,.neighbor⟩, ⟨30346,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24631,.truncation 4⟩, ⟨28358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33548,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26441,.truncation 3⟩, ⟨26665,.neighbor⟩, ⟨30346,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24625,.truncation 4⟩, ⟨28358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26434,.truncation 3⟩, ⟨26665,.neighbor⟩, ⟨30346,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage390

private def plans : List Plan := [⟨Stage389.overrides,Stage389.pieces⟩, ⟨Stage390.overrides,Stage390.pieces⟩]

def packed := Rebate800OrdinaryBoundary390.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1989 (ordinaryHeadBands% 1989,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 388 Rebate800OrdinaryScanReads386To388.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 388<headSlot k) (high : headSlot k≤390) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 389 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 390 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 389=1989 by decide +kernel] at lower
  rw [show firstHeadScore 390=1990 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1989≤k := lower.trans starts
  have beforeEnd : k<1998 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 388 390
    Rebate800OrdinaryScanReads386To388.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads388To390

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch358To390

theorem certified : Rebate800StageReads.CertifiedBlock 25000 358 390 Rebate800OrdinaryBoundary358.packed Rebate800OrdinaryBoundary390.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads358To360.block).append Rebate800OrdinaryScanReads360To362.block).append Rebate800OrdinaryScanReads362To364.block).append Rebate800OrdinaryScanReads364To366.block).append Rebate800OrdinaryScanReads366To368.block).append Rebate800OrdinaryScanReads368To370.block).append Rebate800OrdinaryScanReads370To372.block).append Rebate800OrdinaryScanReads372To374.block).append Rebate800OrdinaryScanReads374To376.block).append Rebate800OrdinaryScanReads376To378.block).append Rebate800OrdinaryScanReads378To380.block).append Rebate800OrdinaryScanReads380To382.block).append Rebate800OrdinaryScanReads382To384.block).append Rebate800OrdinaryScanReads384To386.block).append Rebate800OrdinaryScanReads386To388.block).append Rebate800OrdinaryScanReads388To390.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch358To390
