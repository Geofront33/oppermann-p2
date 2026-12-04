import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary390
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary422

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads390To392

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage391

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24625,.truncation 4⟩, ⟨28652,.truncation 2⟩, ⟨31947,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26662,.truncation 3⟩, ⟨30643,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24615,.truncation 4⟩, ⟨28355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32747,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26437,.truncation 3⟩, ⟨26662,.neighbor⟩, ⟨30345,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24605,.truncation 4⟩, ⟨28355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33547,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26437,.truncation 3⟩, ⟨26662,.neighbor⟩, ⟨30345,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24596,.truncation 4⟩, ⟨28355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26430,.truncation 3⟩, ⟨26432,.neighbor⟩, ⟨26434,.truncation 3⟩, ⟨26662,.neighbor⟩, ⟨30345,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage391

namespace Stage392

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24594,.truncation 4⟩, ⟨28650,.truncation 2⟩, ⟨31946,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26659,.truncation 3⟩, ⟨30642,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24580,.truncation 4⟩, ⟨28352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26434,.truncation 3⟩, ⟨26659,.neighbor⟩, ⟨30343,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24565,.truncation 4⟩, ⟨28352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33546,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26434,.truncation 3⟩, ⟨26659,.neighbor⟩, ⟨30343,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24551,.truncation 4⟩, ⟨28352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26427,.truncation 3⟩, ⟨26659,.neighbor⟩, ⟨30343,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage392

private def plans : List Plan := [⟨Stage391.overrides,Stage391.pieces⟩, ⟨Stage392.overrides,Stage392.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 392 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1991 (ordinaryHeadBands% 1991,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 390 Rebate800OrdinaryBoundary390.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 390<headSlot k) (high : headSlot k≤392) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 391 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 392 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 391=1991 by decide +kernel] at lower
  rw [show firstHeadScore 392=1992 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1991≤k := lower.trans starts
  have beforeEnd : k<2000 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 390 392
    Rebate800OrdinaryBoundary390.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads390To392

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads392To394

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage393

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24634,.truncation 4⟩, ⟨28648,.truncation 2⟩, ⟨31945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26655,.truncation 3⟩, ⟨30641,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24628,.truncation 4⟩, ⟨28349,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26427,.truncation 3⟩, ⟨26655,.neighbor⟩, ⟨30341,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24622,.truncation 4⟩, ⟨28349,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26427,.truncation 3⟩, ⟨26655,.neighbor⟩, ⟨30341,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24616,.truncation 4⟩, ⟨28349,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26426,.truncation 3⟩, ⟨26655,.neighbor⟩, ⟨30341,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage393

namespace Stage394

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24626,.truncation 4⟩, ⟨28646,.truncation 2⟩, ⟨31944,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26652,.truncation 3⟩, ⟨30640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24619,.truncation 4⟩, ⟨28346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32744,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26426,.truncation 3⟩, ⟨26652,.neighbor⟩, ⟨30339,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24611,.truncation 4⟩, ⟨28346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33544,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26426,.truncation 3⟩, ⟨26652,.neighbor⟩, ⟨30339,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24604,.truncation 4⟩, ⟨28346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26423,.truncation 3⟩, ⟨26652,.neighbor⟩, ⟨30339,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage394

private def plans : List Plan := [⟨Stage393.overrides,Stage393.pieces⟩, ⟨Stage394.overrides,Stage394.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 394 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1993 (ordinaryHeadBands% 1993,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 392 Rebate800OrdinaryScanReads390To392.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 392<headSlot k) (high : headSlot k≤394) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 393 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 394 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 393=1993 by decide +kernel] at lower
  rw [show firstHeadScore 394=1994 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1993≤k := lower.trans starts
  have beforeEnd : k<2002 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 392 394
    Rebate800OrdinaryScanReads390To392.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads392To394

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads394To396

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage395

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24616,.truncation 4⟩, ⟨28644,.truncation 2⟩, ⟨31943,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26649,.truncation 3⟩, ⟨30639,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24608,.truncation 4⟩, ⟨28343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32743,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26423,.truncation 3⟩, ⟨26649,.neighbor⟩, ⟨30337,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24600,.truncation 4⟩, ⟨28343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33543,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26423,.truncation 3⟩, ⟨26649,.neighbor⟩, ⟨30337,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24592,.truncation 4⟩, ⟨28343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26417,.truncation 3⟩, ⟨26649,.neighbor⟩, ⟨30337,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage395

namespace Stage396

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24616,.truncation 4⟩, ⟨28642,.truncation 2⟩, ⟨31942,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26646,.truncation 3⟩, ⟨30637,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24609,.truncation 4⟩, ⟨28340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26417,.truncation 3⟩, ⟨26646,.neighbor⟩, ⟨30335,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24601,.truncation 4⟩, ⟨28340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33542,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26417,.truncation 3⟩, ⟨26646,.neighbor⟩, ⟨30335,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24594,.truncation 4⟩, ⟨28340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26412,.truncation 3⟩, ⟨26413,.neighbor⟩, ⟨26415,.truncation 3⟩, ⟨26646,.neighbor⟩, ⟨30335,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage396

private def plans : List Plan := [⟨Stage395.overrides,Stage395.pieces⟩, ⟨Stage396.overrides,Stage396.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 396 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1995 (ordinaryHeadBands% 1995,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 394 Rebate800OrdinaryScanReads392To394.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 394<headSlot k) (high : headSlot k≤396) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 395 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 396 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 395=1995 by decide +kernel] at lower
  rw [show firstHeadScore 396=1996 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1995≤k := lower.trans starts
  have beforeEnd : k<2004 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 394 396
    Rebate800OrdinaryScanReads392To394.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads394To396

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads396To398

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage397

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24602,.truncation 4⟩, ⟨28639,.truncation 2⟩, ⟨31941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26643,.truncation 3⟩, ⟨30636,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24592,.truncation 4⟩, ⟨28337,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26415,.truncation 3⟩, ⟨26643,.neighbor⟩, ⟨30333,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24583,.truncation 4⟩, ⟨28337,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26415,.truncation 3⟩, ⟨26643,.neighbor⟩, ⟨30333,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24574,.truncation 4⟩, ⟨28337,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26410,.truncation 3⟩, ⟨26643,.neighbor⟩, ⟨30333,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage397

namespace Stage398

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24602,.truncation 4⟩, ⟨28637,.truncation 2⟩, ⟨31940,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26639,.truncation 3⟩, ⟨30635,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24593,.truncation 4⟩, ⟨28334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32740,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26410,.truncation 3⟩, ⟨26414,.neighbor⟩, ⟨26415,.truncation 3⟩, ⟨26639,.neighbor⟩, ⟨30331,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24585,.truncation 4⟩, ⟨28334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33540,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26410,.truncation 3⟩, ⟨26639,.neighbor⟩, ⟨30331,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24577,.truncation 4⟩, ⟨28334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26407,.truncation 3⟩, ⟨26639,.neighbor⟩, ⟨30331,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage398

private def plans : List Plan := [⟨Stage397.overrides,Stage397.pieces⟩, ⟨Stage398.overrides,Stage398.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 398 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1997 (ordinaryHeadBands% 1997,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 396 Rebate800OrdinaryScanReads394To396.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 396<headSlot k) (high : headSlot k≤398) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 397 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 398 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 397=1997 by decide +kernel] at lower
  rw [show firstHeadScore 398=1998 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1997≤k := lower.trans starts
  have beforeEnd : k<2006 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 396 398
    Rebate800OrdinaryScanReads394To396.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads396To398

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads398To400

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage399

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24609,.truncation 4⟩, ⟨28635,.truncation 2⟩, ⟨31939,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26636,.truncation 3⟩, ⟨30634,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24603,.truncation 4⟩, ⟨28331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32739,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26403,.truncation 3⟩, ⟨26404,.neighbor⟩, ⟨26407,.truncation 3⟩, ⟨26636,.neighbor⟩, ⟨30329,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24597,.truncation 4⟩, ⟨28331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33539,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26403,.truncation 3⟩, ⟨26405,.neighbor⟩, ⟨26407,.truncation 3⟩, ⟨26636,.neighbor⟩, ⟨30329,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24591,.truncation 4⟩, ⟨28331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26399,.truncation 3⟩, ⟨26636,.neighbor⟩, ⟨30329,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage399

namespace Stage400

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24587,.truncation 4⟩, ⟨28633,.truncation 2⟩, ⟨31938,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26633,.truncation 3⟩, ⟨30633,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24577,.truncation 4⟩, ⟨28328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26399,.truncation 3⟩, ⟨26400,.neighbor⟩, ⟨26402,.truncation 3⟩, ⟨26633,.neighbor⟩, ⟨30327,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24567,.truncation 4⟩, ⟨28328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33538,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26399,.truncation 3⟩, ⟨26400,.neighbor⟩, ⟨26402,.truncation 3⟩, ⟨26633,.neighbor⟩, ⟨30327,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24557,.truncation 4⟩, ⟨28328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26393,.truncation 3⟩, ⟨26394,.neighbor⟩, ⟨26395,.truncation 3⟩, ⟨26633,.neighbor⟩, ⟨30327,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage400

private def plans : List Plan := [⟨Stage399.overrides,Stage399.pieces⟩, ⟨Stage400.overrides,Stage400.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 400 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1999 (ordinaryHeadBands% 1999,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 398 Rebate800OrdinaryScanReads396To398.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 398<headSlot k) (high : headSlot k≤400) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 399 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 400 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 399=1999 by decide +kernel] at lower
  rw [show firstHeadScore 400=2000 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1999≤k := lower.trans starts
  have beforeEnd : k<2008 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 398 400
    Rebate800OrdinaryScanReads396To398.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads398To400

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads400To402

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage401

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24567,.truncation 4⟩, ⟨28631,.truncation 2⟩, ⟨31937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26630,.truncation 3⟩, ⟨30632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24554,.truncation 4⟩, ⟨28325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26399,.truncation 3⟩, ⟨26630,.neighbor⟩, ⟨30325,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24541,.truncation 4⟩, ⟨28325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26399,.truncation 3⟩, ⟨26630,.neighbor⟩, ⟨30325,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24529,.truncation 4⟩, ⟨28325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26392,.truncation 3⟩, ⟨26630,.neighbor⟩, ⟨30325,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage401

namespace Stage402

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24583,.truncation 4⟩, ⟨28629,.truncation 2⟩, ⟨31936,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26627,.truncation 3⟩, ⟨30630,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24573,.truncation 4⟩, ⟨28322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32736,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26392,.truncation 3⟩, ⟨26627,.neighbor⟩, ⟨30323,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24564,.truncation 4⟩, ⟨28322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33536,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26392,.truncation 3⟩, ⟨26627,.neighbor⟩, ⟨30323,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24556,.truncation 4⟩, ⟨28322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26389,.truncation 3⟩, ⟨26627,.neighbor⟩, ⟨30323,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage402

private def plans : List Plan := [⟨Stage401.overrides,Stage401.pieces⟩, ⟨Stage402.overrides,Stage402.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 402 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2001 (ordinaryHeadBands% 2001,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 400 Rebate800OrdinaryScanReads398To400.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 400<headSlot k) (high : headSlot k≤402) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 401 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 402 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 401=2001 by decide +kernel] at lower
  rw [show firstHeadScore 402=2002 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2001≤k := lower.trans starts
  have beforeEnd : k<2010 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 400 402
    Rebate800OrdinaryScanReads398To400.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads400To402

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads402To404

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage403

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24583,.truncation 4⟩, ⟨28627,.truncation 2⟩, ⟨31935,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26624,.truncation 3⟩, ⟨30629,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24574,.truncation 4⟩, ⟨28319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32735,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26389,.truncation 3⟩, ⟨26390,.neighbor⟩, ⟨26391,.truncation 3⟩, ⟨26624,.neighbor⟩, ⟨30321,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24566,.truncation 4⟩, ⟨28319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33535,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26389,.truncation 3⟩, ⟨26390,.neighbor⟩, ⟨26391,.truncation 3⟩, ⟨26624,.neighbor⟩, ⟨30321,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24558,.truncation 4⟩, ⟨28319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26384,.truncation 3⟩, ⟨26624,.neighbor⟩, ⟨30321,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage403

namespace Stage404

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24592,.truncation 4⟩, ⟨28624,.truncation 2⟩, ⟨31934,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26620,.truncation 3⟩, ⟨30628,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24587,.truncation 4⟩, ⟨28316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32734,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26384,.truncation 3⟩, ⟨26620,.neighbor⟩, ⟨30319,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24581,.truncation 4⟩, ⟨28316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33534,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26384,.truncation 3⟩, ⟨26620,.neighbor⟩, ⟨30319,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24576,.truncation 4⟩, ⟨28316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26378,.truncation 3⟩, ⟨26379,.neighbor⟩, ⟨26380,.truncation 3⟩, ⟨26620,.neighbor⟩, ⟨30319,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage404

private def plans : List Plan := [⟨Stage403.overrides,Stage403.pieces⟩, ⟨Stage404.overrides,Stage404.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 404 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2003 (ordinaryHeadBands% 2003,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 402 Rebate800OrdinaryScanReads400To402.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 402<headSlot k) (high : headSlot k≤404) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 403 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 404 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 403=2003 by decide +kernel] at lower
  rw [show firstHeadScore 404=2004 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2003≤k := lower.trans starts
  have beforeEnd : k<2012 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 402 404
    Rebate800OrdinaryScanReads400To402.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads402To404

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads404To406

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage405

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24578,.truncation 4⟩, ⟨28622,.truncation 2⟩, ⟨31933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26617,.truncation 3⟩, ⟨30627,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24570,.truncation 4⟩, ⟨28313,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26380,.truncation 3⟩, ⟨26381,.neighbor⟩, ⟨26384,.truncation 3⟩, ⟨26617,.neighbor⟩, ⟨30317,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24562,.truncation 4⟩, ⟨28313,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26380,.truncation 3⟩, ⟨26381,.neighbor⟩, ⟨26384,.truncation 3⟩, ⟨26617,.neighbor⟩, ⟨30317,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24555,.truncation 4⟩, ⟨28313,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26376,.truncation 3⟩, ⟨26617,.neighbor⟩, ⟨30317,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage405

namespace Stage406

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24568,.truncation 4⟩, ⟨28620,.truncation 2⟩, ⟨31932,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26614,.truncation 3⟩, ⟨30626,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24559,.truncation 4⟩, ⟨28310,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32732,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26376,.truncation 3⟩, ⟨26614,.neighbor⟩, ⟨30315,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24551,.truncation 4⟩, ⟨28310,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33532,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26376,.truncation 3⟩, ⟨26614,.neighbor⟩, ⟨30315,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24542,.truncation 4⟩, ⟨28310,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26371,.truncation 3⟩, ⟨26614,.neighbor⟩, ⟨30315,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage406

private def plans : List Plan := [⟨Stage405.overrides,Stage405.pieces⟩, ⟨Stage406.overrides,Stage406.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 406 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2005 (ordinaryHeadBands% 2005,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 404 Rebate800OrdinaryScanReads402To404.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 404<headSlot k) (high : headSlot k≤406) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 405 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 406 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 405=2005 by decide +kernel] at lower
  rw [show firstHeadScore 406=2006 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2005≤k := lower.trans starts
  have beforeEnd : k<2014 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 404 406
    Rebate800OrdinaryScanReads402To404.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads404To406

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads406To408

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage407

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24511,.truncation 4⟩, ⟨28618,.truncation 2⟩, ⟨31931,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26611,.truncation 3⟩, ⟨30625,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24492,.truncation 4⟩, ⟨28307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32731,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26375,.truncation 3⟩, ⟨26611,.neighbor⟩, ⟨30314,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24473,.truncation 4⟩, ⟨28307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33531,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26375,.truncation 3⟩, ⟨26611,.neighbor⟩, ⟨30314,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24454,.truncation 4⟩, ⟨28307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26368,.truncation 3⟩, ⟨26369,.neighbor⟩, ⟨26371,.truncation 3⟩, ⟨26611,.neighbor⟩, ⟨30314,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage407

namespace Stage408

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24571,.truncation 4⟩, ⟨28616,.truncation 2⟩, ⟨31930,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26608,.truncation 3⟩, ⟨30623,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24565,.truncation 4⟩, ⟨28305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32730,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26368,.truncation 3⟩, ⟨26369,.neighbor⟩, ⟨26370,.truncation 3⟩, ⟨26608,.neighbor⟩, ⟨30311,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24558,.truncation 4⟩, ⟨28305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33530,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26368,.truncation 3⟩, ⟨26369,.neighbor⟩, ⟨26370,.truncation 3⟩, ⟨26608,.neighbor⟩, ⟨30311,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24552,.truncation 4⟩, ⟨28305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26366,.truncation 3⟩, ⟨26608,.neighbor⟩, ⟨30311,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage408

private def plans : List Plan := [⟨Stage407.overrides,Stage407.pieces⟩, ⟨Stage408.overrides,Stage408.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 408 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2007 (ordinaryHeadBands% 2007,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 406 Rebate800OrdinaryScanReads404To406.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 406<headSlot k) (high : headSlot k≤408) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 407 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 408 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 407=2007 by decide +kernel] at lower
  rw [show firstHeadScore 408=2008 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2007≤k := lower.trans starts
  have beforeEnd : k<2016 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 406 408
    Rebate800OrdinaryScanReads404To406.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads406To408

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads408To410

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage409

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24548,.truncation 4⟩, ⟨28614,.truncation 2⟩, ⟨31929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26605,.truncation 3⟩, ⟨30622,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24538,.truncation 4⟩, ⟨28302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26368,.truncation 3⟩, ⟨26605,.neighbor⟩, ⟨30310,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24528,.truncation 4⟩, ⟨28302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26368,.truncation 3⟩, ⟨26605,.neighbor⟩, ⟨30310,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24518,.truncation 4⟩, ⟨28302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26362,.truncation 3⟩, ⟨26363,.neighbor⟩, ⟨26364,.truncation 3⟩, ⟨26605,.neighbor⟩, ⟨30310,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage409

namespace Stage410

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24558,.truncation 4⟩, ⟨28611,.truncation 2⟩, ⟨31928,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26601,.truncation 3⟩, ⟨30621,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24551,.truncation 4⟩, ⟨28299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32728,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26362,.truncation 3⟩, ⟨26363,.neighbor⟩, ⟨26364,.truncation 3⟩, ⟨26601,.neighbor⟩, ⟨30308,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24543,.truncation 4⟩, ⟨28299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33528,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26362,.truncation 3⟩, ⟨26363,.neighbor⟩, ⟨26364,.truncation 3⟩, ⟨26601,.neighbor⟩, ⟨30308,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24536,.truncation 4⟩, ⟨28299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26357,.truncation 3⟩, ⟨26601,.neighbor⟩, ⟨30308,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage410

private def plans : List Plan := [⟨Stage409.overrides,Stage409.pieces⟩, ⟨Stage410.overrides,Stage410.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 410 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2009 (ordinaryHeadBands% 2009,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 408 Rebate800OrdinaryScanReads406To408.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 408<headSlot k) (high : headSlot k≤410) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 409 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 410 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 409=2009 by decide +kernel] at lower
  rw [show firstHeadScore 410=2010 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2009≤k := lower.trans starts
  have beforeEnd : k<2018 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 408 410
    Rebate800OrdinaryScanReads406To408.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads408To410

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads410To412

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage411

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24549,.truncation 4⟩, ⟨28609,.truncation 2⟩, ⟨31927,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26598,.truncation 3⟩, ⟨30620,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24540,.truncation 4⟩, ⟨28296,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32727,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26357,.truncation 3⟩, ⟨26359,.neighbor⟩, ⟨26360,.truncation 3⟩, ⟨26598,.neighbor⟩, ⟨30306,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24532,.truncation 4⟩, ⟨28296,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33527,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26357,.truncation 3⟩, ⟨26359,.neighbor⟩, ⟨26360,.truncation 3⟩, ⟨26598,.neighbor⟩, ⟨30306,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24524,.truncation 4⟩, ⟨28296,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26353,.truncation 3⟩, ⟨26598,.neighbor⟩, ⟨30306,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage411

namespace Stage412

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24548,.truncation 4⟩, ⟨28607,.truncation 2⟩, ⟨31926,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26595,.truncation 3⟩, ⟨30619,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24541,.truncation 4⟩, ⟨28293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32726,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26353,.truncation 3⟩, ⟨26595,.neighbor⟩, ⟨30304,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24533,.truncation 4⟩, ⟨28293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33526,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26353,.truncation 3⟩, ⟨26595,.neighbor⟩, ⟨30304,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24526,.truncation 4⟩, ⟨28293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26349,.truncation 3⟩, ⟨26595,.neighbor⟩, ⟨30304,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage412

private def plans : List Plan := [⟨Stage411.overrides,Stage411.pieces⟩, ⟨Stage412.overrides,Stage412.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 412 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2011 (ordinaryHeadBands% 2011,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 410 Rebate800OrdinaryScanReads408To410.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 410<headSlot k) (high : headSlot k≤412) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 411 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 412 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 411=2011 by decide +kernel] at lower
  rw [show firstHeadScore 412=2012 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2011≤k := lower.trans starts
  have beforeEnd : k<2020 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 410 412
    Rebate800OrdinaryScanReads408To410.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads410To412

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads412To414

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage413

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24513,.truncation 4⟩, ⟨28605,.truncation 2⟩, ⟨31925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26592,.truncation 3⟩, ⟨30618,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24499,.truncation 4⟩, ⟨28290,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26352,.truncation 3⟩, ⟨26592,.neighbor⟩, ⟨30302,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24486,.truncation 4⟩, ⟨28290,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26352,.truncation 3⟩, ⟨26592,.neighbor⟩, ⟨30302,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24473,.truncation 4⟩, ⟨28290,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26349,.truncation 3⟩, ⟨26592,.neighbor⟩, ⟨30302,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage413

namespace Stage414

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24539,.truncation 4⟩, ⟨28603,.truncation 2⟩, ⟨31924,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26589,.truncation 3⟩, ⟨30616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24531,.truncation 4⟩, ⟨28287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32724,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26349,.truncation 3⟩, ⟨26589,.neighbor⟩, ⟨30300,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24523,.truncation 4⟩, ⟨28287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33524,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26349,.truncation 3⟩, ⟨26589,.neighbor⟩, ⟨30300,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24516,.truncation 4⟩, ⟨28287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26344,.truncation 3⟩, ⟨26589,.neighbor⟩, ⟨30300,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage414

private def plans : List Plan := [⟨Stage413.overrides,Stage413.pieces⟩, ⟨Stage414.overrides,Stage414.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 414 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2013 (ordinaryHeadBands% 2013,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 412 Rebate800OrdinaryScanReads410To412.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 412<headSlot k) (high : headSlot k≤414) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 413 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 414 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 413=2013 by decide +kernel] at lower
  rw [show firstHeadScore 414=2014 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2013≤k := lower.trans starts
  have beforeEnd : k<2022 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 412 414
    Rebate800OrdinaryScanReads410To412.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads412To414

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads414To416

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage415

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24538,.truncation 4⟩, ⟨28601,.truncation 2⟩, ⟨31923,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26586,.truncation 3⟩, ⟨30615,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24531,.truncation 4⟩, ⟨28284,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32723,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26345,.truncation 3⟩, ⟨26586,.neighbor⟩, ⟨30298,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24524,.truncation 4⟩, ⟨28284,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33523,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26345,.truncation 3⟩, ⟨26586,.neighbor⟩, ⟨30298,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24516,.truncation 4⟩, ⟨28284,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26341,.truncation 3⟩, ⟨26586,.neighbor⟩, ⟨30298,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage415

namespace Stage416

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24513,.truncation 4⟩, ⟨28598,.truncation 2⟩, ⟨31922,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26583,.truncation 3⟩, ⟨30614,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24502,.truncation 4⟩, ⟨28281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32722,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26342,.truncation 3⟩, ⟨26583,.neighbor⟩, ⟨30296,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24491,.truncation 4⟩, ⟨28281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33522,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26342,.truncation 3⟩, ⟨26583,.neighbor⟩, ⟨30296,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24480,.truncation 4⟩, ⟨28281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26337,.truncation 3⟩, ⟨26583,.neighbor⟩, ⟨30296,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage416

private def plans : List Plan := [⟨Stage415.overrides,Stage415.pieces⟩, ⟨Stage416.overrides,Stage416.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 416 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2015 (ordinaryHeadBands% 2015,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 414 Rebate800OrdinaryScanReads412To414.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 414<headSlot k) (high : headSlot k≤416) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 415 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 416 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 415=2015 by decide +kernel] at lower
  rw [show firstHeadScore 416=2016 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2015≤k := lower.trans starts
  have beforeEnd : k<2024 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 414 416
    Rebate800OrdinaryScanReads412To414.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads414To416

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads416To418

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage417

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24514,.truncation 4⟩, ⟨28596,.truncation 2⟩, ⟨31921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26579,.truncation 3⟩, ⟨30613,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24504,.truncation 4⟩, ⟨28278,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26339,.truncation 3⟩, ⟨26579,.neighbor⟩, ⟨30294,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24494,.truncation 4⟩, ⟨28278,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26339,.truncation 3⟩, ⟨26579,.neighbor⟩, ⟨30294,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24484,.truncation 4⟩, ⟨28278,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26333,.truncation 3⟩, ⟨26579,.neighbor⟩, ⟨30294,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage417

namespace Stage418

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24515,.truncation 4⟩, ⟨28594,.truncation 2⟩, ⟨31920,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26576,.truncation 3⟩, ⟨30612,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24505,.truncation 4⟩, ⟨28275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32720,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26335,.truncation 3⟩, ⟨26576,.neighbor⟩, ⟨30292,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24496,.truncation 4⟩, ⟨28275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33520,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26335,.truncation 3⟩, ⟨26576,.neighbor⟩, ⟨30292,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24487,.truncation 4⟩, ⟨28275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26331,.truncation 3⟩, ⟨26576,.neighbor⟩, ⟨30292,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage418

private def plans : List Plan := [⟨Stage417.overrides,Stage417.pieces⟩, ⟨Stage418.overrides,Stage418.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 418 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2017 (ordinaryHeadBands% 2017,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 416 Rebate800OrdinaryScanReads414To416.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 416<headSlot k) (high : headSlot k≤418) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 417 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 418 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 417=2017 by decide +kernel] at lower
  rw [show firstHeadScore 418=2018 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2017≤k := lower.trans starts
  have beforeEnd : k<2026 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 416 418
    Rebate800OrdinaryScanReads414To416.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads416To418

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads418To420

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage419

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24529,.truncation 4⟩, ⟨28592,.truncation 2⟩, ⟨31919,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26573,.truncation 3⟩, ⟨30611,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24523,.truncation 4⟩, ⟨28272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32719,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26331,.truncation 3⟩, ⟨26573,.neighbor⟩, ⟨30290,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24517,.truncation 4⟩, ⟨28272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33519,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26331,.truncation 3⟩, ⟨26573,.neighbor⟩, ⟨30290,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24512,.truncation 4⟩, ⟨28272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26321,.truncation 3⟩, ⟨26322,.neighbor⟩, ⟨26325,.truncation 3⟩, ⟨26573,.neighbor⟩, ⟨30290,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage419

namespace Stage420

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24499,.truncation 4⟩, ⟨28590,.truncation 2⟩, ⟨31918,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26570,.truncation 3⟩, ⟨30610,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24489,.truncation 4⟩, ⟨28269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32718,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26325,.truncation 3⟩, ⟨26326,.neighbor⟩, ⟨26328,.truncation 3⟩, ⟨26570,.neighbor⟩, ⟨30288,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24479,.truncation 4⟩, ⟨28269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33518,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26325,.truncation 3⟩, ⟨26326,.neighbor⟩, ⟨26328,.truncation 3⟩, ⟨26570,.neighbor⟩, ⟨30288,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24468,.truncation 4⟩, ⟨28269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26321,.truncation 3⟩, ⟨26570,.neighbor⟩, ⟨30288,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage420

private def plans : List Plan := [⟨Stage419.overrides,Stage419.pieces⟩, ⟨Stage420.overrides,Stage420.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 420 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2019 (ordinaryHeadBands% 2019,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 418 Rebate800OrdinaryScanReads416To418.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 418<headSlot k) (high : headSlot k≤420) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 419 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 420 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 419=2019 by decide +kernel] at lower
  rw [show firstHeadScore 420=2020 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2019≤k := lower.trans starts
  have beforeEnd : k<2028 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 418 420
    Rebate800OrdinaryScanReads416To418.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads418To420

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads420To422

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage421

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24513,.truncation 4⟩, ⟨28588,.truncation 2⟩, ⟨31917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26567,.truncation 3⟩, ⟨30608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24506,.truncation 4⟩, ⟨28266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26321,.truncation 3⟩, ⟨26567,.neighbor⟩, ⟨30286,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24499,.truncation 4⟩, ⟨28266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26321,.truncation 3⟩, ⟨26567,.neighbor⟩, ⟨30286,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24492,.truncation 4⟩, ⟨28266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26317,.truncation 3⟩, ⟨26567,.neighbor⟩, ⟨30286,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage421

namespace Stage422

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24515,.truncation 4⟩, ⟨28585,.truncation 2⟩, ⟨31916,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26563,.truncation 3⟩, ⟨30607,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24509,.truncation 4⟩, ⟨28263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32716,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26317,.truncation 3⟩, ⟨26563,.neighbor⟩, ⟨30284,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24503,.truncation 4⟩, ⟨28263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33516,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26317,.truncation 3⟩, ⟨26563,.neighbor⟩, ⟨30284,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24497,.truncation 4⟩, ⟨28263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26313,.truncation 3⟩, ⟨26563,.neighbor⟩, ⟨30284,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage422

private def plans : List Plan := [⟨Stage421.overrides,Stage421.pieces⟩, ⟨Stage422.overrides,Stage422.pieces⟩]

def packed := Rebate800OrdinaryBoundary422.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2021 (ordinaryHeadBands% 2021,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 420 Rebate800OrdinaryScanReads418To420.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 420<headSlot k) (high : headSlot k≤422) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 421 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 422 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 421=2021 by decide +kernel] at lower
  rw [show firstHeadScore 422=2022 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2021≤k := lower.trans starts
  have beforeEnd : k<2030 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 420 422
    Rebate800OrdinaryScanReads418To420.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads420To422

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch390To422

theorem certified : Rebate800StageReads.CertifiedBlock 25000 390 422 Rebate800OrdinaryBoundary390.packed Rebate800OrdinaryBoundary422.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads390To392.block).append Rebate800OrdinaryScanReads392To394.block).append Rebate800OrdinaryScanReads394To396.block).append Rebate800OrdinaryScanReads396To398.block).append Rebate800OrdinaryScanReads398To400.block).append Rebate800OrdinaryScanReads400To402.block).append Rebate800OrdinaryScanReads402To404.block).append Rebate800OrdinaryScanReads404To406.block).append Rebate800OrdinaryScanReads406To408.block).append Rebate800OrdinaryScanReads408To410.block).append Rebate800OrdinaryScanReads410To412.block).append Rebate800OrdinaryScanReads412To414.block).append Rebate800OrdinaryScanReads414To416.block).append Rebate800OrdinaryScanReads416To418.block).append Rebate800OrdinaryScanReads418To420.block).append Rebate800OrdinaryScanReads420To422.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch390To422
