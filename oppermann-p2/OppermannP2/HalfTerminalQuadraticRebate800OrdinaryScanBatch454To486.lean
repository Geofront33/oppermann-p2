import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary454
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary486

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads454To456

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage455

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24372,.truncation 4⟩, ⟨28514,.truncation 2⟩, ⟨31883,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26459,.truncation 3⟩, ⟨30569,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24365,.truncation 4⟩, ⟨28166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32683,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26203,.truncation 3⟩, ⟨26459,.neighbor⟩, ⟨30220,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24358,.truncation 4⟩, ⟨28166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33483,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26203,.truncation 3⟩, ⟨26459,.neighbor⟩, ⟨30220,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24351,.truncation 4⟩, ⟨28166,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26194,.truncation 3⟩, ⟨26195,.neighbor⟩, ⟨26196,.truncation 3⟩, ⟨26459,.neighbor⟩, ⟨30220,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage455

namespace Stage456

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24297,.truncation 4⟩, ⟨28512,.truncation 2⟩, ⟨31882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26456,.truncation 3⟩, ⟨30568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24276,.truncation 4⟩, ⟨28163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32682,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26198,.truncation 3⟩, ⟨26200,.neighbor⟩, ⟨26201,.truncation 3⟩, ⟨26456,.neighbor⟩, ⟨30218,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24255,.truncation 4⟩, ⟨28163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33482,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26198,.truncation 3⟩, ⟨26200,.neighbor⟩, ⟨26201,.truncation 3⟩, ⟨26456,.neighbor⟩, ⟨30218,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24234,.truncation 4⟩, ⟨28163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26194,.truncation 3⟩, ⟨26456,.neighbor⟩, ⟨30218,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage456

private def plans : List Plan := [⟨Stage455.overrides,Stage455.pieces⟩, ⟨Stage456.overrides,Stage456.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 456 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2055 (ordinaryHeadBands% 2055,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 454 Rebate800OrdinaryBoundary454.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 454<headSlot k) (high : headSlot k≤456) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 455 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 456 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 455=2055 by decide +kernel] at lower
  rw [show firstHeadScore 456=2056 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2055≤k := lower.trans starts
  have beforeEnd : k<2064 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 454 456
    Rebate800OrdinaryBoundary454.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads454To456

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads456To458

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage457

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24360,.truncation 4⟩, ⟨28510,.truncation 2⟩, ⟨31881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26453,.truncation 3⟩, ⟨30567,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24351,.truncation 4⟩, ⟨28160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26194,.truncation 3⟩, ⟨26195,.neighbor⟩, ⟨26197,.truncation 3⟩, ⟨26453,.neighbor⟩, ⟨30216,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24344,.truncation 4⟩, ⟨28160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26194,.truncation 3⟩, ⟨26195,.neighbor⟩, ⟨26196,.truncation 3⟩, ⟨26453,.neighbor⟩, ⟨30216,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24336,.truncation 4⟩, ⟨28160,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26188,.truncation 3⟩, ⟨26453,.neighbor⟩, ⟨30216,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage457

namespace Stage458

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24337,.truncation 4⟩, ⟨28508,.truncation 2⟩, ⟨31880,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26450,.truncation 3⟩, ⟨30566,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24326,.truncation 4⟩, ⟨28157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32680,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26191,.truncation 3⟩, ⟨26193,.neighbor⟩, ⟨26194,.truncation 3⟩, ⟨26450,.neighbor⟩, ⟨30214,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24315,.truncation 4⟩, ⟨28157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33480,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26191,.truncation 3⟩, ⟨26193,.neighbor⟩, ⟨26194,.truncation 3⟩, ⟨26450,.neighbor⟩, ⟨30214,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24303,.truncation 4⟩, ⟨28157,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26186,.truncation 3⟩, ⟨26450,.neighbor⟩, ⟨30214,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage458

private def plans : List Plan := [⟨Stage457.overrides,Stage457.pieces⟩, ⟨Stage458.overrides,Stage458.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 458 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2057 (ordinaryHeadBands% 2057,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 456 Rebate800OrdinaryScanReads454To456.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 456<headSlot k) (high : headSlot k≤458) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 457 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 458 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 457=2057 by decide +kernel] at lower
  rw [show firstHeadScore 458=2058 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2057≤k := lower.trans starts
  have beforeEnd : k<2066 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 456 458
    Rebate800OrdinaryScanReads454To456.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads456To458

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads458To460

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage459

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24350,.truncation 4⟩, ⟨28506,.truncation 2⟩, ⟨31879,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26447,.truncation 3⟩, ⟨30565,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24342,.truncation 4⟩, ⟨28154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32679,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26188,.truncation 3⟩, ⟨26447,.neighbor⟩, ⟨30212,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24334,.truncation 4⟩, ⟨28154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33479,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26188,.truncation 3⟩, ⟨26447,.neighbor⟩, ⟨30212,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24326,.truncation 4⟩, ⟨28154,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26183,.truncation 3⟩, ⟨26447,.neighbor⟩, ⟨30212,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage459

namespace Stage460

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24297,.truncation 4⟩, ⟨28504,.truncation 2⟩, ⟨31878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26444,.truncation 3⟩, ⟨30564,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24279,.truncation 4⟩, ⟨28151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32678,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26186,.truncation 3⟩, ⟨26444,.neighbor⟩, ⟨30211,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24261,.truncation 4⟩, ⟨28151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33478,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26186,.truncation 3⟩, ⟨26444,.neighbor⟩, ⟨30211,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24243,.truncation 4⟩, ⟨28151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26178,.truncation 3⟩, ⟨26180,.neighbor⟩, ⟨26182,.truncation 3⟩, ⟨26444,.neighbor⟩, ⟨30211,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage460

private def plans : List Plan := [⟨Stage459.overrides,Stage459.pieces⟩, ⟨Stage460.overrides,Stage460.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 460 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2059 (ordinaryHeadBands% 2059,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 458 Rebate800OrdinaryScanReads456To458.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 458<headSlot k) (high : headSlot k≤460) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 459 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 460 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 459=2059 by decide +kernel] at lower
  rw [show firstHeadScore 460=2060 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2059≤k := lower.trans starts
  have beforeEnd : k<2068 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 458 460
    Rebate800OrdinaryScanReads456To458.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads458To460

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads460To462

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage461

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24350,.truncation 4⟩, ⟨28502,.truncation 2⟩, ⟨31877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26441,.truncation 3⟩, ⟨30562,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24343,.truncation 4⟩, ⟨28149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26182,.truncation 3⟩, ⟨26441,.neighbor⟩, ⟨30208,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24336,.truncation 4⟩, ⟨28149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26182,.truncation 3⟩, ⟨26441,.neighbor⟩, ⟨30208,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24330,.truncation 4⟩, ⟨28149,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26174,.truncation 3⟩, ⟨26175,.neighbor⟩, ⟨26177,.truncation 3⟩, ⟨26441,.neighbor⟩, ⟨30208,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage461

namespace Stage462

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24332,.truncation 4⟩, ⟨28500,.truncation 2⟩, ⟨31876,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26438,.truncation 3⟩, ⟨30561,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24322,.truncation 4⟩, ⟨28146,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32676,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26178,.truncation 3⟩, ⟨26438,.neighbor⟩, ⟨30207,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24313,.truncation 4⟩, ⟨28146,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33476,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26178,.truncation 3⟩, ⟨26438,.neighbor⟩, ⟨30207,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24304,.truncation 4⟩, ⟨28146,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26171,.truncation 3⟩, ⟨26172,.neighbor⟩, ⟨26173,.truncation 3⟩, ⟨26438,.neighbor⟩, ⟨30207,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage462

private def plans : List Plan := [⟨Stage461.overrides,Stage461.pieces⟩, ⟨Stage462.overrides,Stage462.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 462 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2061 (ordinaryHeadBands% 2061,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 460 Rebate800OrdinaryScanReads458To460.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 460<headSlot k) (high : headSlot k≤462) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 461 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 462 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 461=2061 by decide +kernel] at lower
  rw [show firstHeadScore 462=2062 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2061≤k := lower.trans starts
  have beforeEnd : k<2070 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 460 462
    Rebate800OrdinaryScanReads458To460.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads460To462

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads462To464

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage463

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24334,.truncation 4⟩, ⟨28497,.truncation 2⟩, ⟨31875,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26434,.truncation 3⟩, ⟨30560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24326,.truncation 4⟩, ⟨28143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32675,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26174,.truncation 3⟩, ⟨26434,.neighbor⟩, ⟨30204,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24318,.truncation 4⟩, ⟨28143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33475,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26174,.truncation 3⟩, ⟨26434,.neighbor⟩, ⟨30204,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24310,.truncation 4⟩, ⟨28143,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26163,.truncation 3⟩, ⟨26164,.neighbor⟩, ⟨26167,.truncation 3⟩, ⟨26434,.neighbor⟩, ⟨30204,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage463

namespace Stage464

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24338,.truncation 4⟩, ⟨28495,.truncation 2⟩, ⟨31874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26431,.truncation 3⟩, ⟨30559,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24331,.truncation 4⟩, ⟨28139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32674,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26163,.truncation 3⟩, ⟨26164,.neighbor⟩, ⟨26167,.truncation 3⟩, ⟨26170,.neighbor⟩, ⟨26171,.truncation 3⟩, ⟨26431,.neighbor⟩, ⟨30202,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24325,.truncation 4⟩, ⟨28139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33474,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26163,.truncation 3⟩, ⟨26164,.neighbor⟩, ⟨26167,.truncation 3⟩, ⟨26170,.neighbor⟩, ⟨26171,.truncation 3⟩, ⟨26431,.neighbor⟩, ⟨30202,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24318,.truncation 4⟩, ⟨28139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26162,.truncation 3⟩, ⟨26431,.neighbor⟩, ⟨30202,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage464

private def plans : List Plan := [⟨Stage463.overrides,Stage463.pieces⟩, ⟨Stage464.overrides,Stage464.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 464 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2063 (ordinaryHeadBands% 2063,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 462 Rebate800OrdinaryScanReads460To462.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 462<headSlot k) (high : headSlot k≤464) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 463 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 464 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 463=2063 by decide +kernel] at lower
  rw [show firstHeadScore 464=2064 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2063≤k := lower.trans starts
  have beforeEnd : k<2072 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 462 464
    Rebate800OrdinaryScanReads460To462.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads462To464

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads464To466

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage465

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24312,.truncation 4⟩, ⟨28493,.truncation 2⟩, ⟨31873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26428,.truncation 3⟩, ⟨30558,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24302,.truncation 4⟩, ⟨28136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26163,.truncation 3⟩, ⟨26164,.neighbor⟩, ⟨26165,.truncation 3⟩, ⟨26428,.neighbor⟩, ⟨30200,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24291,.truncation 4⟩, ⟨28136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26163,.truncation 3⟩, ⟨26164,.neighbor⟩, ⟨26165,.truncation 3⟩, ⟨26428,.neighbor⟩, ⟨30200,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24281,.truncation 4⟩, ⟨28136,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26159,.truncation 3⟩, ⟨26428,.neighbor⟩, ⟨30200,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage465

namespace Stage466

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24328,.truncation 4⟩, ⟨28491,.truncation 2⟩, ⟨31872,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26425,.truncation 3⟩, ⟨30556,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24322,.truncation 4⟩, ⟨28133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32672,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26159,.truncation 3⟩, ⟨26425,.neighbor⟩, ⟨30198,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24315,.truncation 4⟩, ⟨28133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33472,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26159,.truncation 3⟩, ⟨26425,.neighbor⟩, ⟨30198,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24308,.truncation 4⟩, ⟨28133,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26151,.truncation 3⟩, ⟨26153,.neighbor⟩, ⟨26154,.truncation 3⟩, ⟨26155,.neighbor⟩, ⟨26156,.truncation 3⟩, ⟨26425,.neighbor⟩, ⟨30198,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage466

private def plans : List Plan := [⟨Stage465.overrides,Stage465.pieces⟩, ⟨Stage466.overrides,Stage466.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 466 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2065 (ordinaryHeadBands% 2065,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 464 Rebate800OrdinaryScanReads462To464.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 464<headSlot k) (high : headSlot k≤466) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 465 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 466 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 465=2065 by decide +kernel] at lower
  rw [show firstHeadScore 466=2066 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2065≤k := lower.trans starts
  have beforeEnd : k<2074 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 464 466
    Rebate800OrdinaryScanReads462To464.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads464To466

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads466To468

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage467

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24291,.truncation 4⟩, ⟨28489,.truncation 2⟩, ⟨31871,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26422,.truncation 3⟩, ⟨30555,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24278,.truncation 4⟩, ⟨28130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32671,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26159,.truncation 3⟩, ⟨26422,.neighbor⟩, ⟨30197,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24265,.truncation 4⟩, ⟨28130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33471,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26159,.truncation 3⟩, ⟨26422,.neighbor⟩, ⟨30197,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24252,.truncation 4⟩, ⟨28130,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26151,.truncation 3⟩, ⟨26153,.neighbor⟩, ⟨26154,.truncation 3⟩, ⟨26422,.neighbor⟩, ⟨30197,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage467

namespace Stage468

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24321,.truncation 4⟩, ⟨28486,.truncation 2⟩, ⟨31870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26418,.truncation 3⟩, ⟨30554,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24315,.truncation 4⟩, ⟨28127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32670,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26151,.truncation 3⟩, ⟨26153,.neighbor⟩, ⟨26154,.truncation 3⟩, ⟨26418,.neighbor⟩, ⟨30194,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24309,.truncation 4⟩, ⟨28127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33470,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26151,.truncation 3⟩, ⟨26153,.neighbor⟩, ⟨26154,.truncation 3⟩, ⟨26418,.neighbor⟩, ⟨30194,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24302,.truncation 4⟩, ⟨28127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26143,.truncation 3⟩, ⟨26145,.neighbor⟩, ⟨26146,.truncation 3⟩, ⟨26418,.neighbor⟩, ⟨30194,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage468

private def plans : List Plan := [⟨Stage467.overrides,Stage467.pieces⟩, ⟨Stage468.overrides,Stage468.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 468 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2067 (ordinaryHeadBands% 2067,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 466 Rebate800OrdinaryScanReads464To466.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 466<headSlot k) (high : headSlot k≤468) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 467 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 468 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 467=2067 by decide +kernel] at lower
  rw [show firstHeadScore 468=2068 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2067≤k := lower.trans starts
  have beforeEnd : k<2076 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 466 468
    Rebate800OrdinaryScanReads464To466.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads466To468

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads468To470

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage469

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24273,.truncation 4⟩, ⟨28484,.truncation 2⟩, ⟨31869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26415,.truncation 3⟩, ⟨30553,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24258,.truncation 4⟩, ⟨28124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26148,.truncation 3⟩, ⟨26149,.neighbor⟩, ⟨26150,.truncation 3⟩, ⟨26415,.neighbor⟩, ⟨30193,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24243,.truncation 4⟩, ⟨28124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26148,.truncation 3⟩, ⟨26415,.neighbor⟩, ⟨30193,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24228,.truncation 4⟩, ⟨28124,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26143,.truncation 3⟩, ⟨26415,.neighbor⟩, ⟨30193,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage469

namespace Stage470

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24300,.truncation 4⟩, ⟨28482,.truncation 2⟩, ⟨31868,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26412,.truncation 3⟩, ⟨30552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24291,.truncation 4⟩, ⟨28122,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32668,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26147,.truncation 3⟩, ⟨26412,.neighbor⟩, ⟨30191,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24283,.truncation 4⟩, ⟨28122,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33468,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26147,.truncation 3⟩, ⟨26412,.neighbor⟩, ⟨30191,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24274,.truncation 4⟩, ⟨28122,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26139,.truncation 3⟩, ⟨26141,.neighbor⟩, ⟨26142,.truncation 3⟩, ⟨26412,.neighbor⟩, ⟨30191,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage470

private def plans : List Plan := [⟨Stage469.overrides,Stage469.pieces⟩, ⟨Stage470.overrides,Stage470.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 470 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2069 (ordinaryHeadBands% 2069,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 468 Rebate800OrdinaryScanReads466To468.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 468<headSlot k) (high : headSlot k≤470) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 469 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 470 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 469=2069 by decide +kernel] at lower
  rw [show firstHeadScore 470=2070 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2069≤k := lower.trans starts
  have beforeEnd : k<2078 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 468 470
    Rebate800OrdinaryScanReads466To468.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads468To470

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads470To472

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage471

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24299,.truncation 4⟩, ⟨28480,.truncation 2⟩, ⟨31867,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26409,.truncation 3⟩, ⟨30551,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24290,.truncation 4⟩, ⟨28119,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32667,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26143,.truncation 3⟩, ⟨26409,.neighbor⟩, ⟨30189,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24282,.truncation 4⟩, ⟨28119,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33467,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26143,.truncation 3⟩, ⟨26409,.neighbor⟩, ⟨30189,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24274,.truncation 4⟩, ⟨28119,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26136,.truncation 3⟩, ⟨26409,.neighbor⟩, ⟨30189,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage471

namespace Stage472

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24294,.truncation 4⟩, ⟨28478,.truncation 2⟩, ⟨31866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26406,.truncation 3⟩, ⟨30549,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24285,.truncation 4⟩, ⟨28116,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32666,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26137,.truncation 3⟩, ⟨26406,.neighbor⟩, ⟨30187,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24277,.truncation 4⟩, ⟨28116,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33466,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26137,.truncation 3⟩, ⟨26406,.neighbor⟩, ⟨30187,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24269,.truncation 4⟩, ⟨28116,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26134,.truncation 3⟩, ⟨26406,.neighbor⟩, ⟨30187,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage472

private def plans : List Plan := [⟨Stage471.overrides,Stage471.pieces⟩, ⟨Stage472.overrides,Stage472.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 472 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2071 (ordinaryHeadBands% 2071,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 470 Rebate800OrdinaryScanReads468To470.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 470<headSlot k) (high : headSlot k≤472) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 471 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 472 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 471=2071 by decide +kernel] at lower
  rw [show firstHeadScore 472=2072 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2071≤k := lower.trans starts
  have beforeEnd : k<2080 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 470 472
    Rebate800OrdinaryScanReads468To470.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads470To472

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads472To474

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage473

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24285,.truncation 4⟩, ⟨28476,.truncation 2⟩, ⟨31865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26403,.truncation 3⟩, ⟨30548,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24276,.truncation 4⟩, ⟨28113,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26135,.truncation 3⟩, ⟨26403,.neighbor⟩, ⟨30185,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24267,.truncation 4⟩, ⟨28113,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26135,.truncation 3⟩, ⟨26403,.neighbor⟩, ⟨30185,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24258,.truncation 4⟩, ⟨28113,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26127,.truncation 3⟩, ⟨26128,.neighbor⟩, ⟨26131,.truncation 3⟩, ⟨26403,.neighbor⟩, ⟨30185,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage473

namespace Stage474

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24284,.truncation 4⟩, ⟨28473,.truncation 2⟩, ⟨31864,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26400,.truncation 3⟩, ⟨30547,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24275,.truncation 4⟩, ⟨28110,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32664,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26134,.truncation 3⟩, ⟨26400,.neighbor⟩, ⟨30183,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24267,.truncation 4⟩, ⟨28110,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33464,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26134,.truncation 3⟩, ⟨26400,.neighbor⟩, ⟨30183,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24258,.truncation 4⟩, ⟨28110,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26125,.truncation 3⟩, ⟨26126,.neighbor⟩, ⟨26127,.truncation 3⟩, ⟨26400,.neighbor⟩, ⟨30183,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage474

private def plans : List Plan := [⟨Stage473.overrides,Stage473.pieces⟩, ⟨Stage474.overrides,Stage474.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 474 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2073 (ordinaryHeadBands% 2073,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 472 Rebate800OrdinaryScanReads470To472.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 472<headSlot k) (high : headSlot k≤474) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 473 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 474 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 473=2073 by decide +kernel] at lower
  rw [show firstHeadScore 474=2074 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2073≤k := lower.trans starts
  have beforeEnd : k<2082 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 472 474
    Rebate800OrdinaryScanReads470To472.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads472To474

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads474To476

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage475

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24283,.truncation 4⟩, ⟨28471,.truncation 2⟩, ⟨31863,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26396,.truncation 3⟩, ⟨30546,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24274,.truncation 4⟩, ⟨28107,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32663,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26127,.truncation 3⟩, ⟨26128,.neighbor⟩, ⟨26131,.truncation 3⟩, ⟨26396,.neighbor⟩, ⟨30181,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24266,.truncation 4⟩, ⟨28107,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33463,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26127,.truncation 3⟩, ⟨26129,.neighbor⟩, ⟨26131,.truncation 3⟩, ⟨26396,.neighbor⟩, ⟨30181,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24258,.truncation 4⟩, ⟨28107,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26121,.truncation 3⟩, ⟨26122,.neighbor⟩, ⟨26123,.truncation 3⟩, ⟨26396,.neighbor⟩, ⟨30181,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage475

namespace Stage476

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24266,.truncation 4⟩, ⟨28469,.truncation 2⟩, ⟨31862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26393,.truncation 3⟩, ⟨30545,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24256,.truncation 4⟩, ⟨28104,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32662,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26125,.truncation 3⟩, ⟨26393,.neighbor⟩, ⟨30179,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24245,.truncation 4⟩, ⟨28104,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33462,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26125,.truncation 3⟩, ⟨26393,.neighbor⟩, ⟨30179,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24235,.truncation 4⟩, ⟨28104,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26115,.truncation 3⟩, ⟨26117,.neighbor⟩, ⟨26118,.truncation 3⟩, ⟨26393,.neighbor⟩, ⟨30179,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage476

private def plans : List Plan := [⟨Stage475.overrides,Stage475.pieces⟩, ⟨Stage476.overrides,Stage476.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 476 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2075 (ordinaryHeadBands% 2075,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 474 Rebate800OrdinaryScanReads472To474.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 474<headSlot k) (high : headSlot k≤476) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 475 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 476 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 475=2075 by decide +kernel] at lower
  rw [show firstHeadScore 476=2076 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2075≤k := lower.trans starts
  have beforeEnd : k<2084 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 474 476
    Rebate800OrdinaryScanReads472To474.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads474To476

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads476To478

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage477

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24261,.truncation 4⟩, ⟨28467,.truncation 2⟩, ⟨31861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26390,.truncation 3⟩, ⟨30544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24251,.truncation 4⟩, ⟨28101,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26121,.truncation 3⟩, ⟨26122,.neighbor⟩, ⟨26123,.truncation 3⟩, ⟨26390,.neighbor⟩, ⟨30177,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24240,.truncation 4⟩, ⟨28101,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26121,.truncation 3⟩, ⟨26122,.neighbor⟩, ⟨26123,.truncation 3⟩, ⟨26390,.neighbor⟩, ⟨30177,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24229,.truncation 4⟩, ⟨28101,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26114,.truncation 3⟩, ⟨26390,.neighbor⟩, ⟨30177,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage477

namespace Stage478

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24252,.truncation 4⟩, ⟨28465,.truncation 2⟩, ⟨31860,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26387,.truncation 3⟩, ⟨30543,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24240,.truncation 4⟩, ⟨28098,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32660,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26119,.truncation 3⟩, ⟨26387,.neighbor⟩, ⟨30175,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24228,.truncation 4⟩, ⟨28098,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33460,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26118,.truncation 3⟩, ⟨26387,.neighbor⟩, ⟨30175,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24216,.truncation 4⟩, ⟨28098,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26112,.truncation 3⟩, ⟨26387,.neighbor⟩, ⟨30175,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage478

private def plans : List Plan := [⟨Stage477.overrides,Stage477.pieces⟩, ⟨Stage478.overrides,Stage478.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 478 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2077 (ordinaryHeadBands% 2077,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 476 Rebate800OrdinaryScanReads474To476.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 476<headSlot k) (high : headSlot k≤478) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 477 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 478 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 477=2077 by decide +kernel] at lower
  rw [show firstHeadScore 478=2078 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2077≤k := lower.trans starts
  have beforeEnd : k<2086 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 476 478
    Rebate800OrdinaryScanReads474To476.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads476To478

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads478To480

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage479

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24267,.truncation 4⟩, ⟨28463,.truncation 2⟩, ⟨31859,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26384,.truncation 3⟩, ⟨30542,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24258,.truncation 4⟩, ⟨28095,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32659,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26114,.truncation 3⟩, ⟨26384,.neighbor⟩, ⟨30173,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24250,.truncation 4⟩, ⟨28095,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33459,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26114,.truncation 3⟩, ⟨26384,.neighbor⟩, ⟨30173,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24242,.truncation 4⟩, ⟨28095,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26107,.truncation 3⟩, ⟨26109,.neighbor⟩, ⟨26110,.truncation 3⟩, ⟨26384,.neighbor⟩, ⟨30173,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage479

namespace Stage480

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24270,.truncation 4⟩, ⟨28460,.truncation 2⟩, ⟨31858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26381,.truncation 3⟩, ⟨30540,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24263,.truncation 4⟩, ⟨28092,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32658,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26111,.truncation 3⟩, ⟨26381,.neighbor⟩, ⟨30171,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24257,.truncation 4⟩, ⟨28092,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33458,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26111,.truncation 3⟩, ⟨26381,.neighbor⟩, ⟨30171,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24250,.truncation 4⟩, ⟨28092,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26100,.truncation 3⟩, ⟨26101,.neighbor⟩, ⟨26102,.truncation 3⟩, ⟨26103,.neighbor⟩, ⟨26104,.truncation 3⟩, ⟨26381,.neighbor⟩, ⟨30171,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage480

private def plans : List Plan := [⟨Stage479.overrides,Stage479.pieces⟩, ⟨Stage480.overrides,Stage480.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 480 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2079 (ordinaryHeadBands% 2079,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 478 Rebate800OrdinaryScanReads476To478.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 478<headSlot k) (high : headSlot k≤480) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 479 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 480 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 479=2079 by decide +kernel] at lower
  rw [show firstHeadScore 480=2080 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2079≤k := lower.trans starts
  have beforeEnd : k<2088 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 478 480
    Rebate800OrdinaryScanReads476To478.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads478To480

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads480To482

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage481

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24246,.truncation 4⟩, ⟨28458,.truncation 2⟩, ⟨31857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26377,.truncation 3⟩, ⟨30539,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24235,.truncation 4⟩, ⟨28089,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26105,.truncation 3⟩, ⟨26106,.neighbor⟩, ⟨26107,.truncation 3⟩, ⟨26109,.neighbor⟩, ⟨26110,.truncation 3⟩, ⟨26377,.neighbor⟩, ⟨30169,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24225,.truncation 4⟩, ⟨28089,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26104,.truncation 3⟩, ⟨26106,.neighbor⟩, ⟨26107,.truncation 3⟩, ⟨26377,.neighbor⟩, ⟨30169,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24214,.truncation 4⟩, ⟨28089,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26096,.truncation 3⟩, ⟨26098,.neighbor⟩, ⟨26099,.truncation 3⟩, ⟨26377,.neighbor⟩, ⟨30169,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage481

namespace Stage482

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24225,.truncation 4⟩, ⟨28456,.truncation 2⟩, ⟨31856,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26374,.truncation 3⟩, ⟨30538,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24211,.truncation 4⟩, ⟨28086,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32656,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26100,.truncation 3⟩, ⟨26101,.neighbor⟩, ⟨26104,.truncation 3⟩, ⟨26106,.neighbor⟩, ⟨26107,.truncation 3⟩, ⟨26374,.neighbor⟩, ⟨30167,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24197,.truncation 4⟩, ⟨28086,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33456,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26100,.truncation 3⟩, ⟨26101,.neighbor⟩, ⟨26104,.truncation 3⟩, ⟨26106,.neighbor⟩, ⟨26107,.truncation 3⟩, ⟨26374,.neighbor⟩, ⟨30167,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24184,.truncation 4⟩, ⟨28086,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26096,.truncation 3⟩, ⟨26374,.neighbor⟩, ⟨30167,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage482

private def plans : List Plan := [⟨Stage481.overrides,Stage481.pieces⟩, ⟨Stage482.overrides,Stage482.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 482 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2081 (ordinaryHeadBands% 2081,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 480 Rebate800OrdinaryScanReads478To480.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 480<headSlot k) (high : headSlot k≤482) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 481 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 482 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 481=2081 by decide +kernel] at lower
  rw [show firstHeadScore 482=2082 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2081≤k := lower.trans starts
  have beforeEnd : k<2090 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 480 482
    Rebate800OrdinaryScanReads478To480.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads480To482

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads482To484

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage483

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24240,.truncation 4⟩, ⟨28454,.truncation 2⟩, ⟨31855,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26371,.truncation 3⟩, ⟨30537,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24230,.truncation 4⟩, ⟨28083,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32655,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26100,.truncation 3⟩, ⟨26371,.neighbor⟩, ⟨30165,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24220,.truncation 4⟩, ⟨28083,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33455,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26096,.truncation 3⟩, ⟨26097,.neighbor⟩, ⟨26100,.truncation 3⟩, ⟨26371,.neighbor⟩, ⟨30165,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24210,.truncation 4⟩, ⟨28083,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26090,.truncation 3⟩, ⟨26091,.neighbor⟩, ⟨26092,.truncation 3⟩, ⟨26371,.neighbor⟩, ⟨30165,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage483

namespace Stage484

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24246,.truncation 4⟩, ⟨28452,.truncation 2⟩, ⟨31854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26368,.truncation 3⟩, ⟨30536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24238,.truncation 4⟩, ⟨28080,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32654,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26094,.truncation 3⟩, ⟨26095,.neighbor⟩, ⟨26096,.truncation 3⟩, ⟨26368,.neighbor⟩, ⟨30163,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24230,.truncation 4⟩, ⟨28080,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33454,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26094,.truncation 3⟩, ⟨26095,.neighbor⟩, ⟨26096,.truncation 3⟩, ⟨26368,.neighbor⟩, ⟨30163,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24222,.truncation 4⟩, ⟨28080,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26088,.truncation 3⟩, ⟨26368,.neighbor⟩, ⟨30163,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage484

private def plans : List Plan := [⟨Stage483.overrides,Stage483.pieces⟩, ⟨Stage484.overrides,Stage484.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 484 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2083 (ordinaryHeadBands% 2083,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 482 Rebate800OrdinaryScanReads480To482.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 482<headSlot k) (high : headSlot k≤484) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 483 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 484 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 483=2083 by decide +kernel] at lower
  rw [show firstHeadScore 484=2084 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2083≤k := lower.trans starts
  have beforeEnd : k<2092 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 482 484
    Rebate800OrdinaryScanReads480To482.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads482To484

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads484To486

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage485

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24234,.truncation 4⟩, ⟨28450,.truncation 2⟩, ⟨31853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26365,.truncation 3⟩, ⟨30535,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24225,.truncation 4⟩, ⟨28077,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26090,.truncation 3⟩, ⟨26091,.neighbor⟩, ⟨26092,.truncation 3⟩, ⟨26365,.neighbor⟩, ⟨30161,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24215,.truncation 4⟩, ⟨28077,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26090,.truncation 3⟩, ⟨26091,.neighbor⟩, ⟨26092,.truncation 3⟩, ⟨26365,.neighbor⟩, ⟨30161,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24206,.truncation 4⟩, ⟨28077,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26084,.truncation 3⟩, ⟨26365,.neighbor⟩, ⟨30161,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage485

namespace Stage486

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨24229,.truncation 4⟩, ⟨28448,.truncation 2⟩, ⟨31852,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨26362,.truncation 3⟩, ⟨30533,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨24220,.truncation 4⟩, ⟨28074,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32652,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26088,.truncation 3⟩, ⟨26362,.neighbor⟩, ⟨30159,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨24210,.truncation 4⟩, ⟨28074,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33452,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26088,.truncation 3⟩, ⟨26362,.neighbor⟩, ⟨30159,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨24200,.truncation 4⟩, ⟨28074,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26081,.truncation 3⟩, ⟨26362,.neighbor⟩, ⟨30159,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage486

private def plans : List Plan := [⟨Stage485.overrides,Stage485.pieces⟩, ⟨Stage486.overrides,Stage486.pieces⟩]

def packed := Rebate800OrdinaryBoundary486.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2085 (ordinaryHeadBands% 2085,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 484 Rebate800OrdinaryScanReads482To484.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 484<headSlot k) (high : headSlot k≤486) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 485 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 486 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 485=2085 by decide +kernel] at lower
  rw [show firstHeadScore 486=2086 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2085≤k := lower.trans starts
  have beforeEnd : k<2094 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 484 486
    Rebate800OrdinaryScanReads482To484.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads484To486

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch454To486

theorem certified : Rebate800StageReads.CertifiedBlock 25000 454 486 Rebate800OrdinaryBoundary454.packed Rebate800OrdinaryBoundary486.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads454To456.block).append Rebate800OrdinaryScanReads456To458.block).append Rebate800OrdinaryScanReads458To460.block).append Rebate800OrdinaryScanReads460To462.block).append Rebate800OrdinaryScanReads462To464.block).append Rebate800OrdinaryScanReads464To466.block).append Rebate800OrdinaryScanReads466To468.block).append Rebate800OrdinaryScanReads468To470.block).append Rebate800OrdinaryScanReads470To472.block).append Rebate800OrdinaryScanReads472To474.block).append Rebate800OrdinaryScanReads474To476.block).append Rebate800OrdinaryScanReads476To478.block).append Rebate800OrdinaryScanReads478To480.block).append Rebate800OrdinaryScanReads480To482.block).append Rebate800OrdinaryScanReads482To484.block).append Rebate800OrdinaryScanReads484To486.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch454To486
