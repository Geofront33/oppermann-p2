import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary742
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary774

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads742To744

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage743

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23110,.truncation 4⟩, ⟨27850,.truncation 2⟩, ⟨31595,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25507,.truncation 3⟩, ⟨30052,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23099,.truncation 4⟩, ⟨27314,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32395,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25201,.truncation 3⟩, ⟨25202,.neighbor⟩, ⟨25203,.truncation 3⟩, ⟨25204,.neighbor⟩, ⟨25205,.truncation 3⟩, ⟨25507,.neighbor⟩, ⟨29656,.truncation 1⟩, ⟨30052,.neighbor⟩, ⟨30192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23088,.truncation 4⟩, ⟨27314,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33195,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25201,.truncation 3⟩, ⟨25204,.neighbor⟩, ⟨25205,.truncation 3⟩, ⟨25507,.neighbor⟩, ⟨29656,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23077,.truncation 4⟩, ⟨27314,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33995,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25180,.truncation 3⟩, ⟨25507,.neighbor⟩, ⟨29656,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage743

namespace Stage744

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23120,.truncation 4⟩, ⟨27848,.truncation 2⟩, ⟨31594,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25504,.truncation 3⟩, ⟨30050,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23112,.truncation 4⟩, ⟨27311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32394,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25198,.truncation 3⟩, ⟨25504,.neighbor⟩, ⟨29654,.truncation 1⟩, ⟨30050,.neighbor⟩, ⟨30191,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23104,.truncation 4⟩, ⟨27311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33194,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25195,.truncation 3⟩, ⟨25196,.neighbor⟩, ⟨25198,.truncation 3⟩, ⟨25504,.neighbor⟩, ⟨29654,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23096,.truncation 4⟩, ⟨27311,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33994,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25173,.truncation 3⟩, ⟨25174,.neighbor⟩, ⟨25175,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨25177,.truncation 3⟩, ⟨25504,.neighbor⟩, ⟨29654,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage744

private def plans : List Plan := [⟨Stage743.overrides,Stage743.pieces⟩, ⟨Stage744.overrides,Stage744.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 744 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2343 (ordinaryHeadBands% 2343,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 742 Rebate800OrdinaryBoundary742.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 742<headSlot k) (high : headSlot k≤744) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 743 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 744 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 743=2343 by decide +kernel] at lower
  rw [show firstHeadScore 744=2344 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2343≤k := lower.trans starts
  have beforeEnd : k<2352 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 742 744
    Rebate800OrdinaryBoundary742.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads742To744

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads744To746

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage745

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23102,.truncation 4⟩, ⟨27845,.truncation 2⟩, ⟨31593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25500,.truncation 3⟩, ⟨30048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23091,.truncation 4⟩, ⟨27308,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25193,.truncation 3⟩, ⟨25500,.neighbor⟩, ⟨29652,.truncation 1⟩, ⟨30048,.neighbor⟩, ⟨30190,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23080,.truncation 4⟩, ⟨27308,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25189,.truncation 3⟩, ⟨25191,.neighbor⟩, ⟨25193,.truncation 3⟩, ⟨25500,.neighbor⟩, ⟨29652,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23069,.truncation 4⟩, ⟨27308,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25171,.truncation 3⟩, ⟨25172,.neighbor⟩, ⟨25173,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨25177,.truncation 3⟩, ⟨25500,.neighbor⟩, ⟨29652,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage745

namespace Stage746

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23106,.truncation 4⟩, ⟨27843,.truncation 2⟩, ⟨31592,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25497,.truncation 3⟩, ⟨30046,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23096,.truncation 4⟩, ⟨27305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32392,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25186,.truncation 3⟩, ⟨25187,.neighbor⟩, ⟨25189,.truncation 3⟩, ⟨25192,.neighbor⟩, ⟨25193,.truncation 3⟩, ⟨25497,.neighbor⟩, ⟨29650,.truncation 1⟩, ⟨30046,.neighbor⟩, ⟨30188,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23086,.truncation 4⟩, ⟨27305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33192,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25185,.truncation 3⟩, ⟨25188,.neighbor⟩, ⟨25189,.truncation 3⟩, ⟨25192,.neighbor⟩, ⟨25193,.truncation 3⟩, ⟨25497,.neighbor⟩, ⟨29650,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23077,.truncation 4⟩, ⟨27305,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33992,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25167,.truncation 3⟩, ⟨25168,.neighbor⟩, ⟨25169,.truncation 3⟩, ⟨25172,.neighbor⟩, ⟨25173,.truncation 3⟩, ⟨25497,.neighbor⟩, ⟨29650,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage746

private def plans : List Plan := [⟨Stage745.overrides,Stage745.pieces⟩, ⟨Stage746.overrides,Stage746.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 746 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2345 (ordinaryHeadBands% 2345,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 744 Rebate800OrdinaryScanReads742To744.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 744<headSlot k) (high : headSlot k≤746) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 745 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 746 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 745=2345 by decide +kernel] at lower
  rw [show firstHeadScore 746=2346 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2345≤k := lower.trans starts
  have beforeEnd : k<2354 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 744 746
    Rebate800OrdinaryScanReads742To744.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads744To746

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads746To748

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage747

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23104,.truncation 4⟩, ⟨27841,.truncation 2⟩, ⟨31591,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25494,.truncation 3⟩, ⟨30044,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23095,.truncation 4⟩, ⟨27302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32391,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25185,.truncation 3⟩, ⟨25494,.neighbor⟩, ⟨29648,.truncation 1⟩, ⟨30044,.neighbor⟩, ⟨30187,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23086,.truncation 4⟩, ⟨27302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33191,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25185,.truncation 3⟩, ⟨25494,.neighbor⟩, ⟨29648,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23077,.truncation 4⟩, ⟨27302,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33991,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25164,.truncation 3⟩, ⟨25166,.neighbor⟩, ⟨25167,.truncation 3⟩, ⟨25494,.neighbor⟩, ⟨29648,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage747

namespace Stage748

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23090,.truncation 4⟩, ⟨27838,.truncation 2⟩, ⟨31590,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25490,.truncation 3⟩, ⟨30042,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23079,.truncation 4⟩, ⟨27299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32390,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25183,.truncation 3⟩, ⟨25490,.neighbor⟩, ⟨29646,.truncation 1⟩, ⟨30042,.neighbor⟩, ⟨30186,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23068,.truncation 4⟩, ⟨27299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33190,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25181,.truncation 3⟩, ⟨25490,.neighbor⟩, ⟨29646,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23058,.truncation 4⟩, ⟨27299,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33990,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25161,.truncation 3⟩, ⟨25490,.neighbor⟩, ⟨29646,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage748

private def plans : List Plan := [⟨Stage747.overrides,Stage747.pieces⟩, ⟨Stage748.overrides,Stage748.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 748 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2347 (ordinaryHeadBands% 2347,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 746 Rebate800OrdinaryScanReads744To746.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 746<headSlot k) (high : headSlot k≤748) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 747 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 748 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 747=2347 by decide +kernel] at lower
  rw [show firstHeadScore 748=2348 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2347≤k := lower.trans starts
  have beforeEnd : k<2356 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 746 748
    Rebate800OrdinaryScanReads744To746.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads746To748

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads748To750

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage749

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23086,.truncation 4⟩, ⟨27836,.truncation 2⟩, ⟨31589,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25487,.truncation 3⟩, ⟨30040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23075,.truncation 4⟩, ⟨27296,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25180,.truncation 3⟩, ⟨25487,.neighbor⟩, ⟨29644,.truncation 1⟩, ⟨30040,.neighbor⟩, ⟨30184,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23064,.truncation 4⟩, ⟨27296,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25175,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨25177,.truncation 3⟩, ⟨25178,.neighbor⟩, ⟨25180,.truncation 3⟩, ⟨25487,.neighbor⟩, ⟨29644,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23053,.truncation 4⟩, ⟨27296,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25158,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨25161,.truncation 3⟩, ⟨25487,.neighbor⟩, ⟨29644,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage749

namespace Stage750

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23086,.truncation 4⟩, ⟨27834,.truncation 2⟩, ⟨31588,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25484,.truncation 3⟩, ⟨30038,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23076,.truncation 4⟩, ⟨27293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32388,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25175,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨25177,.truncation 3⟩, ⟨25179,.neighbor⟩, ⟨25180,.truncation 3⟩, ⟨25484,.neighbor⟩, ⟨29642,.truncation 1⟩, ⟨30038,.neighbor⟩, ⟨30183,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23066,.truncation 4⟩, ⟨27293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33188,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25173,.truncation 3⟩, ⟨25174,.neighbor⟩, ⟨25175,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨25177,.truncation 3⟩, ⟨25484,.neighbor⟩, ⟨29642,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23056,.truncation 4⟩, ⟨27293,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33988,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25150,.truncation 3⟩, ⟨25151,.neighbor⟩, ⟨25155,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨25157,.truncation 3⟩, ⟨25484,.neighbor⟩, ⟨29642,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage750

private def plans : List Plan := [⟨Stage749.overrides,Stage749.pieces⟩, ⟨Stage750.overrides,Stage750.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 750 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2349 (ordinaryHeadBands% 2349,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 748 Rebate800OrdinaryScanReads746To748.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 748<headSlot k) (high : headSlot k≤750) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 749 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 750 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 749=2349 by decide +kernel] at lower
  rw [show firstHeadScore 750=2350 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2349≤k := lower.trans starts
  have beforeEnd : k<2358 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 748 750
    Rebate800OrdinaryScanReads746To748.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads748To750

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads750To752

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage751

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23080,.truncation 4⟩, ⟨27831,.truncation 2⟩, ⟨31587,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25480,.truncation 3⟩, ⟨30036,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23069,.truncation 4⟩, ⟨27290,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32387,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25171,.truncation 3⟩, ⟨25172,.neighbor⟩, ⟨25173,.truncation 3⟩, ⟨25176,.neighbor⟩, ⟨25177,.truncation 3⟩, ⟨25480,.neighbor⟩, ⟨29640,.truncation 1⟩, ⟨30036,.neighbor⟩, ⟨30182,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23059,.truncation 4⟩, ⟨27290,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33187,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25170,.truncation 3⟩, ⟨25172,.neighbor⟩, ⟨25173,.truncation 3⟩, ⟨25480,.neighbor⟩, ⟨29640,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23049,.truncation 4⟩, ⟨27290,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33987,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25149,.truncation 3⟩, ⟨25151,.neighbor⟩, ⟨25152,.truncation 3⟩, ⟨25153,.neighbor⟩, ⟨25154,.truncation 3⟩, ⟨25480,.neighbor⟩, ⟨29640,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage751

namespace Stage752

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23070,.truncation 4⟩, ⟨27829,.truncation 2⟩, ⟨31586,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25477,.truncation 3⟩, ⟨30034,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23058,.truncation 4⟩, ⟨27287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32386,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25170,.truncation 3⟩, ⟨25172,.neighbor⟩, ⟨25173,.truncation 3⟩, ⟨25477,.neighbor⟩, ⟨29638,.truncation 1⟩, ⟨30034,.neighbor⟩, ⟨30180,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23047,.truncation 4⟩, ⟨27287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33186,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25169,.truncation 3⟩, ⟨25172,.neighbor⟩, ⟨25173,.truncation 3⟩, ⟨25477,.neighbor⟩, ⟨29638,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23036,.truncation 4⟩, ⟨27287,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33986,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25148,.truncation 3⟩, ⟨25477,.neighbor⟩, ⟨29638,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage752

private def plans : List Plan := [⟨Stage751.overrides,Stage751.pieces⟩, ⟨Stage752.overrides,Stage752.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 752 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2351 (ordinaryHeadBands% 2351,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 750 Rebate800OrdinaryScanReads748To750.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 750<headSlot k) (high : headSlot k≤752) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 751 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 752 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 751=2351 by decide +kernel] at lower
  rw [show firstHeadScore 752=2352 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2351≤k := lower.trans starts
  have beforeEnd : k<2360 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 750 752
    Rebate800OrdinaryScanReads748To750.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads750To752

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads752To754

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage753

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23074,.truncation 4⟩, ⟨27827,.truncation 2⟩, ⟨31585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25474,.truncation 3⟩, ⟨30032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23064,.truncation 4⟩, ⟨27284,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25165,.truncation 3⟩, ⟨25166,.neighbor⟩, ⟨25167,.truncation 3⟩, ⟨25474,.neighbor⟩, ⟨29636,.truncation 1⟩, ⟨30032,.neighbor⟩, ⟨30179,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23054,.truncation 4⟩, ⟨27284,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25165,.truncation 3⟩, ⟨25166,.neighbor⟩, ⟨25167,.truncation 3⟩, ⟨25474,.neighbor⟩, ⟨29636,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23045,.truncation 4⟩, ⟨27284,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25146,.truncation 3⟩, ⟨25474,.neighbor⟩, ⟨29636,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage753

namespace Stage754

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23069,.truncation 4⟩, ⟨27824,.truncation 2⟩, ⟨31584,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25470,.truncation 3⟩, ⟨30030,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23060,.truncation 4⟩, ⟨27281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32384,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25161,.truncation 3⟩, ⟨25162,.neighbor⟩, ⟨25163,.truncation 3⟩, ⟨25470,.neighbor⟩, ⟨29634,.truncation 1⟩, ⟨30030,.neighbor⟩, ⟨30178,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23050,.truncation 4⟩, ⟨27281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33184,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25161,.truncation 3⟩, ⟨25470,.neighbor⟩, ⟨29634,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23040,.truncation 4⟩, ⟨27281,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33984,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25141,.truncation 3⟩, ⟨25142,.neighbor⟩, ⟨25145,.truncation 3⟩, ⟨25470,.neighbor⟩, ⟨29634,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage754

private def plans : List Plan := [⟨Stage753.overrides,Stage753.pieces⟩, ⟨Stage754.overrides,Stage754.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 754 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2353 (ordinaryHeadBands% 2353,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 752 Rebate800OrdinaryScanReads750To752.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 752<headSlot k) (high : headSlot k≤754) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 753 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 754 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 753=2353 by decide +kernel] at lower
  rw [show firstHeadScore 754=2354 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2353≤k := lower.trans starts
  have beforeEnd : k<2362 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 752 754
    Rebate800OrdinaryScanReads750To752.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads752To754

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads754To756

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage755

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23055,.truncation 4⟩, ⟨27822,.truncation 2⟩, ⟨31583,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25467,.truncation 3⟩, ⟨30028,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23043,.truncation 4⟩, ⟨27278,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32383,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25159,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨25161,.truncation 3⟩, ⟨25467,.neighbor⟩, ⟨29632,.truncation 1⟩, ⟨30028,.neighbor⟩, ⟨30176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23031,.truncation 4⟩, ⟨27278,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33183,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25158,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨25161,.truncation 3⟩, ⟨25467,.neighbor⟩, ⟨29632,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23019,.truncation 4⟩, ⟨27278,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33983,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25141,.truncation 3⟩, ⟨25467,.neighbor⟩, ⟨29632,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage755

namespace Stage756

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23067,.truncation 4⟩, ⟨27820,.truncation 2⟩, ⟨31582,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25464,.truncation 3⟩, ⟨30026,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23058,.truncation 4⟩, ⟨27275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32382,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25155,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨25157,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨25161,.truncation 3⟩, ⟨25464,.neighbor⟩, ⟨29630,.truncation 1⟩, ⟨30026,.neighbor⟩, ⟨30175,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23050,.truncation 4⟩, ⟨27275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33182,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25155,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨25157,.truncation 3⟩, ⟨25160,.neighbor⟩, ⟨25161,.truncation 3⟩, ⟨25464,.neighbor⟩, ⟨29630,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23042,.truncation 4⟩, ⟨27275,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33982,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25134,.truncation 3⟩, ⟨25135,.neighbor⟩, ⟨25136,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨25140,.truncation 3⟩, ⟨25464,.neighbor⟩, ⟨29630,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage756

private def plans : List Plan := [⟨Stage755.overrides,Stage755.pieces⟩, ⟨Stage756.overrides,Stage756.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 756 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2355 (ordinaryHeadBands% 2355,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 754 Rebate800OrdinaryScanReads752To754.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 754<headSlot k) (high : headSlot k≤756) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 755 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 756 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 755=2355 by decide +kernel] at lower
  rw [show firstHeadScore 756=2356 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2355≤k := lower.trans starts
  have beforeEnd : k<2364 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 754 756
    Rebate800OrdinaryScanReads752To754.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads754To756

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads756To758

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage757

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23049,.truncation 4⟩, ⟨27817,.truncation 2⟩, ⟨31581,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25460,.truncation 3⟩, ⟨30024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23037,.truncation 4⟩, ⟨27272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25150,.truncation 3⟩, ⟨25151,.neighbor⟩, ⟨25154,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨25157,.truncation 3⟩, ⟨25460,.neighbor⟩, ⟨29628,.truncation 1⟩, ⟨30024,.neighbor⟩, ⟨30174,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23026,.truncation 4⟩, ⟨27272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25149,.truncation 3⟩, ⟨25151,.neighbor⟩, ⟨25154,.truncation 3⟩, ⟨25156,.neighbor⟩, ⟨25157,.truncation 3⟩, ⟨25460,.neighbor⟩, ⟨29628,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23015,.truncation 4⟩, ⟨27272,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25131,.truncation 3⟩, ⟨25132,.neighbor⟩, ⟨25134,.truncation 3⟩, ⟨25460,.neighbor⟩, ⟨29628,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage757

namespace Stage758

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23054,.truncation 4⟩, ⟨27815,.truncation 2⟩, ⟨31580,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25457,.truncation 3⟩, ⟨30022,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23046,.truncation 4⟩, ⟨27269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32380,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25149,.truncation 3⟩, ⟨25457,.neighbor⟩, ⟨29626,.truncation 1⟩, ⟨30022,.neighbor⟩, ⟨30172,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23036,.truncation 4⟩, ⟨27269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33180,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25148,.truncation 3⟩, ⟨25457,.neighbor⟩, ⟨29626,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23027,.truncation 4⟩, ⟨27269,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33980,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25126,.truncation 3⟩, ⟨25127,.neighbor⟩, ⟨25128,.truncation 3⟩, ⟨25129,.neighbor⟩, ⟨25130,.truncation 3⟩, ⟨25457,.neighbor⟩, ⟨29626,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage758

private def plans : List Plan := [⟨Stage757.overrides,Stage757.pieces⟩, ⟨Stage758.overrides,Stage758.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 758 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2357 (ordinaryHeadBands% 2357,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 756 Rebate800OrdinaryScanReads754To756.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 756<headSlot k) (high : headSlot k≤758) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 757 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 758 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 757=2357 by decide +kernel] at lower
  rw [show firstHeadScore 758=2358 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2357≤k := lower.trans starts
  have beforeEnd : k<2366 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 756 758
    Rebate800OrdinaryScanReads754To756.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads756To758

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads758To760

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage759

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23048,.truncation 4⟩, ⟨27813,.truncation 2⟩, ⟨31579,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25454,.truncation 3⟩, ⟨30020,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23039,.truncation 4⟩, ⟨27266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32379,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25146,.truncation 3⟩, ⟨25454,.neighbor⟩, ⟨29624,.truncation 1⟩, ⟨30020,.neighbor⟩, ⟨30171,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23029,.truncation 4⟩, ⟨27266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33179,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25146,.truncation 3⟩, ⟨25454,.neighbor⟩, ⟨29624,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23019,.truncation 4⟩, ⟨27266,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33979,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25124,.truncation 3⟩, ⟨25454,.neighbor⟩, ⟨29624,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage759

namespace Stage760

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23048,.truncation 4⟩, ⟨27810,.truncation 2⟩, ⟨31578,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25450,.truncation 3⟩, ⟨30018,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23039,.truncation 4⟩, ⟨27263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32378,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25141,.truncation 3⟩, ⟨25142,.neighbor⟩, ⟨25145,.truncation 3⟩, ⟨25450,.neighbor⟩, ⟨29622,.truncation 1⟩, ⟨30018,.neighbor⟩, ⟨30169,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23030,.truncation 4⟩, ⟨27263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33178,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25141,.truncation 3⟩, ⟨25142,.neighbor⟩, ⟨25144,.truncation 3⟩, ⟨25450,.neighbor⟩, ⟨29622,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23021,.truncation 4⟩, ⟨27263,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33978,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25118,.truncation 3⟩, ⟨25119,.neighbor⟩, ⟨25122,.truncation 3⟩, ⟨25450,.neighbor⟩, ⟨29622,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage760

private def plans : List Plan := [⟨Stage759.overrides,Stage759.pieces⟩, ⟨Stage760.overrides,Stage760.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 760 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2359 (ordinaryHeadBands% 2359,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 758 Rebate800OrdinaryScanReads756To758.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 758<headSlot k) (high : headSlot k≤760) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 759 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 760 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 759=2359 by decide +kernel] at lower
  rw [show firstHeadScore 760=2360 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2359≤k := lower.trans starts
  have beforeEnd : k<2368 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 758 760
    Rebate800OrdinaryScanReads756To758.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads758To760

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads760To762

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage761

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23019,.truncation 4⟩, ⟨27808,.truncation 2⟩, ⟨31577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25447,.truncation 3⟩, ⟨30016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23005,.truncation 4⟩, ⟨27260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25141,.truncation 3⟩, ⟨25447,.neighbor⟩, ⟨29620,.truncation 1⟩, ⟨30016,.neighbor⟩, ⟨30168,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22991,.truncation 4⟩, ⟨27260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25141,.truncation 3⟩, ⟨25447,.neighbor⟩, ⟨29620,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22978,.truncation 4⟩, ⟨27260,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25118,.truncation 3⟩, ⟨25447,.neighbor⟩, ⟨29620,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage761

namespace Stage762

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23037,.truncation 4⟩, ⟨27806,.truncation 2⟩, ⟨31576,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25444,.truncation 3⟩, ⟨30014,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23028,.truncation 4⟩, ⟨27257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32376,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25136,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨25140,.truncation 3⟩, ⟨25444,.neighbor⟩, ⟨29618,.truncation 1⟩, ⟨30014,.neighbor⟩, ⟨30167,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23018,.truncation 4⟩, ⟨27257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33176,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25136,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨25140,.truncation 3⟩, ⟨25444,.neighbor⟩, ⟨29618,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨23009,.truncation 4⟩, ⟨27257,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33976,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25114,.truncation 3⟩, ⟨25444,.neighbor⟩, ⟨29618,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage762

private def plans : List Plan := [⟨Stage761.overrides,Stage761.pieces⟩, ⟨Stage762.overrides,Stage762.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 762 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2361 (ordinaryHeadBands% 2361,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 760 Rebate800OrdinaryScanReads758To760.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 760<headSlot k) (high : headSlot k≤762) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 761 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 762 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 761=2361 by decide +kernel] at lower
  rw [show firstHeadScore 762=2362 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2361≤k := lower.trans starts
  have beforeEnd : k<2370 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 760 762
    Rebate800OrdinaryScanReads758To760.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads760To762

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads762To764

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage763

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23009,.truncation 4⟩, ⟨27803,.truncation 2⟩, ⟨31575,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25440,.truncation 3⟩, ⟨30012,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22994,.truncation 4⟩, ⟨27254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32375,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25131,.truncation 3⟩, ⟨25132,.neighbor⟩, ⟨25134,.truncation 3⟩, ⟨25139,.neighbor⟩, ⟨25140,.truncation 3⟩, ⟨25440,.neighbor⟩, ⟨29616,.truncation 1⟩, ⟨30012,.neighbor⟩, ⟨30166,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22980,.truncation 4⟩, ⟨27254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33175,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25131,.truncation 3⟩, ⟨25132,.neighbor⟩, ⟨25134,.truncation 3⟩, ⟨25440,.neighbor⟩, ⟨29616,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22967,.truncation 4⟩, ⟨27254,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33975,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25114,.truncation 3⟩, ⟨25440,.neighbor⟩, ⟨29616,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage763

namespace Stage764

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23025,.truncation 4⟩, ⟨27801,.truncation 2⟩, ⟨31574,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25437,.truncation 3⟩, ⟨30010,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23015,.truncation 4⟩, ⟨27251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32374,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25131,.truncation 3⟩, ⟨25437,.neighbor⟩, ⟨29614,.truncation 1⟩, ⟨30010,.neighbor⟩, ⟨30164,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23005,.truncation 4⟩, ⟨27251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33174,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25128,.truncation 3⟩, ⟨25129,.neighbor⟩, ⟨25131,.truncation 3⟩, ⟨25437,.neighbor⟩, ⟨29614,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22995,.truncation 4⟩, ⟨27251,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33974,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25106,.truncation 3⟩, ⟨25107,.neighbor⟩, ⟨25110,.truncation 3⟩, ⟨25112,.neighbor⟩, ⟨25113,.truncation 3⟩, ⟨25437,.neighbor⟩, ⟨29614,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage764

private def plans : List Plan := [⟨Stage763.overrides,Stage763.pieces⟩, ⟨Stage764.overrides,Stage764.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 764 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2363 (ordinaryHeadBands% 2363,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 762 Rebate800OrdinaryScanReads760To762.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 762<headSlot k) (high : headSlot k≤764) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 763 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 764 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 763=2363 by decide +kernel] at lower
  rw [show firstHeadScore 764=2364 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2363≤k := lower.trans starts
  have beforeEnd : k<2372 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 762 764
    Rebate800OrdinaryScanReads760To762.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads762To764

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads764To766

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage765

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23023,.truncation 4⟩, ⟨27799,.truncation 2⟩, ⟨31573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25434,.truncation 3⟩, ⟨30008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23014,.truncation 4⟩, ⟨27248,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25125,.truncation 3⟩, ⟨25127,.neighbor⟩, ⟨25128,.truncation 3⟩, ⟨25434,.neighbor⟩, ⟨29612,.truncation 1⟩, ⟨30008,.neighbor⟩, ⟨30163,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨23005,.truncation 4⟩, ⟨27248,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25124,.truncation 3⟩, ⟨25434,.neighbor⟩, ⟨29612,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22995,.truncation 4⟩, ⟨27248,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25106,.truncation 3⟩, ⟨25434,.neighbor⟩, ⟨29612,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage765

namespace Stage766

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23017,.truncation 4⟩, ⟨27796,.truncation 2⟩, ⟨31572,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25430,.truncation 3⟩, ⟨30006,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨23007,.truncation 4⟩, ⟨27245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32372,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25124,.truncation 3⟩, ⟨25430,.neighbor⟩, ⟨29610,.truncation 1⟩, ⟨30006,.neighbor⟩, ⟨30161,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22998,.truncation 4⟩, ⟨27245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33172,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25122,.truncation 3⟩, ⟨25123,.neighbor⟩, ⟨25124,.truncation 3⟩, ⟨25430,.neighbor⟩, ⟨29610,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22988,.truncation 4⟩, ⟨27245,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33972,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25103,.truncation 3⟩, ⟨25430,.neighbor⟩, ⟨29610,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage766

private def plans : List Plan := [⟨Stage765.overrides,Stage765.pieces⟩, ⟨Stage766.overrides,Stage766.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 766 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2365 (ordinaryHeadBands% 2365,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 764 Rebate800OrdinaryScanReads762To764.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 764<headSlot k) (high : headSlot k≤766) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 765 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 766 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 765=2365 by decide +kernel] at lower
  rw [show firstHeadScore 766=2366 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2365≤k := lower.trans starts
  have beforeEnd : k<2374 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 764 766
    Rebate800OrdinaryScanReads762To764.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads764To766

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads766To768

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage767

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23008,.truncation 4⟩, ⟨27794,.truncation 2⟩, ⟨31571,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25427,.truncation 3⟩, ⟨30004,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22997,.truncation 4⟩, ⟨27242,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32371,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25118,.truncation 3⟩, ⟨25119,.neighbor⟩, ⟨25122,.truncation 3⟩, ⟨25427,.neighbor⟩, ⟨29608,.truncation 1⟩, ⟨30004,.neighbor⟩, ⟨30160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22987,.truncation 4⟩, ⟨27242,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33171,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25118,.truncation 3⟩, ⟨25427,.neighbor⟩, ⟨29608,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22976,.truncation 4⟩, ⟨27242,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33971,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25101,.truncation 3⟩, ⟨25427,.neighbor⟩, ⟨29608,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage767

namespace Stage768

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22990,.truncation 4⟩, ⟨27792,.truncation 2⟩, ⟨31570,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25424,.truncation 3⟩, ⟨30002,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22976,.truncation 4⟩, ⟨27239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32370,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25118,.truncation 3⟩, ⟨25424,.neighbor⟩, ⟨29606,.truncation 1⟩, ⟨30002,.neighbor⟩, ⟨30159,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22963,.truncation 4⟩, ⟨27239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33170,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25116,.truncation 3⟩, ⟨25424,.neighbor⟩, ⟨29606,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22950,.truncation 4⟩, ⟨27239,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33970,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25097,.truncation 3⟩, ⟨25099,.neighbor⟩, ⟨25100,.truncation 3⟩, ⟨25424,.neighbor⟩, ⟨29606,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage768

private def plans : List Plan := [⟨Stage767.overrides,Stage767.pieces⟩, ⟨Stage768.overrides,Stage768.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 768 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2367 (ordinaryHeadBands% 2367,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 766 Rebate800OrdinaryScanReads764To766.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 766<headSlot k) (high : headSlot k≤768) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 767 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 768 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 767=2367 by decide +kernel] at lower
  rw [show firstHeadScore 768=2368 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2367≤k := lower.trans starts
  have beforeEnd : k<2376 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 766 768
    Rebate800OrdinaryScanReads764To766.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads766To768

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads768To770

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage769

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22989,.truncation 4⟩, ⟨27789,.truncation 2⟩, ⟨31569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25420,.truncation 3⟩, ⟨30000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22977,.truncation 4⟩, ⟨27237,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25114,.truncation 3⟩, ⟨25420,.neighbor⟩, ⟨29605,.truncation 1⟩, ⟨30000,.neighbor⟩, ⟨30158,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22964,.truncation 4⟩, ⟨27237,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25114,.truncation 3⟩, ⟨25420,.neighbor⟩, ⟨29605,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22951,.truncation 4⟩, ⟨27237,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25094,.truncation 3⟩, ⟨25420,.neighbor⟩, ⟨29605,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage769

namespace Stage770

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22995,.truncation 4⟩, ⟨27787,.truncation 2⟩, ⟨31568,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25417,.truncation 3⟩, ⟨29998,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22984,.truncation 4⟩, ⟨27234,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32368,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25114,.truncation 3⟩, ⟨25417,.neighbor⟩, ⟨29603,.truncation 1⟩, ⟨29998,.neighbor⟩, ⟨30156,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22973,.truncation 4⟩, ⟨27234,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33168,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25114,.truncation 3⟩, ⟨25417,.neighbor⟩, ⟨29603,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22962,.truncation 4⟩, ⟨27234,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33968,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25086,.truncation 3⟩, ⟨25087,.neighbor⟩, ⟨25091,.truncation 3⟩, ⟨25417,.neighbor⟩, ⟨29603,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage770

private def plans : List Plan := [⟨Stage769.overrides,Stage769.pieces⟩, ⟨Stage770.overrides,Stage770.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 770 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2369 (ordinaryHeadBands% 2369,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 768 Rebate800OrdinaryScanReads766To768.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 768<headSlot k) (high : headSlot k≤770) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 769 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 770 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 769=2369 by decide +kernel] at lower
  rw [show firstHeadScore 770=2370 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2369≤k := lower.trans starts
  have beforeEnd : k<2378 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 768 770
    Rebate800OrdinaryScanReads766To768.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads768To770

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads770To772

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage771

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨23000,.truncation 4⟩, ⟨27785,.truncation 2⟩, ⟨31567,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25414,.truncation 3⟩, ⟨29996,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22991,.truncation 4⟩, ⟨27231,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32367,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25106,.truncation 3⟩, ⟨25107,.neighbor⟩, ⟨25110,.truncation 3⟩, ⟨25414,.neighbor⟩, ⟨29601,.truncation 1⟩, ⟨29996,.neighbor⟩, ⟨30155,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22983,.truncation 4⟩, ⟨27231,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33167,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25106,.truncation 3⟩, ⟨25108,.neighbor⟩, ⟨25109,.truncation 3⟩, ⟨25414,.neighbor⟩, ⟨29601,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22974,.truncation 4⟩, ⟨27231,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33967,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25086,.truncation 3⟩, ⟨25088,.neighbor⟩, ⟨25090,.truncation 3⟩, ⟨25414,.neighbor⟩, ⟨29601,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage771

namespace Stage772

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22983,.truncation 4⟩, ⟨27782,.truncation 2⟩, ⟨31566,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25410,.truncation 3⟩, ⟨29994,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22972,.truncation 4⟩, ⟨27228,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32366,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25106,.truncation 3⟩, ⟨25410,.neighbor⟩, ⟨29599,.truncation 1⟩, ⟨29994,.neighbor⟩, ⟨30154,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22960,.truncation 4⟩, ⟨27228,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33166,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25103,.truncation 3⟩, ⟨25104,.neighbor⟩, ⟨25106,.truncation 3⟩, ⟨25410,.neighbor⟩, ⟨29599,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22949,.truncation 4⟩, ⟨27228,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33966,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25086,.truncation 3⟩, ⟨25088,.neighbor⟩, ⟨25089,.truncation 3⟩, ⟨25410,.neighbor⟩, ⟨29599,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage772

private def plans : List Plan := [⟨Stage771.overrides,Stage771.pieces⟩, ⟨Stage772.overrides,Stage772.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 772 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2371 (ordinaryHeadBands% 2371,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 770 Rebate800OrdinaryScanReads768To770.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 770<headSlot k) (high : headSlot k≤772) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 771 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 772 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 771=2371 by decide +kernel] at lower
  rw [show firstHeadScore 772=2372 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2371≤k := lower.trans starts
  have beforeEnd : k<2380 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 770 772
    Rebate800OrdinaryScanReads768To770.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads770To772

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads772To774

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage773

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22982,.truncation 4⟩, ⟨27780,.truncation 2⟩, ⟨31565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25407,.truncation 3⟩, ⟨29992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22971,.truncation 4⟩, ⟨27225,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25103,.truncation 3⟩, ⟨25105,.neighbor⟩, ⟨25106,.truncation 3⟩, ⟨25407,.neighbor⟩, ⟨29597,.truncation 1⟩, ⟨29992,.neighbor⟩, ⟨30152,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22961,.truncation 4⟩, ⟨27225,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25103,.truncation 3⟩, ⟨25407,.neighbor⟩, ⟨29597,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22950,.truncation 4⟩, ⟨27225,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25078,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨25080,.truncation 3⟩, ⟨25407,.neighbor⟩, ⟨29597,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage773

namespace Stage774

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨22974,.truncation 4⟩, ⟨27778,.truncation 2⟩, ⟨31564,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨25404,.truncation 3⟩, ⟨29990,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨22962,.truncation 4⟩, ⟨27222,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32364,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨25103,.truncation 3⟩, ⟨25404,.neighbor⟩, ⟨29595,.truncation 1⟩, ⟨29990,.neighbor⟩, ⟨30151,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨22950,.truncation 4⟩, ⟨27222,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33164,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨25102,.truncation 3⟩, ⟨25404,.neighbor⟩, ⟨29595,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨22939,.truncation 4⟩, ⟨27222,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33964,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨25074,.truncation 3⟩, ⟨25075,.neighbor⟩, ⟨25078,.truncation 3⟩, ⟨25079,.neighbor⟩, ⟨25080,.truncation 3⟩, ⟨25404,.neighbor⟩, ⟨29595,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage774

private def plans : List Plan := [⟨Stage773.overrides,Stage773.pieces⟩, ⟨Stage774.overrides,Stage774.pieces⟩]

def packed := Rebate800OrdinaryBoundary774.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2373 (ordinaryHeadBands% 2373,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 772 Rebate800OrdinaryScanReads770To772.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 772<headSlot k) (high : headSlot k≤774) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 773 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 774 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 773=2373 by decide +kernel] at lower
  rw [show firstHeadScore 774=2374 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2373≤k := lower.trans starts
  have beforeEnd : k<2382 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 772 774
    Rebate800OrdinaryScanReads770To772.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads772To774

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch742To774

theorem certified : Rebate800StageReads.CertifiedBlock 25000 742 774 Rebate800OrdinaryBoundary742.packed Rebate800OrdinaryBoundary774.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads742To744.block).append Rebate800OrdinaryScanReads744To746.block).append Rebate800OrdinaryScanReads746To748.block).append Rebate800OrdinaryScanReads748To750.block).append Rebate800OrdinaryScanReads750To752.block).append Rebate800OrdinaryScanReads752To754.block).append Rebate800OrdinaryScanReads754To756.block).append Rebate800OrdinaryScanReads756To758.block).append Rebate800OrdinaryScanReads758To760.block).append Rebate800OrdinaryScanReads760To762.block).append Rebate800OrdinaryScanReads762To764.block).append Rebate800OrdinaryScanReads764To766.block).append Rebate800OrdinaryScanReads766To768.block).append Rebate800OrdinaryScanReads768To770.block).append Rebate800OrdinaryScanReads770To772.block).append Rebate800OrdinaryScanReads772To774.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch742To774
