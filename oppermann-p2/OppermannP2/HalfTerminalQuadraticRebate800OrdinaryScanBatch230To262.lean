import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary230
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary262

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads230To232

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage231

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25310,.truncation 4⟩, ⟨28997,.truncation 2⟩, ⟨32107,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27166,.truncation 3⟩, ⟨30828,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25305,.truncation 4⟩, ⟨28822,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32907,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27020,.truncation 3⟩, ⟨27166,.neighbor⟩, ⟨30652,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25299,.truncation 4⟩, ⟨28822,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33707,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27020,.truncation 3⟩, ⟨27166,.neighbor⟩, ⟨30652,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25294,.truncation 4⟩, ⟨28822,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27020,.truncation 3⟩, ⟨27166,.neighbor⟩, ⟨30652,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage231

namespace Stage232

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25263,.truncation 4⟩, ⟨28995,.truncation 2⟩, ⟨32106,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27163,.truncation 3⟩, ⟨30827,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25248,.truncation 4⟩, ⟨28819,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32906,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27020,.truncation 3⟩, ⟨27163,.neighbor⟩, ⟨30650,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25234,.truncation 4⟩, ⟨28819,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33706,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27020,.truncation 3⟩, ⟨27163,.neighbor⟩, ⟨30650,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25221,.truncation 4⟩, ⟨28819,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27015,.truncation 3⟩, ⟨27018,.neighbor⟩, ⟨27019,.truncation 3⟩, ⟨27163,.neighbor⟩, ⟨30650,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage232

private def plans : List Plan := [⟨Stage231.overrides,Stage231.pieces⟩, ⟨Stage232.overrides,Stage232.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 232 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1831 (ordinaryHeadBands% 1831,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 230 Rebate800OrdinaryBoundary230.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 230<headSlot k) (high : headSlot k≤232) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 231 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 232 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 231=1831 by decide +kernel] at lower
  rw [show firstHeadScore 232=1832 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1831≤k := lower.trans starts
  have beforeEnd : k<1840 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 230 232
    Rebate800OrdinaryBoundary230.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads230To232

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads232To234

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage233

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25307,.truncation 4⟩, ⟨28993,.truncation 2⟩, ⟨32105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27160,.truncation 3⟩, ⟨30826,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25303,.truncation 4⟩, ⟨28816,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27010,.truncation 3⟩, ⟨27160,.neighbor⟩, ⟨30648,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25299,.truncation 4⟩, ⟨28816,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27010,.truncation 3⟩, ⟨27160,.neighbor⟩, ⟨30648,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25294,.truncation 4⟩, ⟨28816,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27008,.truncation 3⟩, ⟨27160,.neighbor⟩, ⟨30648,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage233

namespace Stage234

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25287,.truncation 4⟩, ⟨28991,.truncation 2⟩, ⟨32104,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27157,.truncation 3⟩, ⟨30825,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25279,.truncation 4⟩, ⟨28813,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32904,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27008,.truncation 3⟩, ⟨27157,.neighbor⟩, ⟨30646,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25272,.truncation 4⟩, ⟨28813,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33704,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27008,.truncation 3⟩, ⟨27157,.neighbor⟩, ⟨30646,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25264,.truncation 4⟩, ⟨28813,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27008,.truncation 3⟩, ⟨27157,.neighbor⟩, ⟨30646,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage234

private def plans : List Plan := [⟨Stage233.overrides,Stage233.pieces⟩, ⟨Stage234.overrides,Stage234.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 234 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1833 (ordinaryHeadBands% 1833,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 232 Rebate800OrdinaryScanReads230To232.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 232<headSlot k) (high : headSlot k≤234) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 233 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 234 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 233=1833 by decide +kernel] at lower
  rw [show firstHeadScore 234=1834 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1833≤k := lower.trans starts
  have beforeEnd : k<1842 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 232 234
    Rebate800OrdinaryScanReads230To232.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads232To234

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads234To236

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage235

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25150,.truncation 4⟩, ⟨28989,.truncation 2⟩, ⟨32103,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27154,.truncation 3⟩, ⟨30824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25130,.truncation 4⟩, ⟨28810,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32903,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27008,.truncation 3⟩, ⟨27154,.neighbor⟩, ⟨30645,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25119,.truncation 4⟩, ⟨28810,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33703,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27008,.truncation 3⟩, ⟨27154,.neighbor⟩, ⟨30645,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25110,.truncation 4⟩, ⟨28810,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27008,.truncation 3⟩, ⟨27154,.neighbor⟩, ⟨30645,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage235

namespace Stage236

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25299,.truncation 4⟩, ⟨28987,.truncation 2⟩, ⟨32102,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27151,.truncation 3⟩, ⟨30822,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25295,.truncation 4⟩, ⟨28808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32902,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27000,.truncation 3⟩, ⟨27151,.neighbor⟩, ⟨30642,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25291,.truncation 4⟩, ⟨28808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33702,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27000,.truncation 3⟩, ⟨27151,.neighbor⟩, ⟨30642,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25288,.truncation 4⟩, ⟨28808,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27000,.truncation 3⟩, ⟨27151,.neighbor⟩, ⟨30642,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage236

private def plans : List Plan := [⟨Stage235.overrides,Stage235.pieces⟩, ⟨Stage236.overrides,Stage236.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 236 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1835 (ordinaryHeadBands% 1835,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 234 Rebate800OrdinaryScanReads232To234.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 234<headSlot k) (high : headSlot k≤236) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 235 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 236 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 235=1835 by decide +kernel] at lower
  rw [show firstHeadScore 236=1836 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1835≤k := lower.trans starts
  have beforeEnd : k<1844 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 234 236
    Rebate800OrdinaryScanReads232To234.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads234To236

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads236To238

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage237

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25259,.truncation 4⟩, ⟨28985,.truncation 2⟩, ⟨32101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27148,.truncation 3⟩, ⟨30821,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25248,.truncation 4⟩, ⟨28804,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27000,.truncation 3⟩, ⟨27148,.neighbor⟩, ⟨30641,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25237,.truncation 4⟩, ⟨28804,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33701,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27000,.truncation 3⟩, ⟨27148,.neighbor⟩, ⟨30641,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25226,.truncation 4⟩, ⟨28804,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26998,.truncation 3⟩, ⟨26999,.neighbor⟩, ⟨27000,.truncation 3⟩, ⟨27148,.neighbor⟩, ⟨30641,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage237

namespace Stage238

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25278,.truncation 4⟩, ⟨28982,.truncation 2⟩, ⟨32100,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27145,.truncation 3⟩, ⟨30820,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25272,.truncation 4⟩, ⟨28802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32900,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26996,.truncation 3⟩, ⟨27145,.neighbor⟩, ⟨30639,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25266,.truncation 4⟩, ⟨28802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33700,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26996,.truncation 3⟩, ⟨27145,.neighbor⟩, ⟨30639,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25259,.truncation 4⟩, ⟨28802,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26995,.truncation 3⟩, ⟨27145,.neighbor⟩, ⟨30639,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage238

private def plans : List Plan := [⟨Stage237.overrides,Stage237.pieces⟩, ⟨Stage238.overrides,Stage238.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 238 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1837 (ordinaryHeadBands% 1837,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 236 Rebate800OrdinaryScanReads234To236.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 236<headSlot k) (high : headSlot k≤238) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 237 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 238 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 237=1837 by decide +kernel] at lower
  rw [show firstHeadScore 238=1838 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1837≤k := lower.trans starts
  have beforeEnd : k<1846 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 236 238
    Rebate800OrdinaryScanReads234To236.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads236To238

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads238To240

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage239

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25249,.truncation 4⟩, ⟨28980,.truncation 2⟩, ⟨32099,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27142,.truncation 3⟩, ⟨30819,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25237,.truncation 4⟩, ⟨28799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32899,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26995,.truncation 3⟩, ⟨27142,.neighbor⟩, ⟨30637,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25226,.truncation 4⟩, ⟨28799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33699,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26995,.truncation 3⟩, ⟨27142,.neighbor⟩, ⟨30637,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25214,.truncation 4⟩, ⟨28799,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26995,.truncation 3⟩, ⟨27142,.neighbor⟩, ⟨30637,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage239

namespace Stage240

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25281,.truncation 4⟩, ⟨28978,.truncation 2⟩, ⟨32098,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27138,.truncation 3⟩, ⟨30818,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25277,.truncation 4⟩, ⟨28796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32898,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26988,.truncation 3⟩, ⟨26989,.neighbor⟩, ⟨26991,.truncation 3⟩, ⟨27138,.neighbor⟩, ⟨30635,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25273,.truncation 4⟩, ⟨28796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33698,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26988,.truncation 3⟩, ⟨26989,.neighbor⟩, ⟨26991,.truncation 3⟩, ⟨27138,.neighbor⟩, ⟨30635,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25269,.truncation 4⟩, ⟨28796,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26984,.truncation 3⟩, ⟨26985,.neighbor⟩, ⟨26987,.truncation 3⟩, ⟨27138,.neighbor⟩, ⟨30635,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage240

private def plans : List Plan := [⟨Stage239.overrides,Stage239.pieces⟩, ⟨Stage240.overrides,Stage240.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 240 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1839 (ordinaryHeadBands% 1839,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 238 Rebate800OrdinaryScanReads236To238.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 238<headSlot k) (high : headSlot k≤240) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 239 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 240 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 239=1839 by decide +kernel] at lower
  rw [show firstHeadScore 240=1840 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1839≤k := lower.trans starts
  have beforeEnd : k<1848 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 238 240
    Rebate800OrdinaryScanReads236To238.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads238To240

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads240To242

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage241

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25215,.truncation 4⟩, ⟨28976,.truncation 2⟩, ⟨32097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27135,.truncation 3⟩, ⟨30817,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25198,.truncation 4⟩, ⟨28793,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26984,.truncation 3⟩, ⟨26985,.neighbor⟩, ⟨26987,.truncation 3⟩, ⟨27135,.neighbor⟩, ⟨30633,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25182,.truncation 4⟩, ⟨28793,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26984,.truncation 3⟩, ⟨26985,.neighbor⟩, ⟨26987,.truncation 3⟩, ⟨27135,.neighbor⟩, ⟨30633,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25166,.truncation 4⟩, ⟨28793,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26984,.truncation 3⟩, ⟨27135,.neighbor⟩, ⟨30633,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage241

namespace Stage242

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25234,.truncation 4⟩, ⟨28974,.truncation 2⟩, ⟨32096,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27132,.truncation 3⟩, ⟨30816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25222,.truncation 4⟩, ⟨28790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32896,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26984,.truncation 3⟩, ⟨27132,.neighbor⟩, ⟨30631,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25210,.truncation 4⟩, ⟨28790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33696,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26984,.truncation 3⟩, ⟨27132,.neighbor⟩, ⟨30631,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25198,.truncation 4⟩, ⟨28790,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26984,.truncation 3⟩, ⟨27132,.neighbor⟩, ⟨30631,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage242

private def plans : List Plan := [⟨Stage241.overrides,Stage241.pieces⟩, ⟨Stage242.overrides,Stage242.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 242 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1841 (ordinaryHeadBands% 1841,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 240 Rebate800OrdinaryScanReads238To240.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 240<headSlot k) (high : headSlot k≤242) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 241 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 242 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 241=1841 by decide +kernel] at lower
  rw [show firstHeadScore 242=1842 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1841≤k := lower.trans starts
  have beforeEnd : k<1850 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 240 242
    Rebate800OrdinaryScanReads238To240.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads240To242

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads242To244

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage243

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25277,.truncation 4⟩, ⟨28972,.truncation 2⟩, ⟨32095,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27129,.truncation 3⟩, ⟨30814,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25274,.truncation 4⟩, ⟨28787,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32895,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26972,.truncation 3⟩, ⟨27129,.neighbor⟩, ⟨30629,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25272,.truncation 4⟩, ⟨28787,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33695,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26972,.truncation 3⟩, ⟨27129,.neighbor⟩, ⟨30629,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25270,.truncation 4⟩, ⟨28787,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26972,.truncation 3⟩, ⟨27129,.neighbor⟩, ⟨30629,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage243

namespace Stage244

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25239,.truncation 4⟩, ⟨28969,.truncation 2⟩, ⟨32094,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27125,.truncation 3⟩, ⟨30813,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25230,.truncation 4⟩, ⟨28784,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32894,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26972,.truncation 3⟩, ⟨27125,.neighbor⟩, ⟨30627,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25221,.truncation 4⟩, ⟨28784,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33694,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26972,.truncation 3⟩, ⟨27125,.neighbor⟩, ⟨30627,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25212,.truncation 4⟩, ⟨28784,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26968,.truncation 3⟩, ⟨26971,.neighbor⟩, ⟨26972,.truncation 3⟩, ⟨27125,.neighbor⟩, ⟨30627,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage244

private def plans : List Plan := [⟨Stage243.overrides,Stage243.pieces⟩, ⟨Stage244.overrides,Stage244.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 244 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1843 (ordinaryHeadBands% 1843,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 242 Rebate800OrdinaryScanReads240To242.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 242<headSlot k) (high : headSlot k≤244) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 243 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 244 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 243=1843 by decide +kernel] at lower
  rw [show firstHeadScore 244=1844 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1843≤k := lower.trans starts
  have beforeEnd : k<1852 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 242 244
    Rebate800OrdinaryScanReads240To242.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads242To244

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads244To246

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage245

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25253,.truncation 4⟩, ⟨28967,.truncation 2⟩, ⟨32093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27122,.truncation 3⟩, ⟨30812,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25247,.truncation 4⟩, ⟨28781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26964,.truncation 3⟩, ⟨27122,.neighbor⟩, ⟨30625,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25242,.truncation 4⟩, ⟨28781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33693,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26964,.truncation 3⟩, ⟨27122,.neighbor⟩, ⟨30625,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25237,.truncation 4⟩, ⟨28781,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26964,.truncation 3⟩, ⟨27122,.neighbor⟩, ⟨30625,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage245

namespace Stage246

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25241,.truncation 4⟩, ⟨28965,.truncation 2⟩, ⟨32092,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27119,.truncation 3⟩, ⟨30811,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25233,.truncation 4⟩, ⟨28778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32892,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26961,.truncation 3⟩, ⟨27119,.neighbor⟩, ⟨30623,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25226,.truncation 4⟩, ⟨28778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33692,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26961,.truncation 3⟩, ⟨27119,.neighbor⟩, ⟨30623,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25219,.truncation 4⟩, ⟨28778,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26957,.truncation 3⟩, ⟨26959,.neighbor⟩, ⟨26960,.truncation 3⟩, ⟨27119,.neighbor⟩, ⟨30623,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage246

private def plans : List Plan := [⟨Stage245.overrides,Stage245.pieces⟩, ⟨Stage246.overrides,Stage246.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 246 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1845 (ordinaryHeadBands% 1845,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 244 Rebate800OrdinaryScanReads242To244.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 244<headSlot k) (high : headSlot k≤246) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 245 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 246 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 245=1845 by decide +kernel] at lower
  rw [show firstHeadScore 246=1846 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1845≤k := lower.trans starts
  have beforeEnd : k<1854 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 244 246
    Rebate800OrdinaryScanReads242To244.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads244To246

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads246To248

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage247

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25244,.truncation 4⟩, ⟨28963,.truncation 2⟩, ⟨32091,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27116,.truncation 3⟩, ⟨30809,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25238,.truncation 4⟩, ⟨28775,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32891,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26957,.truncation 3⟩, ⟨27116,.neighbor⟩, ⟨30621,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25232,.truncation 4⟩, ⟨28775,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33691,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26957,.truncation 3⟩, ⟨27116,.neighbor⟩, ⟨30621,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25227,.truncation 4⟩, ⟨28775,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26956,.truncation 3⟩, ⟨27116,.neighbor⟩, ⟨30621,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage247

namespace Stage248

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25245,.truncation 4⟩, ⟨28960,.truncation 2⟩, ⟨32090,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27112,.truncation 3⟩, ⟨30808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25240,.truncation 4⟩, ⟨28772,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32890,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26949,.truncation 3⟩, ⟨26950,.neighbor⟩, ⟨26952,.truncation 3⟩, ⟨27112,.neighbor⟩, ⟨30618,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25236,.truncation 4⟩, ⟨28772,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33690,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26949,.truncation 3⟩, ⟨26950,.neighbor⟩, ⟨26952,.truncation 3⟩, ⟨27112,.neighbor⟩, ⟨30618,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25231,.truncation 4⟩, ⟨28772,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26948,.truncation 3⟩, ⟨27112,.neighbor⟩, ⟨30618,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage248

private def plans : List Plan := [⟨Stage247.overrides,Stage247.pieces⟩, ⟨Stage248.overrides,Stage248.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 248 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1847 (ordinaryHeadBands% 1847,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 246 Rebate800OrdinaryScanReads244To246.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 246<headSlot k) (high : headSlot k≤248) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 247 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 248 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 247=1847 by decide +kernel] at lower
  rw [show firstHeadScore 248=1848 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1847≤k := lower.trans starts
  have beforeEnd : k<1856 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 246 248
    Rebate800OrdinaryScanReads244To246.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads246To248

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads248To250

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage249

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25234,.truncation 4⟩, ⟨28958,.truncation 2⟩, ⟨32089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27109,.truncation 3⟩, ⟨30807,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25228,.truncation 4⟩, ⟨28768,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26945,.truncation 3⟩, ⟨27109,.neighbor⟩, ⟨30616,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25222,.truncation 4⟩, ⟨28768,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26945,.truncation 3⟩, ⟨27109,.neighbor⟩, ⟨30616,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25217,.truncation 4⟩, ⟨28768,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26945,.truncation 3⟩, ⟨27109,.neighbor⟩, ⟨30616,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage249

namespace Stage250

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25117,.truncation 4⟩, ⟨28956,.truncation 2⟩, ⟨32088,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27106,.truncation 3⟩, ⟨30806,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25089,.truncation 4⟩, ⟨28766,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32888,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26945,.truncation 3⟩, ⟨27106,.neighbor⟩, ⟨30615,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25064,.truncation 4⟩, ⟨28766,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33688,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26945,.truncation 3⟩, ⟨27106,.neighbor⟩, ⟨30615,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25055,.truncation 4⟩, ⟨28766,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26945,.truncation 3⟩, ⟨27106,.neighbor⟩, ⟨30615,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage250

private def plans : List Plan := [⟨Stage249.overrides,Stage249.pieces⟩, ⟨Stage250.overrides,Stage250.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 250 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1849 (ordinaryHeadBands% 1849,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 248 Rebate800OrdinaryScanReads246To248.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 248<headSlot k) (high : headSlot k≤250) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 249 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 250 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 249=1849 by decide +kernel] at lower
  rw [show firstHeadScore 250=1850 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1849≤k := lower.trans starts
  have beforeEnd : k<1858 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 248 250
    Rebate800OrdinaryScanReads246To248.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads248To250

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads250To252

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage251

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25225,.truncation 4⟩, ⟨28954,.truncation 2⟩, ⟨32087,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27103,.truncation 3⟩, ⟨30805,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25219,.truncation 4⟩, ⟨28763,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32887,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26945,.truncation 3⟩, ⟨27103,.neighbor⟩, ⟨30613,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25213,.truncation 4⟩, ⟨28763,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33687,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26945,.truncation 3⟩, ⟨27103,.neighbor⟩, ⟨30613,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25207,.truncation 4⟩, ⟨28763,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26945,.truncation 3⟩, ⟨27103,.neighbor⟩, ⟨30613,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage251

namespace Stage252

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25200,.truncation 4⟩, ⟨28952,.truncation 2⟩, ⟨32086,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27100,.truncation 3⟩, ⟨30804,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25189,.truncation 4⟩, ⟨28760,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32886,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26945,.truncation 3⟩, ⟨27100,.neighbor⟩, ⟨30611,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25179,.truncation 4⟩, ⟨28760,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33686,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26945,.truncation 3⟩, ⟨27100,.neighbor⟩, ⟨30611,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25168,.truncation 4⟩, ⟨28760,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26940,.truncation 3⟩, ⟨26941,.neighbor⟩, ⟨26942,.truncation 3⟩, ⟨27100,.neighbor⟩, ⟨30611,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage252

private def plans : List Plan := [⟨Stage251.overrides,Stage251.pieces⟩, ⟨Stage252.overrides,Stage252.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 252 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1851 (ordinaryHeadBands% 1851,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 250 Rebate800OrdinaryScanReads248To250.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 250<headSlot k) (high : headSlot k≤252) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 251 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 252 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 251=1851 by decide +kernel] at lower
  rw [show firstHeadScore 252=1852 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1851≤k := lower.trans starts
  have beforeEnd : k<1860 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 250 252
    Rebate800OrdinaryScanReads248To250.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads250To252

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads252To254

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage253

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25227,.truncation 4⟩, ⟨28950,.truncation 2⟩, ⟨32085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27097,.truncation 3⟩, ⟨30802,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25223,.truncation 4⟩, ⟨28757,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26936,.truncation 3⟩, ⟨27097,.neighbor⟩, ⟨30609,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25219,.truncation 4⟩, ⟨28757,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33685,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26936,.truncation 3⟩, ⟨27097,.neighbor⟩, ⟨30609,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25215,.truncation 4⟩, ⟨28757,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26936,.truncation 3⟩, ⟨27097,.neighbor⟩, ⟨30609,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage253

namespace Stage254

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25171,.truncation 4⟩, ⟨28948,.truncation 2⟩, ⟨32084,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27094,.truncation 3⟩, ⟨30801,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25156,.truncation 4⟩, ⟨28754,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32884,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26936,.truncation 3⟩, ⟨27094,.neighbor⟩, ⟨30607,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25142,.truncation 4⟩, ⟨28754,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33684,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26936,.truncation 3⟩, ⟨27094,.neighbor⟩, ⟨30607,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25128,.truncation 4⟩, ⟨28754,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26933,.truncation 3⟩, ⟨27094,.neighbor⟩, ⟨30607,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage254

private def plans : List Plan := [⟨Stage253.overrides,Stage253.pieces⟩, ⟨Stage254.overrides,Stage254.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 254 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1853 (ordinaryHeadBands% 1853,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 252 Rebate800OrdinaryScanReads250To252.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 252<headSlot k) (high : headSlot k≤254) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 253 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 254 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 253=1853 by decide +kernel] at lower
  rw [show firstHeadScore 254=1854 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1853≤k := lower.trans starts
  have beforeEnd : k<1862 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 252 254
    Rebate800OrdinaryScanReads250To252.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads252To254

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads254To256

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage255

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25218,.truncation 4⟩, ⟨28945,.truncation 2⟩, ⟨32083,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27090,.truncation 3⟩, ⟨30800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25214,.truncation 4⟩, ⟨28751,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32883,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26929,.truncation 3⟩, ⟨27090,.neighbor⟩, ⟨30605,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25210,.truncation 4⟩, ⟨28751,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33683,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26929,.truncation 3⟩, ⟨27090,.neighbor⟩, ⟨30605,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25206,.truncation 4⟩, ⟨28751,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26928,.truncation 3⟩, ⟨27090,.neighbor⟩, ⟨30605,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage255

namespace Stage256

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25202,.truncation 4⟩, ⟨28943,.truncation 2⟩, ⟨32082,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27087,.truncation 3⟩, ⟨30799,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25195,.truncation 4⟩, ⟨28748,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32882,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26924,.truncation 3⟩, ⟨26925,.neighbor⟩, ⟨26926,.truncation 3⟩, ⟨27087,.neighbor⟩, ⟨30603,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25189,.truncation 4⟩, ⟨28748,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33682,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26924,.truncation 3⟩, ⟨26925,.neighbor⟩, ⟨26926,.truncation 3⟩, ⟨27087,.neighbor⟩, ⟨30603,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25182,.truncation 4⟩, ⟨28748,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26924,.truncation 3⟩, ⟨27087,.neighbor⟩, ⟨30603,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage256

private def plans : List Plan := [⟨Stage255.overrides,Stage255.pieces⟩, ⟨Stage256.overrides,Stage256.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 256 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1855 (ordinaryHeadBands% 1855,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 254 Rebate800OrdinaryScanReads252To254.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 254<headSlot k) (high : headSlot k≤256) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 255 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 256 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 255=1855 by decide +kernel] at lower
  rw [show firstHeadScore 256=1856 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1855≤k := lower.trans starts
  have beforeEnd : k<1864 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 254 256
    Rebate800OrdinaryScanReads252To254.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads254To256

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads256To258

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage257

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25188,.truncation 4⟩, ⟨28941,.truncation 2⟩, ⟨32081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27084,.truncation 3⟩, ⟨30798,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25179,.truncation 4⟩, ⟨28745,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26924,.truncation 3⟩, ⟨27084,.neighbor⟩, ⟨30601,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25171,.truncation 4⟩, ⟨28745,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26924,.truncation 3⟩, ⟨27084,.neighbor⟩, ⟨30601,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25162,.truncation 4⟩, ⟨28745,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26924,.truncation 3⟩, ⟨27084,.neighbor⟩, ⟨30601,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage257

namespace Stage258

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25169,.truncation 4⟩, ⟨28939,.truncation 2⟩, ⟨32080,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27081,.truncation 3⟩, ⟨30797,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25158,.truncation 4⟩, ⟨28742,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32880,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26924,.truncation 3⟩, ⟨27081,.neighbor⟩, ⟨30599,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25146,.truncation 4⟩, ⟨28742,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33680,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26924,.truncation 3⟩, ⟨27081,.neighbor⟩, ⟨30599,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25135,.truncation 4⟩, ⟨28742,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26920,.truncation 3⟩, ⟨27081,.neighbor⟩, ⟨30599,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage258

private def plans : List Plan := [⟨Stage257.overrides,Stage257.pieces⟩, ⟨Stage258.overrides,Stage258.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 258 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1857 (ordinaryHeadBands% 1857,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 256 Rebate800OrdinaryScanReads254To256.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 256<headSlot k) (high : headSlot k≤258) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 257 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 258 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 257=1857 by decide +kernel] at lower
  rw [show firstHeadScore 258=1858 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1857≤k := lower.trans starts
  have beforeEnd : k<1866 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 256 258
    Rebate800OrdinaryScanReads254To256.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads256To258

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads258To260

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage259

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25144,.truncation 4⟩, ⟨28937,.truncation 2⟩, ⟨32079,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27078,.truncation 3⟩, ⟨30796,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25128,.truncation 4⟩, ⟨28740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32879,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26920,.truncation 3⟩, ⟨27078,.neighbor⟩, ⟨30598,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25113,.truncation 4⟩, ⟨28740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33679,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26920,.truncation 3⟩, ⟨27078,.neighbor⟩, ⟨30598,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25098,.truncation 4⟩, ⟨28740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26920,.truncation 3⟩, ⟨27078,.neighbor⟩, ⟨30598,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage259

namespace Stage260

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25202,.truncation 4⟩, ⟨28935,.truncation 2⟩, ⟨32078,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27075,.truncation 3⟩, ⟨30794,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25199,.truncation 4⟩, ⟨28737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32878,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26910,.truncation 3⟩, ⟨27075,.neighbor⟩, ⟨30595,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25196,.truncation 4⟩, ⟨28737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33678,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26910,.truncation 3⟩, ⟨27075,.neighbor⟩, ⟨30595,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25193,.truncation 4⟩, ⟨28737,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26906,.truncation 3⟩, ⟨26907,.neighbor⟩, ⟨26909,.truncation 3⟩, ⟨27075,.neighbor⟩, ⟨30595,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage260

private def plans : List Plan := [⟨Stage259.overrides,Stage259.pieces⟩, ⟨Stage260.overrides,Stage260.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 260 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1859 (ordinaryHeadBands% 1859,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 258 Rebate800OrdinaryScanReads256To258.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 258<headSlot k) (high : headSlot k≤260) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 259 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 260 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 259=1859 by decide +kernel] at lower
  rw [show firstHeadScore 260=1860 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1859≤k := lower.trans starts
  have beforeEnd : k<1868 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 258 260
    Rebate800OrdinaryScanReads256To258.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads258To260

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads260To262

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage261

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25168,.truncation 4⟩, ⟨28932,.truncation 2⟩, ⟨32077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27071,.truncation 3⟩, ⟨30793,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25159,.truncation 4⟩, ⟨28734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26906,.truncation 3⟩, ⟨26908,.neighbor⟩, ⟨26909,.truncation 3⟩, ⟨27071,.neighbor⟩, ⟨30594,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25150,.truncation 4⟩, ⟨28734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33677,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26906,.truncation 3⟩, ⟨26908,.neighbor⟩, ⟨26909,.truncation 3⟩, ⟨27071,.neighbor⟩, ⟨30594,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25141,.truncation 4⟩, ⟨28734,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26905,.truncation 3⟩, ⟨27071,.neighbor⟩, ⟨30594,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage261

namespace Stage262

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25190,.truncation 4⟩, ⟨28930,.truncation 2⟩, ⟨32076,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27068,.truncation 3⟩, ⟨30792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25186,.truncation 4⟩, ⟨28730,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32876,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨26901,.truncation 3⟩, ⟨26904,.neighbor⟩, ⟨26905,.truncation 3⟩, ⟨27068,.neighbor⟩, ⟨30591,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25183,.truncation 4⟩, ⟨28730,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33676,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨26901,.truncation 3⟩, ⟨26904,.neighbor⟩, ⟨26905,.truncation 3⟩, ⟨27068,.neighbor⟩, ⟨30591,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25179,.truncation 4⟩, ⟨28730,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨26898,.truncation 3⟩, ⟨27068,.neighbor⟩, ⟨30591,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage262

private def plans : List Plan := [⟨Stage261.overrides,Stage261.pieces⟩, ⟨Stage262.overrides,Stage262.pieces⟩]

def packed := Rebate800OrdinaryBoundary262.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1861 (ordinaryHeadBands% 1861,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 260 Rebate800OrdinaryScanReads258To260.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 260<headSlot k) (high : headSlot k≤262) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 261 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 262 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 261=1861 by decide +kernel] at lower
  rw [show firstHeadScore 262=1862 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1861≤k := lower.trans starts
  have beforeEnd : k<1870 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 260 262
    Rebate800OrdinaryScanReads258To260.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads260To262

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch230To262

theorem certified : Rebate800StageReads.CertifiedBlock 25000 230 262 Rebate800OrdinaryBoundary230.packed Rebate800OrdinaryBoundary262.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads230To232.block).append Rebate800OrdinaryScanReads232To234.block).append Rebate800OrdinaryScanReads234To236.block).append Rebate800OrdinaryScanReads236To238.block).append Rebate800OrdinaryScanReads238To240.block).append Rebate800OrdinaryScanReads240To242.block).append Rebate800OrdinaryScanReads242To244.block).append Rebate800OrdinaryScanReads244To246.block).append Rebate800OrdinaryScanReads246To248.block).append Rebate800OrdinaryScanReads248To250.block).append Rebate800OrdinaryScanReads250To252.block).append Rebate800OrdinaryScanReads252To254.block).append Rebate800OrdinaryScanReads254To256.block).append Rebate800OrdinaryScanReads256To258.block).append Rebate800OrdinaryScanReads258To260.block).append Rebate800OrdinaryScanReads260To262.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch230To262
