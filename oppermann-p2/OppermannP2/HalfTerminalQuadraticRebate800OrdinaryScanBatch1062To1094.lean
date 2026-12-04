import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1062
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1094

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1062To1064

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1063

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21710,.truncation 4⟩, ⟨27103,.truncation 2⟩, ⟨31275,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24440,.truncation 3⟩, ⟨29412,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21696,.truncation 4⟩, ⟨26361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32075,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24194,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨24196,.truncation 3⟩, ⟨24197,.neighbor⟩, ⟨24198,.truncation 3⟩, ⟨24199,.neighbor⟩, ⟨24201,.truncation 3⟩, ⟨24440,.neighbor⟩, ⟨29023,.truncation 1⟩, ⟨29412,.neighbor⟩, ⟨29766,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21683,.truncation 4⟩, ⟨26361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32875,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24194,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨24196,.truncation 3⟩, ⟨24440,.neighbor⟩, ⟨29023,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21670,.truncation 4⟩, ⟨26361,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33675,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24143,.truncation 3⟩, ⟨24145,.neighbor⟩, ⟨24146,.truncation 3⟩, ⟨24440,.neighbor⟩, ⟨29023,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1063

namespace Stage1064

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21686,.truncation 4⟩, ⟨27101,.truncation 2⟩, ⟨31274,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24437,.truncation 3⟩, ⟨29410,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21669,.truncation 4⟩, ⟨26358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32074,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24194,.truncation 3⟩, ⟨24195,.neighbor⟩, ⟨24196,.truncation 3⟩, ⟨24200,.neighbor⟩, ⟨24201,.truncation 3⟩, ⟨24437,.neighbor⟩, ⟨29021,.truncation 1⟩, ⟨29410,.neighbor⟩, ⟨29764,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21652,.truncation 4⟩, ⟨26358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32874,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24190,.truncation 3⟩, ⟨24437,.neighbor⟩, ⟨29021,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21635,.truncation 4⟩, ⟨26358,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33674,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24437,.neighbor⟩, ⟨29021,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1064

private def plans : List Plan := [⟨Stage1063.overrides,Stage1063.pieces⟩, ⟨Stage1064.overrides,Stage1064.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1064 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2663 (ordinaryHeadBands% 2663,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1062 Rebate800OrdinaryBoundary1062.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1062<headSlot k) (high : headSlot k≤1064) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1063 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1064 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1063=2663 by decide +kernel] at lower
  rw [show firstHeadScore 1064=2664 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2663≤k := lower.trans starts
  have beforeEnd : k<2672 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1062 1064
    Rebate800OrdinaryBoundary1062.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1062To1064

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1064To1066

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1065

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21695,.truncation 4⟩, ⟨27099,.truncation 2⟩, ⟨31273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24434,.truncation 3⟩, ⟨29408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21680,.truncation 4⟩, ⟨26355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24190,.truncation 3⟩, ⟨24434,.neighbor⟩, ⟨29019,.truncation 1⟩, ⟨29408,.neighbor⟩, ⟨29763,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21666,.truncation 4⟩, ⟨26355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24186,.truncation 3⟩, ⟨24187,.neighbor⟩, ⟨24189,.truncation 3⟩, ⟨24434,.neighbor⟩, ⟨29019,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21652,.truncation 4⟩, ⟨26355,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24139,.truncation 3⟩, ⟨24434,.neighbor⟩, ⟨29019,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1065

namespace Stage1066

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21694,.truncation 4⟩, ⟨27096,.truncation 2⟩, ⟨31272,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24431,.truncation 3⟩, ⟨29406,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21680,.truncation 4⟩, ⟨26352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32072,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24186,.truncation 3⟩, ⟨24187,.neighbor⟩, ⟨24189,.truncation 3⟩, ⟨24431,.neighbor⟩, ⟨29017,.truncation 1⟩, ⟨29406,.neighbor⟩, ⟨29762,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21666,.truncation 4⟩, ⟨26352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32872,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24186,.truncation 3⟩, ⟨24431,.neighbor⟩, ⟨29017,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21653,.truncation 4⟩, ⟨26352,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33672,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24134,.truncation 3⟩, ⟨24136,.neighbor⟩, ⟨24137,.truncation 3⟩, ⟨24431,.neighbor⟩, ⟨29017,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1066

private def plans : List Plan := [⟨Stage1065.overrides,Stage1065.pieces⟩, ⟨Stage1066.overrides,Stage1066.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1066 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2665 (ordinaryHeadBands% 2665,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1064 Rebate800OrdinaryScanReads1062To1064.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1064<headSlot k) (high : headSlot k≤1066) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1065 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1066 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1065=2665 by decide +kernel] at lower
  rw [show firstHeadScore 1066=2666 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2665≤k := lower.trans starts
  have beforeEnd : k<2674 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1064 1066
    Rebate800OrdinaryScanReads1062To1064.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1064To1066

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1066To1068

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1067

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21689,.truncation 4⟩, ⟨27094,.truncation 2⟩, ⟨31271,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24427,.truncation 3⟩, ⟨29404,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21675,.truncation 4⟩, ⟨26349,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32071,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24186,.truncation 3⟩, ⟨24427,.neighbor⟩, ⟨29015,.truncation 1⟩, ⟨29404,.neighbor⟩, ⟨29760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21661,.truncation 4⟩, ⟨26349,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32871,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24176,.truncation 3⟩, ⟨24177,.neighbor⟩, ⟨24182,.truncation 3⟩, ⟨24183,.neighbor⟩, ⟨24184,.truncation 3⟩, ⟨24427,.neighbor⟩, ⟨29015,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21647,.truncation 4⟩, ⟨26349,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33671,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24130,.truncation 3⟩, ⟨24131,.neighbor⟩, ⟨24132,.truncation 3⟩, ⟨24427,.neighbor⟩, ⟨29015,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1067

namespace Stage1068

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21680,.truncation 4⟩, ⟨27092,.truncation 2⟩, ⟨31270,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24424,.truncation 3⟩, ⟨29402,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21665,.truncation 4⟩, ⟨26346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32070,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24176,.truncation 3⟩, ⟨24177,.neighbor⟩, ⟨24182,.truncation 3⟩, ⟨24183,.neighbor⟩, ⟨24184,.truncation 3⟩, ⟨24424,.neighbor⟩, ⟨29013,.truncation 1⟩, ⟨29402,.neighbor⟩, ⟨29759,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21650,.truncation 4⟩, ⟨26346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32870,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24175,.truncation 3⟩, ⟨24177,.neighbor⟩, ⟨24180,.truncation 3⟩, ⟨24181,.neighbor⟩, ⟨24182,.truncation 3⟩, ⟨24424,.neighbor⟩, ⟨29013,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21636,.truncation 4⟩, ⟨26346,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33670,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24127,.truncation 3⟩, ⟨24131,.neighbor⟩, ⟨24132,.truncation 3⟩, ⟨24424,.neighbor⟩, ⟨29013,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1068

private def plans : List Plan := [⟨Stage1067.overrides,Stage1067.pieces⟩, ⟨Stage1068.overrides,Stage1068.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1068 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2667 (ordinaryHeadBands% 2667,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1066 Rebate800OrdinaryScanReads1064To1066.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1066<headSlot k) (high : headSlot k≤1068) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1067 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1068 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1067=2667 by decide +kernel] at lower
  rw [show firstHeadScore 1068=2668 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2667≤k := lower.trans starts
  have beforeEnd : k<2676 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1066 1068
    Rebate800OrdinaryScanReads1064To1066.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1066To1068

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1068To1070

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1069

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21675,.truncation 4⟩, ⟨27089,.truncation 2⟩, ⟨31269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24421,.truncation 3⟩, ⟨29400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21661,.truncation 4⟩, ⟨26343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24175,.truncation 3⟩, ⟨24177,.neighbor⟩, ⟨24182,.truncation 3⟩, ⟨24183,.neighbor⟩, ⟨24184,.truncation 3⟩, ⟨24421,.neighbor⟩, ⟨29011,.truncation 1⟩, ⟨29400,.neighbor⟩, ⟨29758,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21646,.truncation 4⟩, ⟨26343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24175,.truncation 3⟩, ⟨24179,.neighbor⟩, ⟨24180,.truncation 3⟩, ⟨24421,.neighbor⟩, ⟨29011,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21631,.truncation 4⟩, ⟨26343,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33669,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24126,.truncation 3⟩, ⟨24421,.neighbor⟩, ⟨29011,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1069

namespace Stage1070

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21667,.truncation 4⟩, ⟨27087,.truncation 2⟩, ⟨31268,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24417,.truncation 3⟩, ⟨29398,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21652,.truncation 4⟩, ⟨26340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32068,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24175,.truncation 3⟩, ⟨24179,.neighbor⟩, ⟨24180,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨29009,.truncation 1⟩, ⟨29398,.neighbor⟩, ⟨29757,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21636,.truncation 4⟩, ⟨26340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32868,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24164,.truncation 3⟩, ⟨24165,.neighbor⟩, ⟨24168,.truncation 3⟩, ⟨24169,.neighbor⟩, ⟨24170,.truncation 3⟩, ⟨24172,.neighbor⟩, ⟨24174,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨29009,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21620,.truncation 4⟩, ⟨26340,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33668,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24119,.truncation 3⟩, ⟨24120,.neighbor⟩, ⟨24121,.truncation 3⟩, ⟨24123,.neighbor⟩, ⟨24126,.truncation 3⟩, ⟨24417,.neighbor⟩, ⟨29009,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1070

private def plans : List Plan := [⟨Stage1069.overrides,Stage1069.pieces⟩, ⟨Stage1070.overrides,Stage1070.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1070 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2669 (ordinaryHeadBands% 2669,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1068 Rebate800OrdinaryScanReads1066To1068.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1068<headSlot k) (high : headSlot k≤1070) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1069 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1070 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1069=2669 by decide +kernel] at lower
  rw [show firstHeadScore 1070=2670 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2669≤k := lower.trans starts
  have beforeEnd : k<2678 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1068 1070
    Rebate800OrdinaryScanReads1066To1068.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1068To1070

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1070To1072

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1071

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21669,.truncation 4⟩, ⟨27085,.truncation 2⟩, ⟨31267,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24414,.truncation 3⟩, ⟨29396,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21654,.truncation 4⟩, ⟨26337,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32067,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24164,.truncation 3⟩, ⟨24165,.neighbor⟩, ⟨24168,.truncation 3⟩, ⟨24169,.neighbor⟩, ⟨24170,.truncation 3⟩, ⟨24172,.neighbor⟩, ⟨24175,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨29007,.truncation 1⟩, ⟨29396,.neighbor⟩, ⟨29755,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21640,.truncation 4⟩, ⟨26337,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32867,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24164,.truncation 3⟩, ⟨24165,.neighbor⟩, ⟨24167,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨29007,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21626,.truncation 4⟩, ⟨26337,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33667,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24119,.truncation 3⟩, ⟨24120,.neighbor⟩, ⟨24121,.truncation 3⟩, ⟨24124,.neighbor⟩, ⟨24125,.truncation 3⟩, ⟨24414,.neighbor⟩, ⟨29007,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1071

namespace Stage1072

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21660,.truncation 4⟩, ⟨27083,.truncation 2⟩, ⟨31266,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24411,.truncation 3⟩, ⟨29394,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21645,.truncation 4⟩, ⟨26334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32066,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24164,.truncation 3⟩, ⟨24165,.neighbor⟩, ⟨24167,.truncation 3⟩, ⟨24411,.neighbor⟩, ⟨29005,.truncation 1⟩, ⟨29394,.neighbor⟩, ⟨29754,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21630,.truncation 4⟩, ⟨26334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32866,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24164,.truncation 3⟩, ⟨24411,.neighbor⟩, ⟨29005,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21615,.truncation 4⟩, ⟨26334,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33666,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24114,.truncation 3⟩, ⟨24115,.neighbor⟩, ⟨24119,.truncation 3⟩, ⟨24411,.neighbor⟩, ⟨29005,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1072

private def plans : List Plan := [⟨Stage1071.overrides,Stage1071.pieces⟩, ⟨Stage1072.overrides,Stage1072.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1072 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2671 (ordinaryHeadBands% 2671,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1070 Rebate800OrdinaryScanReads1068To1070.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1070<headSlot k) (high : headSlot k≤1072) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1071 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1072 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1071=2671 by decide +kernel] at lower
  rw [show firstHeadScore 1072=2672 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2671≤k := lower.trans starts
  have beforeEnd : k<2680 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1070 1072
    Rebate800OrdinaryScanReads1068To1070.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1070To1072

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1072To1074

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1073

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21662,.truncation 4⟩, ⟨27080,.truncation 2⟩, ⟨31265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24407,.truncation 3⟩, ⟨29392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21648,.truncation 4⟩, ⟨26331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24164,.truncation 3⟩, ⟨24407,.neighbor⟩, ⟨29003,.truncation 1⟩, ⟨29392,.neighbor⟩, ⟨29753,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21634,.truncation 4⟩, ⟨26331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24161,.truncation 3⟩, ⟨24407,.neighbor⟩, ⟨29003,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21620,.truncation 4⟩, ⟨26331,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24111,.truncation 3⟩, ⟨24113,.neighbor⟩, ⟨24114,.truncation 3⟩, ⟨24115,.neighbor⟩, ⟨24116,.truncation 3⟩, ⟨24407,.neighbor⟩, ⟨29003,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1073

namespace Stage1074

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21654,.truncation 4⟩, ⟨27078,.truncation 2⟩, ⟨31264,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24404,.truncation 3⟩, ⟨29390,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21639,.truncation 4⟩, ⟨26328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32064,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24161,.truncation 3⟩, ⟨24404,.neighbor⟩, ⟨29001,.truncation 1⟩, ⟨29390,.neighbor⟩, ⟨29751,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21624,.truncation 4⟩, ⟨26328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32864,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24157,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24160,.truncation 3⟩, ⟨24404,.neighbor⟩, ⟨29001,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21610,.truncation 4⟩, ⟨26328,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33664,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24110,.truncation 3⟩, ⟨24113,.neighbor⟩, ⟨24114,.truncation 3⟩, ⟨24404,.neighbor⟩, ⟨29001,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1074

private def plans : List Plan := [⟨Stage1073.overrides,Stage1073.pieces⟩, ⟨Stage1074.overrides,Stage1074.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1074 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2673 (ordinaryHeadBands% 2673,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1072 Rebate800OrdinaryScanReads1070To1072.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1072<headSlot k) (high : headSlot k≤1074) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1073 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1074 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1073=2673 by decide +kernel] at lower
  rw [show firstHeadScore 1074=2674 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2673≤k := lower.trans starts
  have beforeEnd : k<2682 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1072 1074
    Rebate800OrdinaryScanReads1070To1072.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1072To1074

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1074To1076

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1075

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21649,.truncation 4⟩, ⟨27076,.truncation 2⟩, ⟨31263,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24401,.truncation 3⟩, ⟨29388,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21635,.truncation 4⟩, ⟨26325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32063,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24157,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24161,.truncation 3⟩, ⟨24401,.neighbor⟩, ⟨28999,.truncation 1⟩, ⟨29388,.neighbor⟩, ⟨29750,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21620,.truncation 4⟩, ⟨26325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32863,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24155,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24160,.truncation 3⟩, ⟨24401,.neighbor⟩, ⟨28999,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21605,.truncation 4⟩, ⟨26325,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33663,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24106,.truncation 3⟩, ⟨24107,.neighbor⟩, ⟨24108,.truncation 3⟩, ⟨24401,.neighbor⟩, ⟨28999,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1075

namespace Stage1076

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21639,.truncation 4⟩, ⟨27073,.truncation 2⟩, ⟨31262,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24398,.truncation 3⟩, ⟨29386,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21623,.truncation 4⟩, ⟨26322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32062,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24149,.truncation 3⟩, ⟨24150,.neighbor⟩, ⟨24157,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24160,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨28997,.truncation 1⟩, ⟨29386,.neighbor⟩, ⟨29749,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21607,.truncation 4⟩, ⟨26322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32862,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24154,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨28997,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21591,.truncation 4⟩, ⟨26322,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33662,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24103,.truncation 3⟩, ⟨24104,.neighbor⟩, ⟨24106,.truncation 3⟩, ⟨24398,.neighbor⟩, ⟨28997,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1076

private def plans : List Plan := [⟨Stage1075.overrides,Stage1075.pieces⟩, ⟨Stage1076.overrides,Stage1076.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1076 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2675 (ordinaryHeadBands% 2675,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1074 Rebate800OrdinaryScanReads1072To1074.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1074<headSlot k) (high : headSlot k≤1076) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1075 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1076 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1075=2675 by decide +kernel] at lower
  rw [show firstHeadScore 1076=2676 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2675≤k := lower.trans starts
  have beforeEnd : k<2684 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1074 1076
    Rebate800OrdinaryScanReads1072To1074.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1074To1076

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1076To1078

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1077

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21627,.truncation 4⟩, ⟨27071,.truncation 2⟩, ⟨31261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24394,.truncation 3⟩, ⟨29384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21610,.truncation 4⟩, ⟨26319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24155,.truncation 3⟩, ⟨24159,.neighbor⟩, ⟨24160,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨28995,.truncation 1⟩, ⟨29384,.neighbor⟩, ⟨29748,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21592,.truncation 4⟩, ⟨26319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24152,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨28995,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21574,.truncation 4⟩, ⟨26319,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33661,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24099,.truncation 3⟩, ⟨24100,.neighbor⟩, ⟨24103,.truncation 3⟩, ⟨24104,.neighbor⟩, ⟨24105,.truncation 3⟩, ⟨24394,.neighbor⟩, ⟨28995,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1077

namespace Stage1078

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21638,.truncation 4⟩, ⟨27069,.truncation 2⟩, ⟨31260,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24391,.truncation 3⟩, ⟨29382,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21624,.truncation 4⟩, ⟨26316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32060,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24149,.truncation 3⟩, ⟨24151,.neighbor⟩, ⟨24152,.truncation 3⟩, ⟨24391,.neighbor⟩, ⟨28993,.truncation 1⟩, ⟨29382,.neighbor⟩, ⟨29746,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21610,.truncation 4⟩, ⟨26316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32860,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24147,.truncation 3⟩, ⟨24391,.neighbor⟩, ⟨28993,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21595,.truncation 4⟩, ⟨26316,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33660,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24099,.truncation 3⟩, ⟨24100,.neighbor⟩, ⟨24101,.truncation 3⟩, ⟨24391,.neighbor⟩, ⟨28993,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1078

private def plans : List Plan := [⟨Stage1077.overrides,Stage1077.pieces⟩, ⟨Stage1078.overrides,Stage1078.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1078 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2677 (ordinaryHeadBands% 2677,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1076 Rebate800OrdinaryScanReads1074To1076.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1076<headSlot k) (high : headSlot k≤1078) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1077 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1078 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1077=2677 by decide +kernel] at lower
  rw [show firstHeadScore 1078=2678 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2677≤k := lower.trans starts
  have beforeEnd : k<2686 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1076 1078
    Rebate800OrdinaryScanReads1074To1076.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1076To1078

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1078To1080

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1079

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21635,.truncation 4⟩, ⟨27067,.truncation 2⟩, ⟨31259,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24388,.truncation 3⟩, ⟨29380,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21621,.truncation 4⟩, ⟨26313,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32059,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24147,.truncation 3⟩, ⟨24388,.neighbor⟩, ⟨28991,.truncation 1⟩, ⟨29380,.neighbor⟩, ⟨29745,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21607,.truncation 4⟩, ⟨26313,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32859,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24146,.truncation 3⟩, ⟨24388,.neighbor⟩, ⟨28991,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21592,.truncation 4⟩, ⟨26313,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33659,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24096,.truncation 3⟩, ⟨24097,.neighbor⟩, ⟨24098,.truncation 3⟩, ⟨24388,.neighbor⟩, ⟨28991,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1079

namespace Stage1080

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21631,.truncation 4⟩, ⟨27064,.truncation 2⟩, ⟨31258,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24384,.truncation 3⟩, ⟨29378,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21616,.truncation 4⟩, ⟨26310,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32058,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24142,.neighbor⟩, ⟨24146,.truncation 3⟩, ⟨24384,.neighbor⟩, ⟨28989,.truncation 1⟩, ⟨29378,.neighbor⟩, ⟨29744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21602,.truncation 4⟩, ⟨26310,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32858,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24384,.neighbor⟩, ⟨28989,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21588,.truncation 4⟩, ⟨26310,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33658,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24090,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨24093,.truncation 3⟩, ⟨24095,.neighbor⟩, ⟨24096,.truncation 3⟩, ⟨24384,.neighbor⟩, ⟨28989,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1080

private def plans : List Plan := [⟨Stage1079.overrides,Stage1079.pieces⟩, ⟨Stage1080.overrides,Stage1080.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1080 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2679 (ordinaryHeadBands% 2679,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1078 Rebate800OrdinaryScanReads1076To1078.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1078<headSlot k) (high : headSlot k≤1080) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1079 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1080 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1079=2679 by decide +kernel] at lower
  rw [show firstHeadScore 1080=2680 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2679≤k := lower.trans starts
  have beforeEnd : k<2688 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1078 1080
    Rebate800OrdinaryScanReads1076To1078.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1078To1080

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1080To1082

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1081

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21625,.truncation 4⟩, ⟨27062,.truncation 2⟩, ⟨31257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24381,.truncation 3⟩, ⟨29376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21611,.truncation 4⟩, ⟨26307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24141,.truncation 3⟩, ⟨24381,.neighbor⟩, ⟨28987,.truncation 1⟩, ⟨29376,.neighbor⟩, ⟨29742,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21597,.truncation 4⟩, ⟨26307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24140,.truncation 3⟩, ⟨24381,.neighbor⟩, ⟨28987,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21582,.truncation 4⟩, ⟨26307,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24086,.truncation 3⟩, ⟨24092,.neighbor⟩, ⟨24093,.truncation 3⟩, ⟨24095,.neighbor⟩, ⟨24096,.truncation 3⟩, ⟨24381,.neighbor⟩, ⟨28987,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1081

namespace Stage1082

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21617,.truncation 4⟩, ⟨27060,.truncation 2⟩, ⟨31256,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24378,.truncation 3⟩, ⟨29374,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21602,.truncation 4⟩, ⟨26304,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32056,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24137,.truncation 3⟩, ⟨24138,.neighbor⟩, ⟨24140,.truncation 3⟩, ⟨24378,.neighbor⟩, ⟨28985,.truncation 1⟩, ⟨29374,.neighbor⟩, ⟨29741,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21587,.truncation 4⟩, ⟨26304,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32856,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24135,.truncation 3⟩, ⟨24136,.neighbor⟩, ⟨24137,.truncation 3⟩, ⟨24378,.neighbor⟩, ⟨28985,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21572,.truncation 4⟩, ⟨26304,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33656,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24084,.truncation 3⟩, ⟨24085,.neighbor⟩, ⟨24086,.truncation 3⟩, ⟨24378,.neighbor⟩, ⟨28985,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1082

private def plans : List Plan := [⟨Stage1081.overrides,Stage1081.pieces⟩, ⟨Stage1082.overrides,Stage1082.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1082 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2681 (ordinaryHeadBands% 2681,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1080 Rebate800OrdinaryScanReads1078To1080.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1080<headSlot k) (high : headSlot k≤1082) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1081 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1082 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1081=2681 by decide +kernel] at lower
  rw [show firstHeadScore 1082=2682 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2681≤k := lower.trans starts
  have beforeEnd : k<2690 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1080 1082
    Rebate800OrdinaryScanReads1078To1080.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1080To1082

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1082To1084

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1083

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21613,.truncation 4⟩, ⟨27057,.truncation 2⟩, ⟨31255,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24374,.truncation 3⟩, ⟨29372,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21597,.truncation 4⟩, ⟨26301,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32055,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24137,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨28983,.truncation 1⟩, ⟨29372,.neighbor⟩, ⟨29740,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21583,.truncation 4⟩, ⟨26301,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32855,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24134,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨28983,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21567,.truncation 4⟩, ⟨26301,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33655,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24084,.truncation 3⟩, ⟨24374,.neighbor⟩, ⟨28983,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1083

namespace Stage1084

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21604,.truncation 4⟩, ⟨27055,.truncation 2⟩, ⟨31254,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24371,.truncation 3⟩, ⟨29370,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21588,.truncation 4⟩, ⟨26298,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32054,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24134,.truncation 3⟩, ⟨24136,.neighbor⟩, ⟨24137,.truncation 3⟩, ⟨24371,.neighbor⟩, ⟨28981,.truncation 1⟩, ⟨29370,.neighbor⟩, ⟨29738,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21572,.truncation 4⟩, ⟨26298,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32854,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24129,.truncation 3⟩, ⟨24131,.neighbor⟩, ⟨24132,.truncation 3⟩, ⟨24371,.neighbor⟩, ⟨28981,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21556,.truncation 4⟩, ⟨26298,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33654,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24081,.truncation 3⟩, ⟨24371,.neighbor⟩, ⟨28981,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1084

private def plans : List Plan := [⟨Stage1083.overrides,Stage1083.pieces⟩, ⟨Stage1084.overrides,Stage1084.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1084 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2683 (ordinaryHeadBands% 2683,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1082 Rebate800OrdinaryScanReads1080To1082.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1082<headSlot k) (high : headSlot k≤1084) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1083 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1084 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1083=2683 by decide +kernel] at lower
  rw [show firstHeadScore 1084=2684 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2683≤k := lower.trans starts
  have beforeEnd : k<2692 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1082 1084
    Rebate800OrdinaryScanReads1080To1082.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1082To1084

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1084To1086

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1085

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21603,.truncation 4⟩, ⟨27053,.truncation 2⟩, ⟨31253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24368,.truncation 3⟩, ⟨29368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21588,.truncation 4⟩, ⟨26295,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24132,.truncation 3⟩, ⟨24368,.neighbor⟩, ⟨28979,.truncation 1⟩, ⟨29368,.neighbor⟩, ⟨29737,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21573,.truncation 4⟩, ⟨26295,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24127,.truncation 3⟩, ⟨24131,.neighbor⟩, ⟨24132,.truncation 3⟩, ⟨24368,.neighbor⟩, ⟨28979,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21557,.truncation 4⟩, ⟨26295,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33653,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24078,.truncation 3⟩, ⟨24079,.neighbor⟩, ⟨24080,.truncation 3⟩, ⟨24368,.neighbor⟩, ⟨28979,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1085

namespace Stage1086

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21602,.truncation 4⟩, ⟨27050,.truncation 2⟩, ⟨31252,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24364,.truncation 3⟩, ⟨29366,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21587,.truncation 4⟩, ⟨26292,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32052,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24127,.truncation 3⟩, ⟨24131,.neighbor⟩, ⟨24132,.truncation 3⟩, ⟨24364,.neighbor⟩, ⟨28977,.truncation 1⟩, ⟨29366,.neighbor⟩, ⟨29736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21572,.truncation 4⟩, ⟨26292,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32852,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24126,.truncation 3⟩, ⟨24364,.neighbor⟩, ⟨28977,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21557,.truncation 4⟩, ⟨26292,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33652,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24074,.truncation 3⟩, ⟨24075,.neighbor⟩, ⟨24077,.truncation 3⟩, ⟨24364,.neighbor⟩, ⟨28977,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1086

private def plans : List Plan := [⟨Stage1085.overrides,Stage1085.pieces⟩, ⟨Stage1086.overrides,Stage1086.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1086 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2685 (ordinaryHeadBands% 2685,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1084 Rebate800OrdinaryScanReads1082To1084.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1084<headSlot k) (high : headSlot k≤1086) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1085 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1086 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1085=2685 by decide +kernel] at lower
  rw [show firstHeadScore 1086=2686 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2685≤k := lower.trans starts
  have beforeEnd : k<2694 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1084 1086
    Rebate800OrdinaryScanReads1082To1084.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1084To1086

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1086To1088

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1087

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21590,.truncation 4⟩, ⟨27048,.truncation 2⟩, ⟨31251,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24361,.truncation 3⟩, ⟨29364,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21574,.truncation 4⟩, ⟨26289,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32051,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24127,.truncation 3⟩, ⟨24361,.neighbor⟩, ⟨28975,.truncation 1⟩, ⟨29364,.neighbor⟩, ⟨29734,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21557,.truncation 4⟩, ⟨26289,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32851,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24119,.truncation 3⟩, ⟨24120,.neighbor⟩, ⟨24121,.truncation 3⟩, ⟨24123,.neighbor⟩, ⟨24125,.truncation 3⟩, ⟨24361,.neighbor⟩, ⟨28975,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21541,.truncation 4⟩, ⟨26289,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33651,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24072,.truncation 3⟩, ⟨24073,.neighbor⟩, ⟨24074,.truncation 3⟩, ⟨24076,.neighbor⟩, ⟨24077,.truncation 3⟩, ⟨24361,.neighbor⟩, ⟨28975,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1087

namespace Stage1088

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21590,.truncation 4⟩, ⟨27046,.truncation 2⟩, ⟨31250,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24358,.truncation 3⟩, ⟨29362,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21575,.truncation 4⟩, ⟨26286,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32050,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24119,.truncation 3⟩, ⟨24120,.neighbor⟩, ⟨24121,.truncation 3⟩, ⟨24122,.neighbor⟩, ⟨24126,.truncation 3⟩, ⟨24358,.neighbor⟩, ⟨28973,.truncation 1⟩, ⟨29362,.neighbor⟩, ⟨29733,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21559,.truncation 4⟩, ⟨26286,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32850,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24119,.truncation 3⟩, ⟨24120,.neighbor⟩, ⟨24121,.truncation 3⟩, ⟨24124,.neighbor⟩, ⟨24125,.truncation 3⟩, ⟨24358,.neighbor⟩, ⟨28973,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21544,.truncation 4⟩, ⟨26286,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33650,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24066,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24070,.neighbor⟩, ⟨24072,.truncation 3⟩, ⟨24358,.neighbor⟩, ⟨28973,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1088

private def plans : List Plan := [⟨Stage1087.overrides,Stage1087.pieces⟩, ⟨Stage1088.overrides,Stage1088.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1088 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2687 (ordinaryHeadBands% 2687,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1086 Rebate800OrdinaryScanReads1084To1086.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1086<headSlot k) (high : headSlot k≤1088) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1087 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1088 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1087=2687 by decide +kernel] at lower
  rw [show firstHeadScore 1088=2688 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2687≤k := lower.trans starts
  have beforeEnd : k<2696 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1086 1088
    Rebate800OrdinaryScanReads1084To1086.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1086To1088

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1088To1090

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1089

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21590,.truncation 4⟩, ⟨27043,.truncation 2⟩, ⟨31249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24354,.truncation 3⟩, ⟨29360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21575,.truncation 4⟩, ⟨26283,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24119,.truncation 3⟩, ⟨24120,.neighbor⟩, ⟨24121,.truncation 3⟩, ⟨24124,.neighbor⟩, ⟨24125,.truncation 3⟩, ⟨24354,.neighbor⟩, ⟨28971,.truncation 1⟩, ⟨29360,.neighbor⟩, ⟨29732,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21561,.truncation 4⟩, ⟨26283,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24119,.truncation 3⟩, ⟨24354,.neighbor⟩, ⟨28971,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21546,.truncation 4⟩, ⟨26283,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24066,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24354,.neighbor⟩, ⟨28971,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1089

namespace Stage1090

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21580,.truncation 4⟩, ⟨27041,.truncation 2⟩, ⟨31248,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24351,.truncation 3⟩, ⟨29358,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21565,.truncation 4⟩, ⟨26280,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32048,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24119,.truncation 3⟩, ⟨24124,.neighbor⟩, ⟨24125,.truncation 3⟩, ⟨24351,.neighbor⟩, ⟨28969,.truncation 1⟩, ⟨29358,.neighbor⟩, ⟨29730,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21549,.truncation 4⟩, ⟨26280,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32848,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24111,.truncation 3⟩, ⟨24113,.neighbor⟩, ⟨24114,.truncation 3⟩, ⟨24115,.neighbor⟩, ⟨24116,.truncation 3⟩, ⟨24351,.neighbor⟩, ⟨28969,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21533,.truncation 4⟩, ⟨26280,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33648,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24065,.truncation 3⟩, ⟨24068,.neighbor⟩, ⟨24069,.truncation 3⟩, ⟨24351,.neighbor⟩, ⟨28969,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1090

private def plans : List Plan := [⟨Stage1089.overrides,Stage1089.pieces⟩, ⟨Stage1090.overrides,Stage1090.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1090 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2689 (ordinaryHeadBands% 2689,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1088 Rebate800OrdinaryScanReads1086To1088.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1088<headSlot k) (high : headSlot k≤1090) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1089 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1090 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1089=2689 by decide +kernel] at lower
  rw [show firstHeadScore 1090=2690 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2689≤k := lower.trans starts
  have beforeEnd : k<2698 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1088 1090
    Rebate800OrdinaryScanReads1086To1088.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1088To1090

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1090To1092

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1091

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21577,.truncation 4⟩, ⟨27039,.truncation 2⟩, ⟨31247,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24348,.truncation 3⟩, ⟨29356,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21562,.truncation 4⟩, ⟨26277,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32047,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24114,.truncation 3⟩, ⟨24115,.neighbor⟩, ⟨24116,.truncation 3⟩, ⟨24348,.neighbor⟩, ⟨28967,.truncation 1⟩, ⟨29356,.neighbor⟩, ⟨29729,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21546,.truncation 4⟩, ⟨26277,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32847,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24110,.truncation 3⟩, ⟨24113,.neighbor⟩, ⟨24114,.truncation 3⟩, ⟨24348,.neighbor⟩, ⟨28967,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21531,.truncation 4⟩, ⟨26277,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33647,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24059,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24064,.truncation 3⟩, ⟨24348,.neighbor⟩, ⟨28967,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1091

namespace Stage1092

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21574,.truncation 4⟩, ⟨27036,.truncation 2⟩, ⟨31246,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24344,.truncation 3⟩, ⟨29354,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21558,.truncation 4⟩, ⟨26274,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32046,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24111,.truncation 3⟩, ⟨24113,.neighbor⟩, ⟨24114,.truncation 3⟩, ⟨24344,.neighbor⟩, ⟨28965,.truncation 1⟩, ⟨29354,.neighbor⟩, ⟨29728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21544,.truncation 4⟩, ⟨26274,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32846,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24106,.truncation 3⟩, ⟨24107,.neighbor⟩, ⟨24108,.truncation 3⟩, ⟨24344,.neighbor⟩, ⟨28965,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21528,.truncation 4⟩, ⟨26274,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33646,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24056,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24061,.truncation 3⟩, ⟨24062,.neighbor⟩, ⟨24063,.truncation 3⟩, ⟨24344,.neighbor⟩, ⟨28965,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1092

private def plans : List Plan := [⟨Stage1091.overrides,Stage1091.pieces⟩, ⟨Stage1092.overrides,Stage1092.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1092 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2691 (ordinaryHeadBands% 2691,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1090 Rebate800OrdinaryScanReads1088To1090.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1090<headSlot k) (high : headSlot k≤1092) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1091 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1092 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1091=2691 by decide +kernel] at lower
  rw [show firstHeadScore 1092=2692 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2691≤k := lower.trans starts
  have beforeEnd : k<2700 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1090 1092
    Rebate800OrdinaryScanReads1088To1090.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1090To1092

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1092To1094

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1093

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21569,.truncation 4⟩, ⟨27034,.truncation 2⟩, ⟨31245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24341,.truncation 3⟩, ⟨29352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21553,.truncation 4⟩, ⟨26271,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24106,.truncation 3⟩, ⟨24107,.neighbor⟩, ⟨24108,.truncation 3⟩, ⟨24109,.neighbor⟩, ⟨24110,.truncation 3⟩, ⟨24113,.neighbor⟩, ⟨24114,.truncation 3⟩, ⟨24341,.neighbor⟩, ⟨28963,.truncation 1⟩, ⟨29352,.neighbor⟩, ⟨29726,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21538,.truncation 4⟩, ⟨26271,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24106,.truncation 3⟩, ⟨24341,.neighbor⟩, ⟨28963,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21522,.truncation 4⟩, ⟨26271,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33645,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24053,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24060,.neighbor⟩, ⟨24061,.truncation 3⟩, ⟨24341,.neighbor⟩, ⟨28963,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1093

namespace Stage1094

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨21567,.truncation 4⟩, ⟨27032,.truncation 2⟩, ⟨31244,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨24338,.truncation 3⟩, ⟨29350,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨21552,.truncation 4⟩, ⟨26268,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32044,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨24106,.truncation 3⟩, ⟨24338,.neighbor⟩, ⟨28961,.truncation 1⟩, ⟨29350,.neighbor⟩, ⟨29725,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨21538,.truncation 4⟩, ⟨26268,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32844,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨24103,.truncation 3⟩, ⟨24104,.neighbor⟩, ⟨24105,.truncation 3⟩, ⟨24338,.neighbor⟩, ⟨28961,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨21522,.truncation 4⟩, ⟨26268,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33644,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨24049,.truncation 3⟩, ⟨24054,.neighbor⟩, ⟨24055,.truncation 3⟩, ⟨24338,.neighbor⟩, ⟨28961,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1094

private def plans : List Plan := [⟨Stage1093.overrides,Stage1093.pieces⟩, ⟨Stage1094.overrides,Stage1094.pieces⟩]

def packed := Rebate800OrdinaryBoundary1094.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 2693 (ordinaryHeadBands% 2693,9)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1092 Rebate800OrdinaryScanReads1090To1092.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1092<headSlot k) (high : headSlot k≤1094) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1093 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1094 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1093=2693 by decide +kernel] at lower
  rw [show firstHeadScore 1094=2694 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 2693≤k := lower.trans starts
  have beforeEnd : k<2702 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1092 1094
    Rebate800OrdinaryScanReads1090To1092.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1092To1094

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1062To1094

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1062 1094 Rebate800OrdinaryBoundary1062.packed Rebate800OrdinaryBoundary1094.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1062To1064.block).append Rebate800OrdinaryScanReads1064To1066.block).append Rebate800OrdinaryScanReads1066To1068.block).append Rebate800OrdinaryScanReads1068To1070.block).append Rebate800OrdinaryScanReads1070To1072.block).append Rebate800OrdinaryScanReads1072To1074.block).append Rebate800OrdinaryScanReads1074To1076.block).append Rebate800OrdinaryScanReads1076To1078.block).append Rebate800OrdinaryScanReads1078To1080.block).append Rebate800OrdinaryScanReads1080To1082.block).append Rebate800OrdinaryScanReads1082To1084.block).append Rebate800OrdinaryScanReads1084To1086.block).append Rebate800OrdinaryScanReads1086To1088.block).append Rebate800OrdinaryScanReads1088To1090.block).append Rebate800OrdinaryScanReads1090To1092.block).append Rebate800OrdinaryScanReads1092To1094.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1062To1094
