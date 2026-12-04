import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1288
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1320

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1288To1290

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1289

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19863,.truncation 4⟩, ⟨26081,.truncation 2⟩, ⟨30830,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨9919,.truncation 5⟩, ⟨22973,.truncation 3⟩, ⟨28522,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19862,.truncation 4⟩, ⟨25029,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31630,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨9766,.truncation 5⟩, ⟨22021,.truncation 3⟩, ⟨22973,.neighbor⟩, ⟨28133,.truncation 1⟩, ⟨28522,.neighbor⟩, ⟨29186,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19861,.truncation 4⟩, ⟨25029,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32430,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨9633,.truncation 5⟩, ⟨22020,.truncation 3⟩, ⟨22973,.neighbor⟩, ⟨28133,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19860,.truncation 4⟩, ⟨25029,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33230,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21996,.truncation 3⟩, ⟨21997,.neighbor⟩, ⟨22002,.truncation 3⟩, ⟨22973,.neighbor⟩, ⟨28133,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1289

namespace Stage1290

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19848,.truncation 4⟩, ⟨26072,.truncation 2⟩, ⟨30826,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22960,.truncation 3⟩, ⟨28514,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19848,.truncation 4⟩, ⟨25017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31626,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨22005,.truncation 3⟩, ⟨22960,.neighbor⟩, ⟨28125,.truncation 1⟩, ⟨28514,.neighbor⟩, ⟨29181,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19847,.truncation 4⟩, ⟨25017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32426,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨22004,.truncation 3⟩, ⟨22960,.neighbor⟩, ⟨28125,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19847,.truncation 4⟩, ⟨25017,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33226,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21986,.truncation 3⟩, ⟨22960,.neighbor⟩, ⟨28125,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1290

private def plans : List Plan := [⟨Stage1289.overrides,Stage1289.pieces⟩, ⟨Stage1290.overrides,Stage1290.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1290 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3108 (ordinaryHeadBands% 3108,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1288 Rebate800OrdinaryBoundary1288.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1288<headSlot k) (high : headSlot k≤1290) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1289 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1290 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1289=3108 by decide +kernel] at lower
  rw [show firstHeadScore 1290=3112 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3108≤k := lower.trans starts
  have beforeEnd : k<3120 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1288 1290
    Rebate800OrdinaryBoundary1288.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1288To1290

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1290To1292

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1291

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19829,.truncation 4⟩, ⟨26062,.truncation 2⟩, ⟨30822,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22947,.truncation 3⟩, ⟨28506,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19828,.truncation 4⟩, ⟨25005,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31622,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21989,.truncation 3⟩, ⟨21995,.neighbor⟩, ⟨21996,.truncation 3⟩, ⟨22947,.neighbor⟩, ⟨28117,.truncation 1⟩, ⟨28506,.neighbor⟩, ⟨29176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19827,.truncation 4⟩, ⟨25005,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32422,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21988,.truncation 3⟩, ⟨22947,.neighbor⟩, ⟨28117,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19826,.truncation 4⟩, ⟨25005,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33222,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21970,.truncation 3⟩, ⟨22947,.neighbor⟩, ⟨28117,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1291

namespace Stage1292

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19814,.truncation 4⟩, ⟨26053,.truncation 2⟩, ⟨30818,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22934,.truncation 3⟩, ⟨28498,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19813,.truncation 4⟩, ⟨24993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31618,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21977,.truncation 3⟩, ⟨21978,.neighbor⟩, ⟨21979,.truncation 3⟩, ⟨21982,.neighbor⟩, ⟨21983,.truncation 3⟩, ⟨21984,.neighbor⟩, ⟨21985,.truncation 3⟩, ⟨22934,.neighbor⟩, ⟨28109,.truncation 1⟩, ⟨28498,.neighbor⟩, ⟨29171,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19813,.truncation 4⟩, ⟨24993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32418,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21973,.truncation 3⟩, ⟨22934,.neighbor⟩, ⟨28109,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19812,.truncation 4⟩, ⟨24993,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33218,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21954,.truncation 3⟩, ⟨22934,.neighbor⟩, ⟨28109,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1292

private def plans : List Plan := [⟨Stage1291.overrides,Stage1291.pieces⟩, ⟨Stage1292.overrides,Stage1292.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1292 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3116 (ordinaryHeadBands% 3116,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1290 Rebate800OrdinaryScanReads1288To1290.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1290<headSlot k) (high : headSlot k≤1292) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1291 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1292 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1291=3116 by decide +kernel] at lower
  rw [show firstHeadScore 1292=3120 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3116≤k := lower.trans starts
  have beforeEnd : k<3128 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1290 1292
    Rebate800OrdinaryScanReads1288To1290.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1290To1292

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1292To1294

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1293

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19796,.truncation 4⟩, ⟨26044,.truncation 2⟩, ⟨30814,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22920,.truncation 3⟩, ⟨28490,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19796,.truncation 4⟩, ⟨24981,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31614,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21961,.truncation 3⟩, ⟨21962,.neighbor⟩, ⟨21964,.truncation 3⟩, ⟨21968,.neighbor⟩, ⟨21969,.truncation 3⟩, ⟨22920,.neighbor⟩, ⟨28101,.truncation 1⟩, ⟨28490,.neighbor⟩, ⟨29166,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19796,.truncation 4⟩, ⟨24981,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32414,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21957,.truncation 3⟩, ⟨22920,.neighbor⟩, ⟨28101,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19795,.truncation 4⟩, ⟨24981,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33214,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21938,.truncation 3⟩, ⟨22920,.neighbor⟩, ⟨28101,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1293

namespace Stage1294

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19779,.truncation 4⟩, ⟨26035,.truncation 2⟩, ⟨30810,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22907,.truncation 3⟩, ⟨28482,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19779,.truncation 4⟩, ⟨24969,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31610,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21954,.truncation 3⟩, ⟨22907,.neighbor⟩, ⟨28093,.truncation 1⟩, ⟨28482,.neighbor⟩, ⟨29160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19778,.truncation 4⟩, ⟨24969,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32410,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21941,.truncation 3⟩, ⟨21942,.neighbor⟩, ⟨21943,.truncation 3⟩, ⟨21944,.neighbor⟩, ⟨21945,.truncation 3⟩, ⟨22907,.neighbor⟩, ⟨28093,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19778,.truncation 4⟩, ⟨24969,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33210,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21923,.truncation 3⟩, ⟨22907,.neighbor⟩, ⟨28093,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1294

private def plans : List Plan := [⟨Stage1293.overrides,Stage1293.pieces⟩, ⟨Stage1294.overrides,Stage1294.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1294 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3124 (ordinaryHeadBands% 3124,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1292 Rebate800OrdinaryScanReads1290To1292.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1292<headSlot k) (high : headSlot k≤1294) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1293 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1294 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1293=3124 by decide +kernel] at lower
  rw [show firstHeadScore 1294=3128 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3124≤k := lower.trans starts
  have beforeEnd : k<3136 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1292 1294
    Rebate800OrdinaryScanReads1290To1292.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1292To1294

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1294To1296

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1295

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19762,.truncation 4⟩, ⟨26026,.truncation 2⟩, ⟨30806,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22894,.truncation 3⟩, ⟨28474,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19762,.truncation 4⟩, ⟨24957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31606,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21938,.truncation 3⟩, ⟨22894,.neighbor⟩, ⟨28085,.truncation 1⟩, ⟨28474,.neighbor⟩, ⟨29155,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19761,.truncation 4⟩, ⟨24957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32406,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21928,.truncation 3⟩, ⟨21929,.neighbor⟩, ⟨21930,.truncation 3⟩, ⟨21932,.neighbor⟩, ⟨21933,.truncation 3⟩, ⟨22894,.neighbor⟩, ⟨28085,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19761,.truncation 4⟩, ⟨24957,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33206,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21907,.truncation 3⟩, ⟨22894,.neighbor⟩, ⟨28085,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1295

namespace Stage1296

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19745,.truncation 4⟩, ⟨26017,.truncation 2⟩, ⟨30802,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22881,.truncation 3⟩, ⟨28466,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19744,.truncation 4⟩, ⟨24945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31602,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21923,.truncation 3⟩, ⟨22881,.neighbor⟩, ⟨28077,.truncation 1⟩, ⟨28466,.neighbor⟩, ⟨29150,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19744,.truncation 4⟩, ⟨24945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32402,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21916,.truncation 3⟩, ⟨21917,.neighbor⟩, ⟨21922,.truncation 3⟩, ⟨22881,.neighbor⟩, ⟨28077,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19744,.truncation 4⟩, ⟨24945,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33202,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21891,.truncation 3⟩, ⟨22881,.neighbor⟩, ⟨28077,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1296

private def plans : List Plan := [⟨Stage1295.overrides,Stage1295.pieces⟩, ⟨Stage1296.overrides,Stage1296.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1296 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3132 (ordinaryHeadBands% 3132,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1294 Rebate800OrdinaryScanReads1292To1294.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1294<headSlot k) (high : headSlot k≤1296) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1295 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1296 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1295=3132 by decide +kernel] at lower
  rw [show firstHeadScore 1296=3136 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3132≤k := lower.trans starts
  have beforeEnd : k<3144 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1294 1296
    Rebate800OrdinaryScanReads1292To1294.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1294To1296

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1296To1298

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1297

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19728,.truncation 4⟩, ⟨26008,.truncation 2⟩, ⟨30798,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22868,.truncation 3⟩, ⟨28458,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19728,.truncation 4⟩, ⟨24933,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31598,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21907,.truncation 3⟩, ⟨22868,.neighbor⟩, ⟨28069,.truncation 1⟩, ⟨28458,.neighbor⟩, ⟨29145,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19727,.truncation 4⟩, ⟨24933,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32398,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21906,.truncation 3⟩, ⟨22868,.neighbor⟩, ⟨28069,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19726,.truncation 4⟩, ⟨24933,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33198,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21875,.truncation 3⟩, ⟨22868,.neighbor⟩, ⟨28069,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1297

namespace Stage1298

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19711,.truncation 4⟩, ⟨25998,.truncation 2⟩, ⟨30794,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22855,.truncation 3⟩, ⟨28450,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19710,.truncation 4⟩, ⟨24921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31594,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21891,.truncation 3⟩, ⟨22855,.neighbor⟩, ⟨28061,.truncation 1⟩, ⟨28450,.neighbor⟩, ⟨29140,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19710,.truncation 4⟩, ⟨24921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32394,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21891,.truncation 3⟩, ⟨22855,.neighbor⟩, ⟨28061,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19710,.truncation 4⟩, ⟨24921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33194,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21859,.truncation 3⟩, ⟨22855,.neighbor⟩, ⟨28061,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1298

private def plans : List Plan := [⟨Stage1297.overrides,Stage1297.pieces⟩, ⟨Stage1298.overrides,Stage1298.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1298 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3140 (ordinaryHeadBands% 3140,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1296 Rebate800OrdinaryScanReads1294To1296.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1296<headSlot k) (high : headSlot k≤1298) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1297 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1298 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1297=3140 by decide +kernel] at lower
  rw [show firstHeadScore 1298=3144 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3140≤k := lower.trans starts
  have beforeEnd : k<3152 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1296 1298
    Rebate800OrdinaryScanReads1294To1296.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1296To1298

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1298To1300

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1299

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19694,.truncation 4⟩, ⟨25989,.truncation 2⟩, ⟨30790,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22842,.truncation 3⟩, ⟨28442,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19693,.truncation 4⟩, ⟨24909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31590,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21875,.truncation 3⟩, ⟨22842,.neighbor⟩, ⟨28053,.truncation 1⟩, ⟨28442,.neighbor⟩, ⟨29135,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19693,.truncation 4⟩, ⟨24909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32390,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21875,.truncation 3⟩, ⟨22842,.neighbor⟩, ⟨28053,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19692,.truncation 4⟩, ⟨24909,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33190,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21843,.truncation 3⟩, ⟨22842,.neighbor⟩, ⟨28053,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1299

namespace Stage1300

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19676,.truncation 4⟩, ⟨25980,.truncation 2⟩, ⟨30786,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22828,.truncation 3⟩, ⟨28434,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19676,.truncation 4⟩, ⟨24897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31586,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21859,.truncation 3⟩, ⟨22828,.neighbor⟩, ⟨28045,.truncation 1⟩, ⟨28434,.neighbor⟩, ⟨29130,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19676,.truncation 4⟩, ⟨24897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32386,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21859,.truncation 3⟩, ⟨22828,.neighbor⟩, ⟨28045,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19675,.truncation 4⟩, ⟨24897,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33186,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21827,.truncation 3⟩, ⟨22828,.neighbor⟩, ⟨28045,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1300

private def plans : List Plan := [⟨Stage1299.overrides,Stage1299.pieces⟩, ⟨Stage1300.overrides,Stage1300.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1300 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3148 (ordinaryHeadBands% 3148,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1298 Rebate800OrdinaryScanReads1296To1298.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1298<headSlot k) (high : headSlot k≤1300) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1299 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1300 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1299=3148 by decide +kernel] at lower
  rw [show firstHeadScore 1300=3152 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3148≤k := lower.trans starts
  have beforeEnd : k<3160 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1298 1300
    Rebate800OrdinaryScanReads1296To1298.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1298To1300

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1300To1302

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1301

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19659,.truncation 4⟩, ⟨25971,.truncation 2⟩, ⟨30782,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22815,.truncation 3⟩, ⟨28426,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19659,.truncation 4⟩, ⟨24885,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31582,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21843,.truncation 3⟩, ⟨22815,.neighbor⟩, ⟨28037,.truncation 1⟩, ⟨28426,.neighbor⟩, ⟨29124,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19658,.truncation 4⟩, ⟨24885,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32382,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21843,.truncation 3⟩, ⟨22815,.neighbor⟩, ⟨28037,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19658,.truncation 4⟩, ⟨24885,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33182,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21811,.truncation 3⟩, ⟨22815,.neighbor⟩, ⟨28037,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1301

namespace Stage1302

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19642,.truncation 4⟩, ⟨25962,.truncation 2⟩, ⟨30778,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22802,.truncation 3⟩, ⟨28418,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19642,.truncation 4⟩, ⟨24873,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31578,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21827,.truncation 3⟩, ⟨22802,.neighbor⟩, ⟨28029,.truncation 1⟩, ⟨28418,.neighbor⟩, ⟨29119,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19641,.truncation 4⟩, ⟨24873,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32378,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21827,.truncation 3⟩, ⟨22802,.neighbor⟩, ⟨28029,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19641,.truncation 4⟩, ⟨24873,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33178,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21795,.truncation 3⟩, ⟨22802,.neighbor⟩, ⟨28029,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1302

private def plans : List Plan := [⟨Stage1301.overrides,Stage1301.pieces⟩, ⟨Stage1302.overrides,Stage1302.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1302 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3156 (ordinaryHeadBands% 3156,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1300 Rebate800OrdinaryScanReads1298To1300.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1300<headSlot k) (high : headSlot k≤1302) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1301 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1302 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1301=3156 by decide +kernel] at lower
  rw [show firstHeadScore 1302=3160 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3156≤k := lower.trans starts
  have beforeEnd : k<3168 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1300 1302
    Rebate800OrdinaryScanReads1298To1300.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1300To1302

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1302To1304

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1303

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19625,.truncation 4⟩, ⟨25953,.truncation 2⟩, ⟨30774,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22789,.truncation 3⟩, ⟨28410,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19624,.truncation 4⟩, ⟨24861,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31574,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21812,.truncation 3⟩, ⟨22789,.neighbor⟩, ⟨28021,.truncation 1⟩, ⟨28410,.neighbor⟩, ⟨29114,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19624,.truncation 4⟩, ⟨24861,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32374,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21811,.truncation 3⟩, ⟨22789,.neighbor⟩, ⟨28021,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19624,.truncation 4⟩, ⟨24861,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33174,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21780,.truncation 3⟩, ⟨22789,.neighbor⟩, ⟨28021,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1303

namespace Stage1304

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19608,.truncation 4⟩, ⟨25944,.truncation 2⟩, ⟨30770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22776,.truncation 3⟩, ⟨28402,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19607,.truncation 4⟩, ⟨24849,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31570,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21796,.truncation 3⟩, ⟨22776,.neighbor⟩, ⟨28013,.truncation 1⟩, ⟨28402,.neighbor⟩, ⟨29109,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19607,.truncation 4⟩, ⟨24849,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32370,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21795,.truncation 3⟩, ⟨22776,.neighbor⟩, ⟨28013,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19606,.truncation 4⟩, ⟨24849,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33170,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21763,.truncation 3⟩, ⟨22776,.neighbor⟩, ⟨28013,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1304

private def plans : List Plan := [⟨Stage1303.overrides,Stage1303.pieces⟩, ⟨Stage1304.overrides,Stage1304.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1304 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3164 (ordinaryHeadBands% 3164,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1302 Rebate800OrdinaryScanReads1300To1302.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1302<headSlot k) (high : headSlot k≤1304) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1303 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1304 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1303=3164 by decide +kernel] at lower
  rw [show firstHeadScore 1304=3168 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3164≤k := lower.trans starts
  have beforeEnd : k<3176 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1302 1304
    Rebate800OrdinaryScanReads1300To1302.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1302To1304

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1304To1306

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1305

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19591,.truncation 4⟩, ⟨25934,.truncation 2⟩, ⟨30766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22763,.truncation 3⟩, ⟨28394,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19590,.truncation 4⟩, ⟨24837,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31566,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21780,.truncation 3⟩, ⟨22763,.neighbor⟩, ⟨28005,.truncation 1⟩, ⟨28394,.neighbor⟩, ⟨29104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19590,.truncation 4⟩, ⟨24837,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32366,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21780,.truncation 3⟩, ⟨22763,.neighbor⟩, ⟨28005,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19589,.truncation 4⟩, ⟨24837,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33166,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21748,.truncation 3⟩, ⟨22763,.neighbor⟩, ⟨28005,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1305

namespace Stage1306

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19573,.truncation 4⟩, ⟨25924,.truncation 2⟩, ⟨30762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22749,.truncation 3⟩, ⟨28386,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19572,.truncation 4⟩, ⟨24825,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31562,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21764,.truncation 3⟩, ⟨22749,.neighbor⟩, ⟨27997,.truncation 1⟩, ⟨28386,.neighbor⟩, ⟨29098,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19572,.truncation 4⟩, ⟨24825,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32362,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21764,.truncation 3⟩, ⟨22749,.neighbor⟩, ⟨27997,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19571,.truncation 4⟩, ⟨24825,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33162,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21732,.truncation 3⟩, ⟨22749,.neighbor⟩, ⟨27997,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1306

private def plans : List Plan := [⟨Stage1305.overrides,Stage1305.pieces⟩, ⟨Stage1306.overrides,Stage1306.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1306 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3172 (ordinaryHeadBands% 3172,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1304 Rebate800OrdinaryScanReads1302To1304.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1304<headSlot k) (high : headSlot k≤1306) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1305 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1306 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1305=3172 by decide +kernel] at lower
  rw [show firstHeadScore 1306=3176 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3172≤k := lower.trans starts
  have beforeEnd : k<3184 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1304 1306
    Rebate800OrdinaryScanReads1302To1304.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1304To1306

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1306To1308

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1307

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19556,.truncation 4⟩, ⟨25916,.truncation 2⟩, ⟨30758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22736,.truncation 3⟩, ⟨28378,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19556,.truncation 4⟩, ⟨24813,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31558,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21748,.truncation 3⟩, ⟨22736,.neighbor⟩, ⟨27989,.truncation 1⟩, ⟨28378,.neighbor⟩, ⟨29093,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19555,.truncation 4⟩, ⟨24813,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32358,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21748,.truncation 3⟩, ⟨22736,.neighbor⟩, ⟨27989,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19555,.truncation 4⟩, ⟨24813,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33158,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21716,.truncation 3⟩, ⟨22736,.neighbor⟩, ⟨27989,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1307

namespace Stage1308

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19538,.truncation 4⟩, ⟨25906,.truncation 2⟩, ⟨30754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22722,.truncation 3⟩, ⟨28370,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19538,.truncation 4⟩, ⟨24801,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31554,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21732,.truncation 3⟩, ⟨22722,.neighbor⟩, ⟨27981,.truncation 1⟩, ⟨28370,.neighbor⟩, ⟨29088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19538,.truncation 4⟩, ⟨24801,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32354,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21732,.truncation 3⟩, ⟨22722,.neighbor⟩, ⟨27981,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19538,.truncation 4⟩, ⟨24801,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33154,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21700,.truncation 3⟩, ⟨22722,.neighbor⟩, ⟨27981,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1308

private def plans : List Plan := [⟨Stage1307.overrides,Stage1307.pieces⟩, ⟨Stage1308.overrides,Stage1308.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1308 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3180 (ordinaryHeadBands% 3180,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1306 Rebate800OrdinaryScanReads1304To1306.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1306<headSlot k) (high : headSlot k≤1308) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1307 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1308 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1307=3180 by decide +kernel] at lower
  rw [show firstHeadScore 1308=3184 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3180≤k := lower.trans starts
  have beforeEnd : k<3192 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1306 1308
    Rebate800OrdinaryScanReads1304To1306.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1306To1308

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1308To1310

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1309

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19521,.truncation 4⟩, ⟨25897,.truncation 2⟩, ⟨30750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22709,.truncation 3⟩, ⟨28362,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19521,.truncation 4⟩, ⟨24789,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31550,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21717,.truncation 3⟩, ⟨22709,.neighbor⟩, ⟨27973,.truncation 1⟩, ⟨28362,.neighbor⟩, ⟨29082,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19520,.truncation 4⟩, ⟨24789,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32350,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21716,.truncation 3⟩, ⟨22709,.neighbor⟩, ⟨27973,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19520,.truncation 4⟩, ⟨24789,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33150,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21684,.truncation 3⟩, ⟨22709,.neighbor⟩, ⟨27973,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1309

namespace Stage1310

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19505,.truncation 4⟩, ⟨25889,.truncation 2⟩, ⟨30746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22697,.truncation 3⟩, ⟨28354,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19504,.truncation 4⟩, ⟨24777,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31546,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21701,.truncation 3⟩, ⟨22697,.neighbor⟩, ⟨27965,.truncation 1⟩, ⟨28354,.neighbor⟩, ⟨29077,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19504,.truncation 4⟩, ⟨24777,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32346,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21700,.truncation 3⟩, ⟨22697,.neighbor⟩, ⟨27965,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19503,.truncation 4⟩, ⟨24777,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33146,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21668,.truncation 3⟩, ⟨22697,.neighbor⟩, ⟨27965,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1310

private def plans : List Plan := [⟨Stage1309.overrides,Stage1309.pieces⟩, ⟨Stage1310.overrides,Stage1310.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1310 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3188 (ordinaryHeadBands% 3188,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1308 Rebate800OrdinaryScanReads1306To1308.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1308<headSlot k) (high : headSlot k≤1310) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1309 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1310 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1309=3188 by decide +kernel] at lower
  rw [show firstHeadScore 1310=3192 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3188≤k := lower.trans starts
  have beforeEnd : k<3200 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1308 1310
    Rebate800OrdinaryScanReads1306To1308.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1308To1310

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1310To1312

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1311

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19487,.truncation 4⟩, ⟨25878,.truncation 2⟩, ⟨30742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22683,.truncation 3⟩, ⟨28346,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19486,.truncation 4⟩, ⟨24765,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31542,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21684,.truncation 3⟩, ⟨21686,.neighbor⟩, ⟨21687,.truncation 3⟩, ⟨21688,.neighbor⟩, ⟨21691,.truncation 3⟩, ⟨22683,.neighbor⟩, ⟨27957,.truncation 1⟩, ⟨28346,.neighbor⟩, ⟨29073,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19486,.truncation 4⟩, ⟨24765,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32342,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21684,.truncation 3⟩, ⟨22683,.neighbor⟩, ⟨27957,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19486,.truncation 4⟩, ⟨24765,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33142,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21652,.truncation 3⟩, ⟨22683,.neighbor⟩, ⟨27957,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1311

namespace Stage1312

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19470,.truncation 4⟩, ⟨25870,.truncation 2⟩, ⟨30738,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22670,.truncation 3⟩, ⟨28338,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19470,.truncation 4⟩, ⟨24753,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31538,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21670,.truncation 3⟩, ⟨21671,.neighbor⟩, ⟨21677,.truncation 3⟩, ⟨22670,.neighbor⟩, ⟨27949,.truncation 1⟩, ⟨28338,.neighbor⟩, ⟨29067,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19469,.truncation 4⟩, ⟨24753,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32338,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21668,.truncation 3⟩, ⟨22670,.neighbor⟩, ⟨27949,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19468,.truncation 4⟩, ⟨24753,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33138,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21636,.truncation 3⟩, ⟨22670,.neighbor⟩, ⟨27949,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1312

private def plans : List Plan := [⟨Stage1311.overrides,Stage1311.pieces⟩, ⟨Stage1312.overrides,Stage1312.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1312 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3196 (ordinaryHeadBands% 3196,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1310 Rebate800OrdinaryScanReads1308To1310.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1310<headSlot k) (high : headSlot k≤1312) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1311 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1312 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1311=3196 by decide +kernel] at lower
  rw [show firstHeadScore 1312=3200 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3196≤k := lower.trans starts
  have beforeEnd : k<3208 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1310 1312
    Rebate800OrdinaryScanReads1308To1310.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1310To1312

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1312To1314

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1313

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19451,.truncation 4⟩, ⟨25860,.truncation 2⟩, ⟨30733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22656,.truncation 3⟩, ⟨28328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19450,.truncation 4⟩, ⟨24740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21657,.truncation 3⟩, ⟨21658,.neighbor⟩, ⟨21666,.truncation 3⟩, ⟨22656,.neighbor⟩, ⟨27941,.truncation 1⟩, ⟨28328,.neighbor⟩, ⟨29062,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19450,.truncation 4⟩, ⟨24740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21653,.truncation 3⟩, ⟨22656,.neighbor⟩, ⟨27941,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19449,.truncation 4⟩, ⟨24740,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21620,.truncation 3⟩, ⟨22656,.neighbor⟩, ⟨27941,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1313

namespace Stage1314

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19432,.truncation 4⟩, ⟨25850,.truncation 2⟩, ⟨30729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22641,.truncation 3⟩, ⟨28320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19432,.truncation 4⟩, ⟨24728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21641,.truncation 3⟩, ⟨21642,.neighbor⟩, ⟨21648,.truncation 3⟩, ⟨21649,.neighbor⟩, ⟨21650,.truncation 3⟩, ⟨22641,.neighbor⟩, ⟨27933,.truncation 1⟩, ⟨28320,.neighbor⟩, ⟨29058,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19431,.truncation 4⟩, ⟨24728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21637,.truncation 3⟩, ⟨22641,.neighbor⟩, ⟨27933,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19431,.truncation 4⟩, ⟨24728,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21604,.truncation 3⟩, ⟨22641,.neighbor⟩, ⟨27933,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1314

private def plans : List Plan := [⟨Stage1313.overrides,Stage1313.pieces⟩, ⟨Stage1314.overrides,Stage1314.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1314 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3205 (ordinaryHeadBands% 3205,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1312 Rebate800OrdinaryScanReads1310To1312.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1312<headSlot k) (high : headSlot k≤1314) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1313 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1314 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1313=3205 by decide +kernel] at lower
  rw [show firstHeadScore 1314=3209 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3205≤k := lower.trans starts
  have beforeEnd : k<3217 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1312 1314
    Rebate800OrdinaryScanReads1310To1312.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1312To1314

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1314To1316

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1315

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19416,.truncation 4⟩, ⟨25842,.truncation 2⟩, ⟨30725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22629,.truncation 3⟩, ⟨28312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19415,.truncation 4⟩, ⟨24716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21634,.truncation 3⟩, ⟨22629,.neighbor⟩, ⟨27925,.truncation 1⟩, ⟨28312,.neighbor⟩, ⟨29051,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19415,.truncation 4⟩, ⟨24716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21621,.truncation 3⟩, ⟨22629,.neighbor⟩, ⟨27925,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19414,.truncation 4⟩, ⟨24716,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21588,.truncation 3⟩, ⟨22629,.neighbor⟩, ⟨27925,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1315

namespace Stage1316

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19399,.truncation 4⟩, ⟨25833,.truncation 2⟩, ⟨30721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22616,.truncation 3⟩, ⟨28304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19399,.truncation 4⟩, ⟨24704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21619,.truncation 3⟩, ⟨22616,.neighbor⟩, ⟨27917,.truncation 1⟩, ⟨28304,.neighbor⟩, ⟨29047,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19398,.truncation 4⟩, ⟨24704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21606,.truncation 3⟩, ⟨21608,.neighbor⟩, ⟨21609,.truncation 3⟩, ⟨21610,.neighbor⟩, ⟨21613,.truncation 3⟩, ⟨21616,.neighbor⟩, ⟨21617,.truncation 3⟩, ⟨22616,.neighbor⟩, ⟨27917,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19398,.truncation 4⟩, ⟨24704,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21572,.truncation 3⟩, ⟨22616,.neighbor⟩, ⟨27917,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1316

private def plans : List Plan := [⟨Stage1315.overrides,Stage1315.pieces⟩, ⟨Stage1316.overrides,Stage1316.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1316 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3213 (ordinaryHeadBands% 3213,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1314 Rebate800OrdinaryScanReads1312To1314.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1314<headSlot k) (high : headSlot k≤1316) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1315 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1316 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1315=3213 by decide +kernel] at lower
  rw [show firstHeadScore 1316=3217 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3213≤k := lower.trans starts
  have beforeEnd : k<3225 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1314 1316
    Rebate800OrdinaryScanReads1312To1314.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1314To1316

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1316To1318

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1317

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19381,.truncation 4⟩, ⟨25823,.truncation 2⟩, ⟨30717,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22602,.truncation 3⟩, ⟨28296,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19380,.truncation 4⟩, ⟨24692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21603,.truncation 3⟩, ⟨22602,.neighbor⟩, ⟨27909,.truncation 1⟩, ⟨28296,.neighbor⟩, ⟨29042,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19380,.truncation 4⟩, ⟨24692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21589,.truncation 3⟩, ⟨21590,.neighbor⟩, ⟨21602,.truncation 3⟩, ⟨22602,.neighbor⟩, ⟨27909,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19379,.truncation 4⟩, ⟨24692,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21556,.truncation 3⟩, ⟨22602,.neighbor⟩, ⟨27909,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1317

namespace Stage1318

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19365,.truncation 4⟩, ⟨25814,.truncation 2⟩, ⟨30713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22590,.truncation 3⟩, ⟨28288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19364,.truncation 4⟩, ⟨24680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21587,.truncation 3⟩, ⟨22590,.neighbor⟩, ⟨27901,.truncation 1⟩, ⟨28288,.neighbor⟩, ⟨29036,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19363,.truncation 4⟩, ⟨24680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21586,.truncation 3⟩, ⟨22590,.neighbor⟩, ⟨27901,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19363,.truncation 4⟩, ⟨24680,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21538,.truncation 3⟩, ⟨22590,.neighbor⟩, ⟨27901,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1318

private def plans : List Plan := [⟨Stage1317.overrides,Stage1317.pieces⟩, ⟨Stage1318.overrides,Stage1318.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1318 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3221 (ordinaryHeadBands% 3221,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1316 Rebate800OrdinaryScanReads1314To1316.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1316<headSlot k) (high : headSlot k≤1318) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1317 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1318 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1317=3221 by decide +kernel] at lower
  rw [show firstHeadScore 1318=3225 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3221≤k := lower.trans starts
  have beforeEnd : k<3233 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1316 1318
    Rebate800OrdinaryScanReads1314To1316.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1316To1318

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1318To1320

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1319

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19347,.truncation 4⟩, ⟨25805,.truncation 2⟩, ⟨30709,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22576,.truncation 3⟩, ⟨28280,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19347,.truncation 4⟩, ⟨24668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21571,.truncation 3⟩, ⟨22576,.neighbor⟩, ⟨27893,.truncation 1⟩, ⟨28280,.neighbor⟩, ⟨29032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19347,.truncation 4⟩, ⟨24668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21570,.truncation 3⟩, ⟨22576,.neighbor⟩, ⟨27893,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19346,.truncation 4⟩, ⟨24668,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21523,.truncation 3⟩, ⟨21528,.neighbor⟩, ⟨21529,.truncation 3⟩, ⟨21534,.neighbor⟩, ⟨21535,.truncation 3⟩, ⟨22576,.neighbor⟩, ⟨27893,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1319

namespace Stage1320

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨19330,.truncation 4⟩, ⟨25796,.truncation 2⟩, ⟨30705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22563,.truncation 3⟩, ⟨28272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨19329,.truncation 4⟩, ⟨24656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21555,.truncation 3⟩, ⟨22563,.neighbor⟩, ⟨27885,.truncation 1⟩, ⟨28272,.neighbor⟩, ⟨29026,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨19329,.truncation 4⟩, ⟨24656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21554,.truncation 3⟩, ⟨22563,.neighbor⟩, ⟨27885,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨19328,.truncation 4⟩, ⟨24656,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21507,.truncation 3⟩, ⟨21510,.neighbor⟩, ⟨21511,.truncation 3⟩, ⟨21513,.neighbor⟩, ⟨21518,.truncation 3⟩, ⟨21519,.neighbor⟩, ⟨21520,.truncation 3⟩, ⟨22563,.neighbor⟩, ⟨27885,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1320

private def plans : List Plan := [⟨Stage1319.overrides,Stage1319.pieces⟩, ⟨Stage1320.overrides,Stage1320.pieces⟩]

def packed := Rebate800OrdinaryBoundary1320.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3229 (ordinaryHeadBands% 3229,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1318 Rebate800OrdinaryScanReads1316To1318.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1318<headSlot k) (high : headSlot k≤1320) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1319 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1320 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1319=3229 by decide +kernel] at lower
  rw [show firstHeadScore 1320=3233 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3229≤k := lower.trans starts
  have beforeEnd : k<3241 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1318 1320
    Rebate800OrdinaryScanReads1316To1318.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1318To1320

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1288To1320

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1288 1320 Rebate800OrdinaryBoundary1288.packed Rebate800OrdinaryBoundary1320.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1288To1290.block).append Rebate800OrdinaryScanReads1290To1292.block).append Rebate800OrdinaryScanReads1292To1294.block).append Rebate800OrdinaryScanReads1294To1296.block).append Rebate800OrdinaryScanReads1296To1298.block).append Rebate800OrdinaryScanReads1298To1300.block).append Rebate800OrdinaryScanReads1300To1302.block).append Rebate800OrdinaryScanReads1302To1304.block).append Rebate800OrdinaryScanReads1304To1306.block).append Rebate800OrdinaryScanReads1306To1308.block).append Rebate800OrdinaryScanReads1308To1310.block).append Rebate800OrdinaryScanReads1310To1312.block).append Rebate800OrdinaryScanReads1312To1314.block).append Rebate800OrdinaryScanReads1314To1316.block).append Rebate800OrdinaryScanReads1316To1318.block).append Rebate800OrdinaryScanReads1318To1320.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1288To1320
