import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary166
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary198

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads166To170

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage167

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25504,.truncation 4⟩, ⟨29136,.truncation 2⟩, ⟨32171,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27369,.truncation 3⟩, ⟨30903,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25485,.truncation 4⟩, ⟨29010,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32971,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27270,.truncation 3⟩, ⟨27369,.neighbor⟩, ⟨30776,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25472,.truncation 4⟩, ⟨29010,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33771,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27270,.truncation 3⟩, ⟨27369,.neighbor⟩, ⟨30776,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25466,.truncation 4⟩, ⟨29010,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27270,.truncation 3⟩, ⟨27369,.neighbor⟩, ⟨30776,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage167

namespace Stage168

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25542,.truncation 4⟩, ⟨29134,.truncation 2⟩, ⟨32170,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27366,.truncation 3⟩, ⟨30902,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25530,.truncation 4⟩, ⟨29007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32970,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27269,.truncation 3⟩, ⟨27366,.neighbor⟩, ⟨30774,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25518,.truncation 4⟩, ⟨29007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33770,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27269,.truncation 3⟩, ⟨27366,.neighbor⟩, ⟨30774,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25506,.truncation 4⟩, ⟨29007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27269,.truncation 3⟩, ⟨27366,.neighbor⟩, ⟨30774,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage168

namespace Stage169

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25582,.truncation 4⟩, ⟨29132,.truncation 2⟩, ⟨32169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27363,.truncation 3⟩, ⟨30900,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25580,.truncation 4⟩, ⟨29004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27261,.truncation 3⟩, ⟨27363,.neighbor⟩, ⟨30772,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25577,.truncation 4⟩, ⟨29004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27261,.truncation 3⟩, ⟨27363,.neighbor⟩, ⟨30772,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25574,.truncation 4⟩, ⟨29004,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27261,.truncation 3⟩, ⟨27363,.neighbor⟩, ⟨30772,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage169

namespace Stage170

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25531,.truncation 4⟩, ⟨29129,.truncation 2⟩, ⟨32168,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27360,.truncation 3⟩, ⟨30899,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25519,.truncation 4⟩, ⟨29001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32968,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27261,.truncation 3⟩, ⟨27360,.neighbor⟩, ⟨30770,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25506,.truncation 4⟩, ⟨29001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33768,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27261,.truncation 3⟩, ⟨27360,.neighbor⟩, ⟨30770,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25494,.truncation 4⟩, ⟨29001,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27258,.truncation 3⟩, ⟨27360,.neighbor⟩, ⟨30770,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage170

private def plans : List Plan := [⟨Stage167.overrides,Stage167.pieces⟩, ⟨Stage168.overrides,Stage168.pieces⟩, ⟨Stage169.overrides,Stage169.pieces⟩, ⟨Stage170.overrides,Stage170.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 170 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1767 (ordinaryHeadBands% 1767,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 166 Rebate800OrdinaryBoundary166.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 166<headSlot k) (high : headSlot k≤170) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 167 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 170 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 167=1767 by decide +kernel] at lower
  rw [show firstHeadScore 170=1770 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1767≤k := lower.trans starts
  have beforeEnd : k<1778 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 166 170
    Rebate800OrdinaryBoundary166.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads166To170

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads170To174

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage171

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25549,.truncation 4⟩, ⟨29127,.truncation 2⟩, ⟨32167,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27357,.truncation 3⟩, ⟨30898,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25541,.truncation 4⟩, ⟨28998,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32967,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27254,.truncation 3⟩, ⟨27357,.neighbor⟩, ⟨30768,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25533,.truncation 4⟩, ⟨28998,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33767,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27254,.truncation 3⟩, ⟨27357,.neighbor⟩, ⟨30768,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25525,.truncation 4⟩, ⟨28998,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27254,.truncation 3⟩, ⟨27356,.neighbor⟩, ⟨30768,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage171

namespace Stage172

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25557,.truncation 4⟩, ⟨29125,.truncation 2⟩, ⟨32166,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27353,.truncation 3⟩, ⟨30897,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25551,.truncation 4⟩, ⟨28995,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32966,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27247,.truncation 3⟩, ⟨27353,.neighbor⟩, ⟨30766,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25546,.truncation 4⟩, ⟨28995,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33766,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27247,.truncation 3⟩, ⟨27353,.neighbor⟩, ⟨30766,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25540,.truncation 4⟩, ⟨28995,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27246,.truncation 3⟩, ⟨27353,.neighbor⟩, ⟨30766,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage172

namespace Stage173

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25568,.truncation 4⟩, ⟨29122,.truncation 2⟩, ⟨32165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27350,.truncation 3⟩, ⟨30895,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25566,.truncation 4⟩, ⟨28992,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27236,.truncation 3⟩, ⟨27350,.neighbor⟩, ⟨30763,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25564,.truncation 4⟩, ⟨28992,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27236,.truncation 3⟩, ⟨27350,.neighbor⟩, ⟨30763,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25561,.truncation 4⟩, ⟨28992,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27235,.truncation 3⟩, ⟨27350,.neighbor⟩, ⟨30763,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage173

namespace Stage174

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25534,.truncation 4⟩, ⟨29120,.truncation 2⟩, ⟨32164,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27346,.truncation 3⟩, ⟨30894,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25525,.truncation 4⟩, ⟨28988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32964,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27231,.truncation 3⟩, ⟨27346,.neighbor⟩, ⟨30761,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25517,.truncation 4⟩, ⟨28988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33764,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27231,.truncation 3⟩, ⟨27346,.neighbor⟩, ⟨30761,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25509,.truncation 4⟩, ⟨28988,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27231,.truncation 3⟩, ⟨27346,.neighbor⟩, ⟨30761,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage174

private def plans : List Plan := [⟨Stage171.overrides,Stage171.pieces⟩, ⟨Stage172.overrides,Stage172.pieces⟩, ⟨Stage173.overrides,Stage173.pieces⟩, ⟨Stage174.overrides,Stage174.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 174 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1771 (ordinaryHeadBands% 1771,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 170 Rebate800OrdinaryScanReads166To170.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 170<headSlot k) (high : headSlot k≤174) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 171 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 174 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 171=1771 by decide +kernel] at lower
  rw [show firstHeadScore 174=1774 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1771≤k := lower.trans starts
  have beforeEnd : k<1782 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 170 174
    Rebate800OrdinaryScanReads166To170.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads170To174

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads174To178

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage175

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25542,.truncation 4⟩, ⟨29118,.truncation 2⟩, ⟨32163,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27343,.truncation 3⟩, ⟨30893,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25537,.truncation 4⟩, ⟨28985,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32963,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27225,.truncation 3⟩, ⟨27343,.neighbor⟩, ⟨30759,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25531,.truncation 4⟩, ⟨28985,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33763,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27225,.truncation 3⟩, ⟨27343,.neighbor⟩, ⟨30759,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25525,.truncation 4⟩, ⟨28985,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27224,.truncation 3⟩, ⟨27343,.neighbor⟩, ⟨30759,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage175

namespace Stage176

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25500,.truncation 4⟩, ⟨29116,.truncation 2⟩, ⟨32162,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27340,.truncation 3⟩, ⟨30892,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25486,.truncation 4⟩, ⟨28982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32962,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27224,.truncation 3⟩, ⟨27340,.neighbor⟩, ⟨30758,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25472,.truncation 4⟩, ⟨28982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33762,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27224,.truncation 3⟩, ⟨27340,.neighbor⟩, ⟨30758,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25459,.truncation 4⟩, ⟨28982,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27224,.truncation 3⟩, ⟨27340,.neighbor⟩, ⟨30758,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage176

namespace Stage177

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25519,.truncation 4⟩, ⟨29114,.truncation 2⟩, ⟨32161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27337,.truncation 3⟩, ⟨30891,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25510,.truncation 4⟩, ⟨28980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27220,.truncation 3⟩, ⟨27221,.neighbor⟩, ⟨27222,.truncation 3⟩, ⟨27337,.neighbor⟩, ⟨30756,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25501,.truncation 4⟩, ⟨28980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27220,.truncation 3⟩, ⟨27221,.neighbor⟩, ⟨27222,.truncation 3⟩, ⟨27337,.neighbor⟩, ⟨30756,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25493,.truncation 4⟩, ⟨28980,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27220,.truncation 3⟩, ⟨27337,.neighbor⟩, ⟨30756,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage177

namespace Stage178

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25529,.truncation 4⟩, ⟨29112,.truncation 2⟩, ⟨32160,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27334,.truncation 3⟩, ⟨30889,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25523,.truncation 4⟩, ⟨28977,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32960,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27220,.truncation 3⟩, ⟨27334,.neighbor⟩, ⟨30754,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25517,.truncation 4⟩, ⟨28977,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33760,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27220,.truncation 3⟩, ⟨27334,.neighbor⟩, ⟨30754,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25510,.truncation 4⟩, ⟨28977,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27220,.truncation 3⟩, ⟨27334,.neighbor⟩, ⟨30754,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage178

private def plans : List Plan := [⟨Stage175.overrides,Stage175.pieces⟩, ⟨Stage176.overrides,Stage176.pieces⟩, ⟨Stage177.overrides,Stage177.pieces⟩, ⟨Stage178.overrides,Stage178.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 178 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1775 (ordinaryHeadBands% 1775,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 174 Rebate800OrdinaryScanReads170To174.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 174<headSlot k) (high : headSlot k≤178) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 175 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 178 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 175=1775 by decide +kernel] at lower
  rw [show firstHeadScore 178=1778 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1775≤k := lower.trans starts
  have beforeEnd : k<1786 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 174 178
    Rebate800OrdinaryScanReads170To174.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads174To178

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads178To182

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage179

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25524,.truncation 4⟩, ⟨29109,.truncation 2⟩, ⟨29110,.quadratic (2496519583751688)⟩, ⟨32159,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27331,.truncation 3⟩, ⟨30888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25518,.truncation 4⟩, ⟨28974,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32959,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27219,.truncation 3⟩, ⟨27331,.neighbor⟩, ⟨30752,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25511,.truncation 4⟩, ⟨28974,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33759,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27219,.truncation 3⟩, ⟨27331,.neighbor⟩, ⟨30752,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25505,.truncation 4⟩, ⟨28974,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27219,.truncation 3⟩, ⟨27331,.neighbor⟩, ⟨30752,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage179

namespace Stage180

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25533,.truncation 4⟩, ⟨29107,.truncation 2⟩, ⟨32158,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27327,.truncation 3⟩, ⟨30887,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25530,.truncation 4⟩, ⟨28971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32958,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27211,.truncation 3⟩, ⟨27327,.neighbor⟩, ⟨30749,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25527,.truncation 4⟩, ⟨28971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33758,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27211,.truncation 3⟩, ⟨27327,.neighbor⟩, ⟨30749,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25524,.truncation 4⟩, ⟨28971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27211,.truncation 3⟩, ⟨27327,.neighbor⟩, ⟨30749,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage180

namespace Stage181

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25514,.truncation 4⟩, ⟨29105,.truncation 2⟩, ⟨32157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27324,.truncation 3⟩, ⟨30885,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25508,.truncation 4⟩, ⟨28967,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27207,.truncation 3⟩, ⟨27209,.neighbor⟩, ⟨27210,.truncation 3⟩, ⟨27324,.neighbor⟩, ⟨30747,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25502,.truncation 4⟩, ⟨28967,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27207,.truncation 3⟩, ⟨27209,.neighbor⟩, ⟨27210,.truncation 3⟩, ⟨27324,.neighbor⟩, ⟨30747,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25495,.truncation 4⟩, ⟨28967,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27207,.truncation 3⟩, ⟨27324,.neighbor⟩, ⟨30747,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage181

namespace Stage182

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25510,.truncation 4⟩, ⟨29103,.truncation 2⟩, ⟨32156,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27321,.truncation 3⟩, ⟨30884,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25503,.truncation 4⟩, ⟨28964,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32956,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27203,.truncation 3⟩, ⟨27321,.neighbor⟩, ⟨30745,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25497,.truncation 4⟩, ⟨28964,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33756,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27203,.truncation 3⟩, ⟨27321,.neighbor⟩, ⟨30745,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25490,.truncation 4⟩, ⟨28964,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27203,.truncation 3⟩, ⟨27321,.neighbor⟩, ⟨30745,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage182

private def plans : List Plan := [⟨Stage179.overrides,Stage179.pieces⟩, ⟨Stage180.overrides,Stage180.pieces⟩, ⟨Stage181.overrides,Stage181.pieces⟩, ⟨Stage182.overrides,Stage182.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 182 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1779 (ordinaryHeadBands% 1779,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 178 Rebate800OrdinaryScanReads174To178.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 178<headSlot k) (high : headSlot k≤182) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 179 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 182 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 179=1779 by decide +kernel] at lower
  rw [show firstHeadScore 182=1782 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1779≤k := lower.trans starts
  have beforeEnd : k<1790 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 178 182
    Rebate800OrdinaryScanReads174To178.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads178To182

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads182To186

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage183

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25489,.truncation 4⟩, ⟨29100,.truncation 2⟩, ⟨29101,.quadratic (2497794201908719)⟩, ⟨32155,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27318,.truncation 3⟩, ⟨30883,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25480,.truncation 4⟩, ⟨28961,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32955,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27200,.truncation 3⟩, ⟨27318,.neighbor⟩, ⟨30743,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25470,.truncation 4⟩, ⟨28961,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33755,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27200,.truncation 3⟩, ⟨27318,.neighbor⟩, ⟨30743,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25461,.truncation 4⟩, ⟨28961,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27200,.truncation 3⟩, ⟨27318,.neighbor⟩, ⟨30743,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage183

namespace Stage184

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25519,.truncation 4⟩, ⟨29098,.truncation 2⟩, ⟨32154,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27314,.truncation 3⟩, ⟨30882,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25517,.truncation 4⟩, ⟨28958,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32954,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27191,.truncation 3⟩, ⟨27314,.neighbor⟩, ⟨30741,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25514,.truncation 4⟩, ⟨28958,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33754,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27191,.truncation 3⟩, ⟨27314,.neighbor⟩, ⟨30741,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25512,.truncation 4⟩, ⟨28958,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27191,.truncation 3⟩, ⟨27314,.neighbor⟩, ⟨30741,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage184

namespace Stage185

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25495,.truncation 4⟩, ⟨29096,.truncation 2⟩, ⟨32153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27311,.truncation 3⟩, ⟨30880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25488,.truncation 4⟩, ⟨28955,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27191,.truncation 3⟩, ⟨27311,.neighbor⟩, ⟨30739,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25481,.truncation 4⟩, ⟨28955,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27191,.truncation 3⟩, ⟨27311,.neighbor⟩, ⟨30739,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25474,.truncation 4⟩, ⟨28955,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27189,.truncation 3⟩, ⟨27190,.neighbor⟩, ⟨27191,.truncation 3⟩, ⟨27311,.neighbor⟩, ⟨30739,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage185

namespace Stage186

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25474,.truncation 4⟩, ⟨29094,.truncation 2⟩, ⟨32152,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27308,.truncation 3⟩, ⟨30879,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25464,.truncation 4⟩, ⟨28952,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32952,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27187,.truncation 3⟩, ⟨27308,.neighbor⟩, ⟨30737,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25454,.truncation 4⟩, ⟨28952,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33752,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27187,.truncation 3⟩, ⟨27308,.neighbor⟩, ⟨30737,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25444,.truncation 4⟩, ⟨28952,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27187,.truncation 3⟩, ⟨27308,.neighbor⟩, ⟨30737,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage186

private def plans : List Plan := [⟨Stage183.overrides,Stage183.pieces⟩, ⟨Stage184.overrides,Stage184.pieces⟩, ⟨Stage185.overrides,Stage185.pieces⟩, ⟨Stage186.overrides,Stage186.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 186 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1783 (ordinaryHeadBands% 1783,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 182 Rebate800OrdinaryScanReads178To182.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 182<headSlot k) (high : headSlot k≤186) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 183 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 186 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 183=1783 by decide +kernel] at lower
  rw [show firstHeadScore 186=1786 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1783≤k := lower.trans starts
  have beforeEnd : k<1794 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 182 186
    Rebate800OrdinaryScanReads178To182.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads182To186

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads186To190

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage187

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25496,.truncation 4⟩, ⟨29091,.truncation 2⟩, ⟨32151,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27305,.truncation 3⟩, ⟨30878,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25491,.truncation 4⟩, ⟨28949,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32951,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27183,.truncation 3⟩, ⟨27305,.neighbor⟩, ⟨30735,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25486,.truncation 4⟩, ⟨28949,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33751,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27183,.truncation 3⟩, ⟨27305,.neighbor⟩, ⟨30735,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25481,.truncation 4⟩, ⟨28949,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27183,.truncation 3⟩, ⟨27305,.neighbor⟩, ⟨30735,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage187

namespace Stage188

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25378,.truncation 4⟩, ⟨29089,.truncation 2⟩, ⟨29090,.quadratic (2499345969244143)⟩, ⟨32150,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27302,.truncation 3⟩, ⟨30877,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25362,.truncation 4⟩, ⟨28946,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32950,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27183,.truncation 3⟩, ⟨27302,.neighbor⟩, ⟨30734,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25353,.truncation 4⟩, ⟨28946,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33750,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27183,.truncation 3⟩, ⟨27302,.neighbor⟩, ⟨30734,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25346,.truncation 4⟩, ⟨28946,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27182,.truncation 3⟩, ⟨27302,.neighbor⟩, ⟨30734,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage188

namespace Stage189

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25497,.truncation 4⟩, ⟨29087,.truncation 2⟩, ⟨32149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27298,.truncation 3⟩, ⟨30876,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25495,.truncation 4⟩, ⟨28943,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27175,.truncation 3⟩, ⟨27298,.neighbor⟩, ⟨30731,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25492,.truncation 4⟩, ⟨28943,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27175,.truncation 3⟩, ⟨27298,.neighbor⟩, ⟨30731,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25489,.truncation 4⟩, ⟨28943,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27175,.truncation 3⟩, ⟨27298,.neighbor⟩, ⟨30731,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage189

namespace Stage190

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25423,.truncation 4⟩, ⟨29085,.truncation 2⟩, ⟨32148,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27295,.truncation 3⟩, ⟨30875,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25406,.truncation 4⟩, ⟨28940,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32948,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27175,.truncation 3⟩, ⟨27295,.neighbor⟩, ⟨30729,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25389,.truncation 4⟩, ⟨28940,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33748,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27175,.truncation 3⟩, ⟨27295,.neighbor⟩, ⟨30729,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25373,.truncation 4⟩, ⟨28940,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27175,.truncation 3⟩, ⟨27295,.neighbor⟩, ⟨30729,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage190

private def plans : List Plan := [⟨Stage187.overrides,Stage187.pieces⟩, ⟨Stage188.overrides,Stage188.pieces⟩, ⟨Stage189.overrides,Stage189.pieces⟩, ⟨Stage190.overrides,Stage190.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 190 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1787 (ordinaryHeadBands% 1787,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 186 Rebate800OrdinaryScanReads182To186.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 186<headSlot k) (high : headSlot k≤190) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 187 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 190 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 187=1787 by decide +kernel] at lower
  rw [show firstHeadScore 190=1790 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1787≤k := lower.trans starts
  have beforeEnd : k<1798 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 186 190
    Rebate800OrdinaryScanReads182To186.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads186To190

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads190To194

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage191

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25449,.truncation 4⟩, ⟨29083,.truncation 2⟩, ⟨32147,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27292,.truncation 3⟩, ⟨30874,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25438,.truncation 4⟩, ⟨28938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32947,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27175,.truncation 3⟩, ⟨27292,.neighbor⟩, ⟨30728,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25427,.truncation 4⟩, ⟨28938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33747,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27175,.truncation 3⟩, ⟨27292,.neighbor⟩, ⟨30728,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25416,.truncation 4⟩, ⟨28938,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27171,.truncation 3⟩, ⟨27174,.neighbor⟩, ⟨27175,.truncation 3⟩, ⟨27292,.neighbor⟩, ⟨30728,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage191

namespace Stage192

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25462,.truncation 4⟩, ⟨29081,.truncation 2⟩, ⟨32146,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27289,.truncation 3⟩, ⟨30873,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25455,.truncation 4⟩, ⟨28935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32946,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27171,.truncation 3⟩, ⟨27289,.neighbor⟩, ⟨30726,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25447,.truncation 4⟩, ⟨28935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33746,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27171,.truncation 3⟩, ⟨27289,.neighbor⟩, ⟨30726,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25439,.truncation 4⟩, ⟨28935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27170,.truncation 3⟩, ⟨27289,.neighbor⟩, ⟨30726,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage192

namespace Stage193

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25439,.truncation 4⟩, ⟨29079,.truncation 2⟩, ⟨32145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27286,.truncation 3⟩, ⟨30872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25428,.truncation 4⟩, ⟨28932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27166,.truncation 3⟩, ⟨27286,.neighbor⟩, ⟨30724,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25416,.truncation 4⟩, ⟨28932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27166,.truncation 3⟩, ⟨27286,.neighbor⟩, ⟨30724,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25405,.truncation 4⟩, ⟨28932,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27166,.truncation 3⟩, ⟨27286,.neighbor⟩, ⟨30724,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage193

namespace Stage194

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25453,.truncation 4⟩, ⟨29077,.truncation 2⟩, ⟨32144,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27283,.truncation 3⟩, ⟨30870,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25445,.truncation 4⟩, ⟨28929,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32944,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27163,.truncation 3⟩, ⟨27283,.neighbor⟩, ⟨30722,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25437,.truncation 4⟩, ⟨28929,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33744,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27163,.truncation 3⟩, ⟨27283,.neighbor⟩, ⟨30722,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25429,.truncation 4⟩, ⟨28929,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27163,.truncation 3⟩, ⟨27283,.neighbor⟩, ⟨30722,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage194

private def plans : List Plan := [⟨Stage191.overrides,Stage191.pieces⟩, ⟨Stage192.overrides,Stage192.pieces⟩, ⟨Stage193.overrides,Stage193.pieces⟩, ⟨Stage194.overrides,Stage194.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 194 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1791 (ordinaryHeadBands% 1791,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 190 Rebate800OrdinaryScanReads186To190.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 190<headSlot k) (high : headSlot k≤194) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 191 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 194 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 191=1791 by decide +kernel] at lower
  rw [show firstHeadScore 194=1794 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1791≤k := lower.trans starts
  have beforeEnd : k<1802 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 190 194
    Rebate800OrdinaryScanReads186To190.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads190To194

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads194To198

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage195

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25448,.truncation 4⟩, ⟨29075,.truncation 2⟩, ⟨32143,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27280,.truncation 3⟩, ⟨30869,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25440,.truncation 4⟩, ⟨28926,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32943,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27161,.truncation 3⟩, ⟨27280,.neighbor⟩, ⟨30720,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25432,.truncation 4⟩, ⟨28926,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33743,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27161,.truncation 3⟩, ⟨27280,.neighbor⟩, ⟨30720,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25424,.truncation 4⟩, ⟨28926,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27160,.truncation 3⟩, ⟨27280,.neighbor⟩, ⟨30720,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage195

namespace Stage196

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25443,.truncation 4⟩, ⟨29072,.truncation 2⟩, ⟨29073,.quadratic (2501734536381692)⟩, ⟨32142,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27277,.truncation 3⟩, ⟨30868,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25435,.truncation 4⟩, ⟨28924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32942,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27155,.truncation 3⟩, ⟨27277,.neighbor⟩, ⟨30719,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25427,.truncation 4⟩, ⟨28924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33742,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27155,.truncation 3⟩, ⟨27277,.neighbor⟩, ⟨30719,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25419,.truncation 4⟩, ⟨28924,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27155,.truncation 3⟩, ⟨27277,.neighbor⟩, ⟨30719,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage196

namespace Stage197

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25419,.truncation 4⟩, ⟨29070,.truncation 2⟩, ⟨29071,.quadratic (2502014891525800)⟩, ⟨32141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27274,.truncation 3⟩, ⟨30867,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25407,.truncation 4⟩, ⟨28921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27155,.truncation 3⟩, ⟨27274,.neighbor⟩, ⟨30717,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25395,.truncation 4⟩, ⟨28921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27155,.truncation 3⟩, ⟨27274,.neighbor⟩, ⟨30717,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25383,.truncation 4⟩, ⟨28921,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27155,.truncation 3⟩, ⟨27274,.neighbor⟩, ⟨30717,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage197

namespace Stage198

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨25415,.truncation 4⟩, ⟨29069,.truncation 2⟩, ⟨32140,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨27271,.truncation 3⟩, ⟨30866,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨25402,.truncation 4⟩, ⟨28918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32940,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨27155,.truncation 3⟩, ⟨27271,.neighbor⟩, ⟨30715,.truncation 1⟩, ⟨33138,.neighbor⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨25390,.truncation 4⟩, ⟨28918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨33740,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨27155,.truncation 3⟩, ⟨27271,.neighbor⟩, ⟨30715,.truncation 1⟩, ⟨33938,.neighbor⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨25378,.truncation 4⟩, ⟨28918,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨34048,.truncation 0⟩]
  | 3, false => [⟨27155,.truncation 3⟩, ⟨27271,.neighbor⟩, ⟨30715,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage198

private def plans : List Plan := [⟨Stage195.overrides,Stage195.pieces⟩, ⟨Stage196.overrides,Stage196.pieces⟩, ⟨Stage197.overrides,Stage197.pieces⟩, ⟨Stage198.overrides,Stage198.pieces⟩]

def packed := Rebate800OrdinaryBoundary198.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 1795 (ordinaryHeadBands% 1795,11)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 194 Rebate800OrdinaryScanReads190To194.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 194<headSlot k) (high : headSlot k≤198) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 195 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 198 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 195=1795 by decide +kernel] at lower
  rw [show firstHeadScore 198=1798 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 1795≤k := lower.trans starts
  have beforeEnd : k<1806 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 194 198
    Rebate800OrdinaryScanReads190To194.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads194To198

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch166To198

theorem certified : Rebate800StageReads.CertifiedBlock 25000 166 198 Rebate800OrdinaryBoundary166.packed Rebate800OrdinaryBoundary198.packed :=
  (((((((Rebate800OrdinaryScanReads166To170.block).append Rebate800OrdinaryScanReads170To174.block).append Rebate800OrdinaryScanReads174To178.block).append Rebate800OrdinaryScanReads178To182.block).append Rebate800OrdinaryScanReads182To186.block).append Rebate800OrdinaryScanReads186To190.block).append Rebate800OrdinaryScanReads190To194.block).append Rebate800OrdinaryScanReads194To198.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch166To198
